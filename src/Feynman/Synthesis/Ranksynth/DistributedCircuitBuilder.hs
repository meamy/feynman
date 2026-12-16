module Feynman.Synthesis.Ranksynth.DistributedCircuitBuilder
  ( module Feynman.Synthesis.Ranksynth.DistributedCircuitBuilder
  , module Feynman.Synthesis.Ranksynth.DistributedSynthesis
  , module Feynman.Synthesis.Ranksynth.Report
  ) where
import Feynman.Core (Primitive(..), ID, Block, Vertex(..), getArgs)
import Feynman.Algebra.Linear

import qualified Feynman.Synthesis.HypergraphPartition.PartitionConfigs as Cfg
import qualified Feynman.Synthesis.HypergraphPartition.HGraphBuilder as HG
import qualified Feynman.Synthesis.HypergraphPartition.HGraphParities as HGP
import Feynman.Synthesis.Ranksynth.BeamSearch
import Feynman.Synthesis.Ranksynth.DistributedSynthesis
import Feynman.Synthesis.Ranksynth.Report
import Feynman.Synthesis.Ranksynth.PooledSynthesis (PoolSettings(..), BarrierMode(..))
import Feynman.Synthesis.Ranksynth.HBoundarySynthesis
  (HBoundarySettings(..), linearizeCliffords, prepareHBoundary,
   synthesizeHBoundaryPrepared, hBoundaryCost, hBoundaryReport)

import Data.List (foldl')
import Data.Ord (comparing)

import Data.Map (Map)
import qualified Data.Map as Map

import qualified Data.Set as Set

import Control.Monad (when)

splitOfPartMap :: Map ID Int -> Map Vertex Block -> ([ID], [ID])
splitOfPartMap qIndexMap pm = (ids0, ids1)
  where
    blockOf q = Map.findWithDefault 0 (Wire (Map.findWithDefault 0 q qIndexMap)) pm
    assigned  = [ (q, blockOf q) | q <- Map.keys qIndexMap ]
    ids0      = [ q | (q, b) <- assigned, b == 0 ]
    ids1      = [ q | (q, b) <- assigned, b /= 0 ]


-- | Exact ebit cost of a split: synthesizes the circuit and counts.
scoreQubitSplit :: [Primitive] -> Map ID Int -> Map Vertex Block -> Int
scoreQubitSplit circ qIndexMap pm =
  let (ids0, ids1) = splitOfPartMap qIndexMap pm
  in snd (synthesizeUnderQubitSplit circ ids0 ids1)

-- QPU-0 and QPU-1 masks for a split, over the fixed qubit order.
splitMasks :: [ID] -> [ID] -> (F2Vec, F2Vec)
splitMasks ids ids0 = (fromBits (reverse onQpu0), fromBits (reverse (map not onQpu0)))
  where onQpu0 = [ q `elem` ids0 | q <- ids ]

-- Reorder a chunk's linear transformation into QPU-0/QPU-1 wire order.
reorderForSplit :: [ID] -> [ID] -> F2Mat -> F2Mat
reorderForSplit ids ordered a =
  let positions = Map.fromList (zip ids [0 :: Int ..])
      reorderVec v = fromBits (reverse [v @. (positions Map.! q) | q <- ordered])
  in fromList [reorderVec (row a (positions Map.! q)) | q <- ordered]

{- Synthesis methods
   MethodOps collects everything that depends on the synthesis method, so the
   algebraic search is written once: AlgebraicSearch and LegacyAlgebraicSearch
   run it with 'generalizedOps' and 'legacyOps'. The H-boundary pipeline
   (generalized ranksynth Sections 3, 3.1 and 3.2) is a third MethodOps,
   built by 'hBoundaryOps'. -}

data MethodOps = MethodOps
  { moMethod      :: SynthMethod
  , moLabel       :: String   -- name in the reports
  , moCostName    :: String   -- name of the algebraic search score in the reports
  , moSynth       :: [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
  , moCost        :: [ID] -> [ChunkSummary] -> [ID] -> Int
  , moLinearBound :: Bool     -- is rank A12 + rank A21 per chunk a lower bound for this method?
  , moReport      :: [ID] -> [ID] -> [String]  -- extra report lines for the chosen split (ids0, ids1)
  }

methodOps :: SynthMethod -> MethodOps
methodOps GeneralizedRank = MethodOps
  { moMethod      = GeneralizedRank
  , moLabel       = "generalized rank pipeline"
  , moCostName    = "generalized rank: rank A12 + rank A21 + contracted Edmonds"
  , moSynth       = synthesizeUnderQubitSplitWith GeneralizedRank
  , moCost        = algebraicSplitCost
  , moLinearBound = True
  , moReport      = \_ _ -> []
  }
methodOps BlockULDU = MethodOps
  { moMethod      = BlockULDU
  , moLabel       = "legacy ULDU pipeline"
  , moCostName    = "legacy: Edmonds phase + exact ULDU ranks"
  , moSynth       = synthesizeUnderQubitSplitWith BlockULDU
  , moCost        = legacyAlgebraicSplitCost
  , moLinearBound = True
  , moReport      = \_ _ -> []
  }

generalizedOps, legacyOps :: MethodOps
generalizedOps = methodOps GeneralizedRank
legacyOps      = methodOps BlockULDU

-- | Generalized ranksynth Sections 3, 3.1 and 3.2 as a MethodOps:
--   Swap / CZ folded into the blocks, the ancilla pool with the Section 3
--   rule at every H, the global share plan (Sec. 3.1) and relaxed chunk
--   targets (Sec. 3.2). 'ids' is the scoring qubit order (Map.keys of the
--   qubit index map); split-independent work is done once in 'prep'.
--   The search score counts ebits only (no Gray synthesis) and never uses
--   the global plan, which depends on the split. moSynth and moReport use
--   'cfg' as is, so the plan applies to the chosen split only, and the final
--   ebit count can differ from the search score (with GlobalBest it is never
--   higher). Held ancillas can cover part
--   of A12 / A21, so there is no per-chunk linear lower bound.
hBoundaryOps :: HBoundarySettings -> [ID] -> [Primitive] -> MethodOps
hBoundaryOps cfg ids circ = MethodOps
  { moMethod      = GeneralizedRank
  , moLabel       = "H-boundary rank pipeline (generalized ranksynth Sec. 3 / 3.1 / 3.2)"
  , moCostName    = "H-boundary rank: search without global plan, final plan "
                    ++ show (hbGlobalPlan cfg) ++ ", relax " ++ show (hbRelaxH cfg)
  , moSynth       = \c ids0 _ -> synthesizeHBoundaryPrepared cfg (prepareHBoundary ids c) ids0
  , moCost        = \_ _ ids0 -> hBoundaryCost searchCfg prep ids0
  , moLinearBound = False
  , moReport      = \ids0 _ -> hBoundaryReport cfg prep ids0
  }
  where
    prep      = prepareHBoundary ids circ
    searchCfg = cfg { hbGlobalPlan = GlobalOff }

-- | The pool settings carried in the split-search settings. The barrier
--   rule set here is the original one; 'HBoundarySynthesis' replaces it with
--   the Section 3 rule when ssHClearLocal is True.
poolSettingsOf :: SplitSearchSettings -> PoolSettings
poolSettingsOf s = PoolSettings
  { psTieBreak  = ssPoolTieBreak s
  , psMaxHeld   = ssPoolMaxHeld s
  , psLookahead = ssPoolLookahead s
  , psHorizon   = ssPoolHorizon s
  , psBarrier   = EvictKilled
  }

-- | The H-boundary settings carried in the split-search settings.
hBoundarySettingsOf :: SplitSearchSettings -> HBoundarySettings
hBoundarySettingsOf s = HBoundarySettings
  { hbPool        = poolSettingsOf s
  , hbClearLocal  = ssHClearLocal s
  , hbGlobalPlan  = ssHGlobalPlan s
  , hbGlobalLimit = ssHGlobalLimit s
  , hbRelaxH      = ssHRelaxH s
  }

-- | Ebits of the linear part alone under generalized rank synthesis:
--   rank A12 + rank A21 (a lower bound for any synthesis of A).
linearCostGeneralized :: [ID] -> [ID] -> F2Mat -> Int
linearCostGeneralized ids ids0 finalMat = generalizedLinearCost mask0 mask1 finalMat
  where (mask0, mask1) = splitMasks ids ids0

-- | Legacy: Bell pairs consumed by the block-ULDU linear synthesis
--   (synthesizeUnderQubitSplitWith BlockULDU). Kept for comparison reports.
linearCostAlgebraic :: [ID] -> [ID] -> F2Mat -> Int
linearCostAlgebraic ids ids0 finalMat =
  let side0   = Set.fromList ids0
      ids1    = [q | q <- ids, Set.notMember q side0]
      ordered = ids0 ++ ids1
      b       = reorderForSplit ids ordered finalMat
      n0      = length ids0
      sz      = m b
      (u, l, _, u2) = blockUlduFact b n0
      uBlock  = subMat u  (0, n0)  (n0, sz)
      lBlock  = subMat l  (n0, sz) (0, n0)
      u2Block = subMat u2 (0, n0)  (n0, sz)
  in rank uBlock + rank lBlock + rank u2Block

-- | Exact ebit cost of a split under generalized rank synthesis, without
--   synthesizing: per chunk, rank A12 + rank A21 plus the matroid-intersection
--   size over the contracted matroids (Edmonds). Coordinate-order independent,
--   so it equals the ebits synthesizeUnderQubitSplit reports.
algebraicSplitCost :: [ID] -> [ChunkSummary] -> [ID] -> Int
algebraicSplitCost ids summaries ids0 = sum (map scoreChunk summaries)
  where
    (mask0, mask1) = splitMasks ids ids0
    scoreChunk cs  = generalizedChunkCost mask0 mask1 (chunkFinal cs) (chunkParities cs)

-- | Lower bound from the linear parts only: sum of rank A12 + rank A21.
linearLowerBoundSplitCost :: [ID] -> [ChunkSummary] -> [ID] -> Int
linearLowerBoundSplitCost ids summaries ids0 =
  sum [ linearCostGeneralized ids ids0 (chunkFinal cs) | cs <- summaries ]

-- | Legacy cost (Edmonds phase split + block-ULDU linear part).
legacyAlgebraicSplitCost :: [ID] -> [ChunkSummary] -> [ID] -> Int
legacyAlgebraicSplitCost ids summaries ids0 = sum (map scoreChunk summaries)
  where
    (mask0, mask1) = splitMasks ids ids0
    scoreChunk cs =
      let (_, _, phaseEbits) = matroidPhaseSplit mask0 mask1 (chunkParities cs)
          linearEbits = linearCostAlgebraic ids ids0 (chunkFinal cs)
      in phaseEbits + linearEbits

-- Validate a candidate against the actual synthesized cost.
validateAlgebraicSplitCostWith :: MethodOps -> [Primitive] -> [ID] -> [ChunkSummary] -> [ID] -> Bool
validateAlgebraicSplitCostWith ops circ ids summaries ids0 =
  let side0 = Set.fromList ids0
      ids1  = [q | q <- ids, Set.notMember q side0]
  in moCost ops ids summaries ids0 == snd (moSynth ops circ ids0 ids1)

validateAlgebraicSplitCost :: [Primitive] -> [ID] -> [ChunkSummary] -> [ID] -> Bool
validateAlgebraicSplitCost = validateAlgebraicSplitCostWith generalizedOps

{- Cost-specific search wrappers (the search itself lives in BeamSearch) -}
-- | Beam search with a synthesis-free score matching the raw ebit pipeline
--   (generalized rank synthesis).
beamSearchQubitSplitAlgebraicWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                                  -> Double -> Int -> Int -> (Map Vertex Block, Int)
beamSearchQubitSplitAlgebraicWith ops circ qIndexMap seed = beamSearchWith score seed
  where
    ids       = Map.keys qIndexMap
    summaries = summarizeChunks ids circ
    score pm  = moCost ops ids summaries
                  (fst (splitOfPartMap qIndexMap pm))

beamSearchQubitSplitAlgebraic :: [Primitive] -> Map ID Int -> Map Vertex Block
                              -> Double -> Int -> Int -> (Map Vertex Block, Int)
beamSearchQubitSplitAlgebraic = beamSearchQubitSplitAlgebraicWith generalizedOps

exhaustiveQubitSplitAlgebraicWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                                  -> Double -> (Map Vertex Block, Int)
exhaustiveQubitSplitAlgebraicWith ops circ qIndexMap seed = exhaustiveSearchWith score seed
  where
    ids       = Map.keys qIndexMap
    summaries = summarizeChunks ids circ
    score pm  = moCost ops ids summaries
                  (fst (splitOfPartMap qIndexMap pm))

exhaustiveQubitSplitAlgebraic :: [Primitive] -> Map ID Int -> Map Vertex Block
                              -> Double -> (Map Vertex Block, Int)
exhaustiveQubitSplitAlgebraic = exhaustiveQubitSplitAlgebraicWith generalizedOps

mkSplitProblem :: SplitSearchSettings -> [ID] -> [Primitive] -> IO SplitProblem
mkSplitProblem s qubits circ = do
  let n         = length qubits
      half      = (n + 1) `div` 2
      qIndexMap = Map.fromList (zip qubits [1 ..])
      -- Naive split: wires 1..half (declared order) on QPU 0, the rest on QPU 1.
      naiveSeed = Map.fromList [ (Wire w, if w <= half then 0 else 1) | w <- [1 .. n] ]
      toWireMap asg = Map.fromList [ (Wire w, b) | (q, b) <- Map.toList asg
                                                 , Just w <- [Map.lookup q qIndexMap] ]
  seedMap <-
    case (ssUseParitySeed s, ssUseCNOTSeed s) of
      (True, True) -> ioError . userError $
        "mkSplitProblem: ssUseParitySeed and ssUseCNOTSeed are both set; pick one"
      (True, False) -> do
        (_, asg) <- HGP.partitionParityHG 2 qubits circ
        return (toWireMap asg)
      (False, True) -> do
        (_, asg) <- HG.partitionCNOTHG 2 qubits circ
        -- Wires KaHyPar did not place (e.g. no CNOTs at all) keep the naive block.
        return (Map.union (toWireMap asg) naiveSeed)
      (False, False) -> return naiveSeed
  return SplitProblem { spQubits = qubits, spCirc = circ
                      , spQIndex = qIndexMap, spSeed = seedMap }

{- Shared reporting helpers -}

seedLabel :: SplitSearchSettings -> String
seedLabel s
  | ssUseParitySeed s = "parity hypergraph"
  | ssUseCNOTSeed s   = "CNOT hypergraph"
  | otherwise         = "naive equal split"

partitionsOf :: [ID] -> [ID] -> Map ID Int
partitionsOf ids0 ids1 = Map.fromList ([ (q, 0) | q <- ids0 ] ++ [ (q, 1) | q <- ids1 ])

-- | Bell-pair ancillas introduced by distribution (bellA*, bellB*, bellL*, bellP*).
-- Same prefix test verifyDist uses.
isBellAncilla :: ID -> Bool
isBellAncilla q = take 4 q == "bell"

-- | Peak number of simultaneously live Bell-pair ancillas in a distributed
-- circuit. An ancilla is live from its first gate until its Reset, even after
-- measurement (it still holds a qubit and may be read as a classical control).
-- An ID reused after Reset starts a new live interval.
maxAncillasInUse :: [Primitive] -> Int
maxAncillasInUse = snd . foldl' step (Set.empty, 0)
  where
    step (live, peak) gate = case gate of
      Reset q | isBellAncilla q -> (Set.delete q live, peak)
      _ -> let live' = foldr Set.insert live (filter isBellAncilla (getArgs gate))
           in  live' `seq` (live', max peak (Set.size live'))

reportAncillas :: [Primitive] -> IO ()
reportAncillas circ =
  reportDist $ "Max ancillas in use at once: " ++ show (maxAncillasInUse circ)

-- | Move each Bell ancilla's Reset to right after its last use. A Reset acts
-- only on its own qubit, so this changes neither the circuit nor the ebit
-- count; it only frees ancillas earlier and lowers the peak ancilla count.
resetAncillasEarly :: [Primitive] -> [Primitive]
resetAncillasEarly circ = concat [ emit i g | (i, g) <- indexed ]
  where
    indexed = zip [0 :: Int ..] circ

    -- attach:   gate index -> ancillas to Reset right after that gate
    -- movedIdx: indices of the original Resets that were moved
    -- lastUse:  ancilla -> index of its last non-Reset gate so far
    (attach, movedIdx, _) = foldl' plan (Map.empty, Set.empty, Map.empty) indexed

    plan (att, mv, lastUse) (i, g) = case g of
      Reset q
        | isBellAncilla q, Just j <- Map.lookup q lastUse ->
            ( Map.insertWith (flip (++)) j [q] att  -- keep original Reset order
            , Set.insert i mv
            , Map.delete q lastUse )
        | otherwise -> (att, mv, Map.delete q lastUse)
      _ -> ( att, mv
           , foldr (\q -> Map.insert q i) lastUse (filter isBellAncilla (getArgs g)) )

    emit i g
      | Set.member i movedIdx = []
      | otherwise             = g : map Reset (Map.findWithDefault [] i attach)

countBellPairs :: [Primitive] -> Int
countBellPairs circ = length [ () | Reset q <- circ, isBellAncilla q ] `div` 2

{- Algebraic search: score splits without synthesis, then synthesize the best one.-}
runAlgebraicSearch :: SplitSearchSettings -> SplitProblem -> IO [Primitive]
runAlgebraicSearch = runAlgebraicSearchWith generalizedOps

runAlgebraicSearchWith :: MethodOps -> SplitSearchSettings -> SplitProblem -> IO [Primitive]
runAlgebraicSearchWith ops s sp = do
  let circ      = spCirc sp
      qIndexMap = spQIndex sp
      seedMap   = spSeed sp
      n         = length (spQubits sp)
      eps       = ssEpsilon s

      -- Score of a split without searching (same score the beam uses).
      ids        = Map.keys qIndexMap
      summaries  = summarizeChunks ids circ
      scoreOf pm = moCost ops ids summaries (fst (splitOfPartMap qIndexMap pm))
      cfg = BeamConfig { bcEpsilon = eps, bcWidth = ssBeamWidth s, bcMaxDepth = ssDepth s
                       , bcPatience = ssPatience s, bcMaxSwaps = 400 }
      (bestMap, searchScore, statsLine)
        | not (ssUseBeamSearch s)  = (seedMap, scoreOf seedMap, "no search")
        | n <= ssExactSplitLimit s =
            let (pm, sc) = exhaustiveSearchWith scoreOf seedMap eps
                count    = length (allBalancedWirePartitions eps seedMap)
            in (pm, sc, "exhaustive, " ++ show count ++ " splits scored")
        | otherwise =
            let (pm, sc, st) = prunedBeamSearch cfg allWiresMovable scoreOf seedMap
            in (pm, sc, "beam, " ++ show (statRounds st) ++ " rounds, "
                        ++ show (statEvaluations st) ++ " splits scored, stopped: "
                        ++ statStopReason st)

      (ids0, ids1) = splitOfPartMap qIndexMap bestMap
      (synthCirc, totalEbits) = moSynth ops circ ids0 ids1

      -- Free each Bell ancilla right after its last use (ebits unchanged).
      distributedCirc = resetAncillasEarly synthCirc
      scoreName = moCostName ops ++ " (no synthesis in search)"
      linearLine
        | not (moLinearBound ops) = Nothing
        | otherwise = Just $ case moMethod ops of
            GeneralizedRank -> "  of which linear parts (rank A12 + rank A21, lower bound): "
            BlockULDU       -> "  lower bound for the linear parts alone (rank A12 + rank A21): "

  reportDist $ "Qubit assignment: " ++ statsLine ++ ", from " ++ seedLabel s
  reportDist $ "Synthesis: " ++ moLabel ops
  reportDist $ "Seed score: " ++ show (scoreOf seedMap)
  reportQpus ids0 ids1
  when (ssShowSteps s) $ reportSynthesisSteps circ ids0 ids1
  reportDist $ "Search score (" ++ scoreName ++ "): " ++ show searchScore
  -- when (ssValidateScore s) $
  --   reportDist $ "Algebraic score validation: " ++
  --                (if searchScore == totalEbits then "PASS" else "MISMATCH")
  when (ssValidateScore s) $
    reportDist $ "Bell-pair count validation: " ++
                 (if countBellPairs synthCirc == totalEbits then "MATCH" else "MISMATCH")
                 ++ " (counted " ++ show (countBellPairs synthCirc)
                 ++ ", reported " ++ show totalEbits ++ ")"
  reportDist $ "Ebit cost: " ++ show totalEbits
  case linearLine of
    Just l  -> reportDist $ l ++ show (linearLowerBoundSplitCost ids summaries ids0)
    Nothing -> reportDist "  (no per-chunk linear lower bound: held ancillas can cover A12 / A21)"
  mapM_ reportDist (moReport ops ids0 ids1)
  reportAncillas distributedCirc
  reportDist $ "Max ancillas in use at once (resets at chunk end): " ++
               show (maxAncillasInUse synthCirc)
  reportDistribution (verifyDist distributedCirc (partitionsOf ids0 ids1))
  return distributedCirc

buildDistributedCircuitWith :: SplitStrategy -> SplitSearchSettings
                            -> Int -> [ID] -> [Primitive] -> IO [Primitive]
buildDistributedCircuitWith strategy settings numParts qubits circ0
  | numParts /= 2 = ioError . userError $
      "buildDistributedCircuit: supports exactly 2 QPUs, got " ++ show numParts
  | otherwise = do
      -- Section 3.1 (HBoundarySearch only): Swap and CZ are CNOT-dihedral, so
      -- fold them into the phase chunks before anything else looks at chunks.
      let (circL, nLin)
            | strategy == HBoundarySearch = linearizeCliffords circ0
            | otherwise                   = (circ0, 0)
      when (strategy == HBoundarySearch) $
        reportDist $ "Swap / CZ gates folded into CNOT-dihedral chunks (Sec. 3.1): " ++ show nLin
      sp <- mkSplitProblem settings qubits circL
      reportDist $ "Split strategy: " ++ show strategy
      case strategy of
        AlgebraicSearch                 -> runAlgebraicSearchWith           generalizedOps settings sp
        LegacyAlgebraicSearch           -> runAlgebraicSearchWith           legacyOps      settings sp
        HBoundarySearch                 ->
          runAlgebraicSearchWith
            (hBoundaryOps (hBoundarySettingsOf settings) (Map.keys (spQIndex sp)) (spCirc sp))
            settings sp

buildDistributedCircuit :: Int -> [ID] -> [Primitive] -> IO [Primitive]
buildDistributedCircuit numParts qubits circ =
  buildDistributedCircuitWith strategy settings numParts qubits circ
  where
    strategy = AlgebraicSearch
    settings = defaultSplitSearchSettings
                 { ssValidateScore = True
                 , ssUseCNOTSeed = False
                 }

-- | Generalized ranksynth Sections 3, 3.1 and 3.2:
buildDistributedCircuitHBoundary :: Int -> [ID] -> [Primitive] -> IO [Primitive]
buildDistributedCircuitHBoundary = buildDistributedCircuitWith HBoundarySearch hBoundarySearchSettings

hBoundarySearchSettings :: SplitSearchSettings
hBoundarySearchSettings = defaultSplitSearchSettings
  { ssValidateScore = True
  , ssUseCNOTSeed   = False
  , ssPoolTieBreak  = True          -- pool: window-aware tie-break
  , ssPoolMaxHeld   = Nothing       -- pool: no cap on held ancillas
  , ssPoolLookahead = 4             -- pool: look-ahead over the next chunks
  , ssPoolHorizon   = 32            -- pool: segments followed for a window
  , ssHClearLocal  = True           -- Section 3
  , ssHGlobalPlan  = GlobalForced     -- Section 3.1, final circuit and report only
  , ssHGlobalLimit = 512            -- above this many phase terms, 3.1 is skipped
  , ssHRelaxH      = RelaxOn        -- Section 3.2
  }