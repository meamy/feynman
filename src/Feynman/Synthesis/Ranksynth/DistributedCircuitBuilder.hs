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
import Feynman.Synthesis.Ranksynth.CatStateOptimizer (fusePersistentCats, fusePersistentCatsSpan, preservesZValue)
import Feynman.Synthesis.Ranksynth.DistributedSynthesis
import Feynman.Synthesis.Ranksynth.Report

import Data.List (foldl', groupBy, sort)
import Data.Ord (comparing)

import Data.Map (Map)
import qualified Data.Map as Map

import Data.Set (Set)
import qualified Data.Set as Set

import Control.Monad (when)

data EvaluatedSplit = EvaluatedSplit
  { evaluatedSource    :: String
  , evaluatedMap       :: Map Vertex Block
  , evaluatedCircuit   :: [Primitive]
  , evaluatedRawEbits  :: Int
  , evaluatedSaved     :: Int
  , evaluatedEbits     :: Int
  , evaluatedAlgebraic :: Int
  , evaluatedPredicted :: Int
  , evaluatedValid     :: Bool
  }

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

-- | The bases a chunk imports under a split (generalized rank synthesis), as
--   ((direction, index), vector in 'ids' coordinates). Direction 0 = into
--   QPU0, 1 = into QPU1. Computed in exactly the coordinates and element order
--   synthesizeUnderQubitSplit uses, so the vectors match the synthesized cats.
phaseImportsForSplit :: [ID] -> [ID] -> ChunkSummary -> (Int, [((Int, Int), F2Vec)])
phaseImportsForSplit ids ids0 cs =
  (gsCost plan, tag 0 (gsImport0 plan) ++ tag 1 (gsImport1 plan))
  where
    (ordered, _, plan) = chunkPlanForSplit ids ids0 cs
    tag d = zipWith (\i p -> ((d, i), reorderParity ordered ids p)) [0 ..]

-- | The Z-correction wires each receiving ancilla uses when it is
--   disentangled at the end of the chunk, keyed like 'phaseImportsForSplit'
--   ((direction, index) = the same Bell ancilla), in 'ids' coordinates.
chunkClosingsForSplit :: [ID] -> [ID] -> ChunkSummary -> [((Int, Int), F2Vec)]
chunkClosingsForSplit ids ids0 cs = tag 0 corr0 ++ tag 1 corr1
  where
    (ordered, a, plan) = chunkPlanForSplit ids ids0 cs
    (corr0, corr1)     = generalizedCorrections (length ids0) a plan
    tag d = zipWith (\i p -> ((d, i), reorderParity ordered ids p)) [0 ..]

-- | A chunk's plan in exactly the coordinates and element order that
--   synthesizeUnderQubitSplit uses (QPU0 wires first), so imported bases and
--   corrections match the synthesized cats gate for gate.
chunkPlanForSplit :: [ID] -> [ID] -> ChunkSummary -> ([ID], F2Mat, GeneralizedSplit)
chunkPlanForSplit ids ids0 cs = (ordered, a, generalizedRankSplitMat mask0 mask1 a ps)
  where
    side0          = Set.fromList ids0
    ordered        = ids0 ++ [q | q <- ids, Set.notMember q side0]
    (mask0, mask1) = splitMasks ordered ids0
    -- Synthesis reads parities from a Map keyed in 'ordered' coordinates.
    ps             = sort (map (reorderParity ids ordered) (chunkParities cs))
    a              = reorderForSplit ids ordered (chunkFinal cs)

-- Indices [start,end) of CNOT/X/Z-phase chunks in the ORIGINAL circuit.
phaseChunkBounds :: [Primitive] -> [(Int, Int)]
phaseChunkBounds circ =
  [ (start, start + length chunk)
  | (start, chunk) <- zip offsets chunks, isPP (head chunk) ]
  where
    chunks = groupBy (\a b -> isPP a == isPP b) circ
    offsets = scanl (+) 0 (map length chunks)

sourceInvalidations :: [ID] -> [Primitive] -> Map ID (Set Int)
sourceInvalidations ids circ = foldl' visit initial (zip [0 :: Int ..] circ)
  where
    initial = Map.fromList [(q, Set.empty) | q <- ids]
    visit acc (i, gate) = foldl' (mark gate i) acc (getArgs gate)
    mark gate i acc q
      | Map.member q acc && not (preservesZValue q gate) =
          Map.adjust (Set.insert i) q acc
      | otherwise = acc

reorderParity :: [ID] -> [ID] -> F2Vec -> F2Vec
reorderParity ids ordered v =
  let positions = Map.fromList (zip ids [0 :: Int ..])
  in fromBits (reverse [v @. (positions Map.! q) | q <- ordered])


basisStableInOriginal :: [ID] -> Map ID (Set Int) -> Int -> Int -> F2Vec -> Bool
basisStableInOriginal ids invalidations lo hi basis =
  and [not (basis @. i) || noBarrier q
      | (i, q) <- zip [0 :: Int ..] ids]
  where
    noBarrier q =
      case Set.lookupGE lo (Map.findWithDefault Set.empty q invalidations) of
        Nothing -> True
        Just j -> j >= hi

predictedPersistenceSaving :: [ID] -> [ChunkSummary] -> [(Int, Int)] -> Map ID (Set Int) -> [ID] -> Int
predictedPersistenceSaving ids summaries bounds invalidations ids0 =
  sum [ reusable cs cs' end start'
      | ((cs, (_, end)), (cs', (start', _))) <- zip chunks (drop 1 chunks) ]
  where
    chunks = zip summaries bounds
    reusable cs cs' end start' =
      let closes = chunkClosingsForSplit ids ids0 cs
          opens  = Map.fromList (snd (phaseImportsForSplit ids ids0 cs'))
      in length [ () | (key, w) <- closes
                     , Map.lookup key opens == Just w
                     , basisStableInOriginal ids invalidations end start' w ]

-- | Legacy: the phase bases a chunk imports under the old pipeline
--   (Edmonds phase split, then one rank factorization per direction).
legacyPhaseImportsForSplit :: [ID] -> [ID] -> ChunkSummary -> (Int, [((Int, Int), F2Vec)])
legacyPhaseImportsForSplit ids ids0 cs =
  (cost, tag 0 (importedBasis s0 mask0 mask1) ++ tag 1 (importedBasis s1 mask1 mask0))
  where
    side0          = Set.fromList ids0
    ordered        = ids0 ++ [q | q <- ids, Set.notMember q side0]
    (mask0, mask1) = splitMasks ordered ids0
    -- Synthesis reads parities from a Map keyed in 'ordered' coordinates.
    ps             = sort (map (reorderParity ids ordered) (chunkParities cs))
    (s0, s1, cost) = matroidPhaseSplit mask0 mask1 ps
    tag d          = zipWith (\i p -> ((d, i), reorderParity ordered ids p)) [0 ..]

-- | Legacy: the original persistence prediction (same imported basis vector
--   in two chunks, sources unchanged in the original circuit in between).
legacyPredictedPersistenceSaving :: [ID] -> [ChunkSummary] -> [(Int, Int)] -> Map ID (Set Int) -> [ID] -> Int
legacyPredictedPersistenceSaving ids summaries bounds invalidations ids0 =
  fst $ foldl' step (0, Map.empty) (zip bounds summaries)
  where
    step (saved, previous) ((start, end), cs) =
      let (_, imports) = legacyPhaseImportsForSplit ids ids0 cs
          reusable (key, basis) =
            case Map.lookup key previous of
              Just (oldBasis, oldStart) ->
                oldBasis == basis &&
                basisStableInOriginal ids invalidations oldStart end basis
              Nothing -> False
          savedHere = length (filter reusable imports)
          previous' = foldl' (\acc (key, basis) ->
                                Map.insert key (basis, start) acc)
                            previous imports
      in (saved + savedHere, previous')

{- Synthesis methods
   Every search strategy runs with one of two synthesis methods. MethodOps
   collects everything that depends on the method, so each strategy is
   written once and the legacy strategies are the same code with the legacy
   MethodOps. -}

data MethodOps = MethodOps
  { moMethod    :: SynthMethod
  , moLabel     :: String   -- name in the reports
  , moCostName  :: String   -- name of the algebraic search score in the reports
  , moSynth     :: [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
  , moCost      :: [ID] -> [ChunkSummary] -> [ID] -> Int
  , moPredicted :: [ID] -> [ChunkSummary] -> [(Int, Int)] -> Map ID (Set Int) -> [ID] -> Int
  , moFuse      :: [Primitive] -> ([Primitive], Int)
  }

methodOps :: SynthMethod -> MethodOps
methodOps GeneralizedRank = MethodOps
  { moMethod    = GeneralizedRank
  , moLabel     = "generalized rank pipeline"
  , moCostName  = "generalized rank: rank A12 + rank A21 + contracted Edmonds"
  , moSynth     = synthesizeUnderQubitSplitWith GeneralizedRank
  , moCost      = algebraicSplitCost
  , moPredicted = predictedPersistenceSaving
  , moFuse      = fusePersistentCats
  }
methodOps BlockULDU = MethodOps
  { moMethod    = BlockULDU
  , moLabel     = "legacy ULDU pipeline"
  , moCostName  = "legacy: Edmonds phase + exact ULDU ranks"
  , moSynth     = synthesizeUnderQubitSplitWith BlockULDU
  , moCost      = legacyAlgebraicSplitCost
  , moPredicted = legacyPredictedPersistenceSaving
  , moFuse      = fusePersistentCatsSpan
  }

generalizedOps, legacyOps :: MethodOps
generalizedOps = methodOps GeneralizedRank
legacyOps      = methodOps BlockULDU

persistenceAwareSplitCostWith :: MethodOps -> [ID] -> [ChunkSummary] -> [(Int, Int)]
                              -> Map ID (Set Int) -> [ID] -> Int
persistenceAwareSplitCostWith ops ids summaries bounds invalidations ids0 =
  let raw = moCost ops ids summaries ids0
      saved = moPredicted ops ids summaries bounds invalidations ids0
  in max 0 (raw - saved)

persistenceAwareSplitCost :: [ID] -> [ChunkSummary] -> [(Int, Int)] 
                          -> Map ID (Set Int) -> [ID] -> Int
persistenceAwareSplitCost = persistenceAwareSplitCostWith generalizedOps

lexicographicSplitScoreWith :: MethodOps -> [ID] -> [ChunkSummary] -> [(Int, Int)]
                            -> Map ID (Set Int) -> [ID] -> (Int, Int)
lexicographicSplitScoreWith ops ids summaries bounds invalidations ids0 =
  let raw = moCost ops ids summaries ids0
      reuse = moPredicted ops ids summaries bounds invalidations ids0
  in (raw, negate reuse)

lexicographicSplitScore :: [ID] -> [ChunkSummary] -> [(Int, Int)] 
                        -> Map ID (Set Int) -> [ID] -> (Int, Int)
lexicographicSplitScore = lexicographicSplitScoreWith generalizedOps

persistenceScoreBreakdownWith :: MethodOps -> [ID] -> [ChunkSummary] -> [(Int, Int)]
                              -> Map ID (Set Int) -> [ID] -> (Int, Int, Int)
persistenceScoreBreakdownWith ops ids summaries bounds invalidations ids0 =
  let raw = moCost ops ids summaries ids0
      reuse = moPredicted ops ids summaries bounds invalidations ids0
  in (raw, reuse, max 0 (raw - reuse))

persistenceScoreBreakdown :: [ID] -> [ChunkSummary] -> [(Int, Int)] 
                          -> Map ID (Set Int) -> [ID] -> (Int, Int, Int)
persistenceScoreBreakdown = persistenceScoreBreakdownWith generalizedOps

betterFinalist :: EvaluatedSplit -> EvaluatedSplit -> EvaluatedSplit
betterFinalist x y
  | evaluatedValid x && not (evaluatedValid y) = x
  | evaluatedValid y && not (evaluatedValid x) = y
  | evaluatedEbits x <= evaluatedEbits y = x
  | otherwise = y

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

-- Validate a candidate against the actual (non-persistent) synthesized cost.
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

-- | Algebraic beam search: minimize RAW cost first; prefer predicted
beamSearchQubitSplitPersistenceTieBreakWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                                            -> Double -> Int -> Int -> (Map Vertex Block, (Int, Int))
beamSearchQubitSplitPersistenceTieBreakWith ops circ qIndexMap seed eps beamWidth depth =
  let (pm, s, _) = prunedBeamSearch cfg allWiresMovable score seed
  in (pm, s)
  where
    cfg = BeamConfig { bcEpsilon = eps, bcWidth = beamWidth, bcMaxDepth = depth
                     , bcPatience = Nothing, bcMaxSwaps = 400 }
    ids = Map.keys qIndexMap
    summaries = summarizeChunks ids circ
    bounds = phaseChunkBounds circ
    invalidations = sourceInvalidations ids circ
    score pm = lexicographicSplitScoreWith ops ids summaries bounds invalidations
                 (fst (splitOfPartMap qIndexMap pm))

beamSearchQubitSplitPersistenceTieBreak :: [Primitive] -> Map ID Int -> Map Vertex Block 
                                        -> Double -> Int -> Int -> (Map Vertex Block, (Int, Int))
beamSearchQubitSplitPersistenceTieBreak = beamSearchQubitSplitPersistenceTieBreakWith generalizedOps

-- | Small-circuit exhaustive version, again with algebra-only scoring.
exhaustiveQubitSplitPersistenceTieBreakWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                                            -> Double -> (Map Vertex Block, (Int, Int))
exhaustiveQubitSplitPersistenceTieBreakWith ops circ qIndexMap seed =
  exhaustiveSearchWithLexicographic score seed
  where
    ids = Map.keys qIndexMap
    summaries = summarizeChunks ids circ
    bounds = phaseChunkBounds circ
    invalidations = sourceInvalidations ids circ
    score pm = lexicographicSplitScoreWith ops ids summaries bounds invalidations
                 (fst (splitOfPartMap qIndexMap pm))

exhaustiveQubitSplitPersistenceTieBreak :: [Primitive] -> Map ID Int -> Map Vertex Block 
                                        -> Double -> (Map Vertex Block, (Int, Int))
exhaustiveQubitSplitPersistenceTieBreak = exhaustiveQubitSplitPersistenceTieBreakWith generalizedOps

{- Cat Fusion Optimizer -}
-- | Actual ebits of a split after cat fusion, and the raw (pre-fusion) count.
-- Same pipeline evaluateFinalist runs, so the score is exact.
fusedSplitCostWith :: MethodOps -> [Primitive] -> [ID] -> [ID] -> (Int, Int)
fusedSplitCostWith ops circ ids0 ids1 =
  let (rawCirc, rawEbits) = moSynth ops circ ids0 ids1
      (_, saved)          = moFuse ops rawCirc
  in (max 0 (rawEbits - saved), rawEbits)

fusedSplitCost :: [Primitive] -> [ID] -> [ID] -> (Int, Int)
fusedSplitCost = fusedSplitCostWith generalizedOps

-- | Lexicographic: fewest ebits after fusion first; on ties prefer fewer raw
-- ebits (the split that relies less on fusion).
fusedSplitScoreWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block -> (Int, Int)
fusedSplitScoreWith ops circ qIndexMap pm =
  let (ids0, ids1) = splitOfPartMap qIndexMap pm
  in fusedSplitCostWith ops circ ids0 ids1

fusedSplitScore :: [Primitive] -> Map ID Int -> Map Vertex Block -> (Int, Int)
fusedSplitScore = fusedSplitScoreWith generalizedOps

beamSearchQubitSplitFusedWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                              -> Double -> Int -> Int -> Maybe Int
                              -> (Map Vertex Block, (Int, Int), SearchStats)
beamSearchQubitSplitFusedWith ops circ qIndexMap seed eps beamWidth depth patience =
  prunedBeamSearch cfg allWiresMovable (fusedSplitScoreWith ops circ qIndexMap)
                   (repairBalance eps seed)
  where
    cfg = BeamConfig { bcEpsilon = eps , bcWidth = beamWidth , bcMaxDepth = depth
                    ,bcPatience = patience
                    , bcMaxSwaps = 400 }

beamSearchQubitSplitFused :: [Primitive] -> Map ID Int -> Map Vertex Block
                          -> Double -> Int -> Int -> Maybe Int
                          -> (Map Vertex Block, (Int, Int), SearchStats)
beamSearchQubitSplitFused = beamSearchQubitSplitFusedWith generalizedOps

exhaustiveQubitSplitFusedWith :: MethodOps -> [Primitive] -> Map ID Int -> Map Vertex Block
                              -> Double -> (Map Vertex Block, (Int, Int))
exhaustiveQubitSplitFusedWith ops circ qIndexMap =
  exhaustiveSearchWithLexicographic (fusedSplitScoreWith ops circ qIndexMap)

exhaustiveQubitSplitFused :: [Primitive] -> Map ID Int -> Map Vertex Block
                          -> Double -> (Map Vertex Block, (Int, Int))
exhaustiveQubitSplitFused = exhaustiveQubitSplitFusedWith generalizedOps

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

searchModeLabel :: SplitSearchSettings -> Int -> String
searchModeLabel s n
  | not (ssUseBeamSearch s)  = "no search"
  | n <= ssExactSplitLimit s = "exhaustive search"
  | otherwise                = "beam search"

partitionsOf :: [ID] -> [ID] -> Map ID Int
partitionsOf ids0 ids1 = Map.fromList ([ (q, 0) | q <- ids0 ] ++ [ (q, 1) | q <- ids1 ])

-- | Bell-pair ancillas introduced by distribution (bellA*, bellB*, bellL*).
-- Same prefix test verifyDist uses.
isBellAncilla :: ID -> Bool
isBellAncilla q = take 4 q == "bell"

-- | Peak number of Bell-pair ancillas live at the same time in a distributed
-- circuit. An ancilla is live from the first gate that touches it until its
-- Reset (a measured-but-not-yet-reset ancilla still occupies a qubit, and is
-- still read as a classical control). An ID freed by Reset and touched again
-- later is counted again from that point.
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

{- Strategy 1: algebraic score, no fusion -}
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
      linearLine = case moMethod ops of
        GeneralizedRank -> "  of which linear parts (rank A12 + rank A21, lower bound): "
        BlockULDU       -> "  lower bound for the linear parts alone (rank A12 + rank A21): "

  reportDist $ "Qubit assignment: " ++ statsLine ++ ", from " ++ seedLabel s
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
  reportDist $ linearLine ++ show (linearLowerBoundSplitCost ids summaries ids0)
  reportAncillas distributedCirc
  reportDist $ "Max ancillas in use at once (resets at chunk end): " ++
               show (maxAncillasInUse synthCirc)
  reportDistribution (verifyDist distributedCirc (partitionsOf ids0 ids1))
  return distributedCirc

{- Strategy 2: algebraic score with persistence tie-break, finalists fused -}
runPersistenceTieBreakSearch :: SplitSearchSettings -> SplitProblem -> IO [Primitive]
runPersistenceTieBreakSearch = runPersistenceTieBreakSearchWith generalizedOps

runPersistenceTieBreakSearchWith :: MethodOps -> SplitSearchSettings -> SplitProblem -> IO [Primitive]
runPersistenceTieBreakSearchWith ops s sp = do
  let circ      = spCirc sp
      qIndexMap = spQIndex sp
      seedMap   = spSeed sp
      n         = length (spQubits sp)
      eps       = ssEpsilon s
      useBeam   = ssUseBeamSearch s
      exact     = n <= ssExactSplitLimit s

      ids           = Map.keys qIndexMap
      summaries     = summarizeChunks ids circ
      bounds        = phaseChunkBounds circ
      invalidations = sourceInvalidations ids circ

      -- Both scores operate on algebraic summaries; neither synthesizes.
      rawScoreOf pm =
        moCost ops ids summaries (fst (splitOfPartMap qIndexMap pm))
      tieScoreOf pm =
        lexicographicSplitScoreWith ops ids summaries bounds invalidations
          (fst (splitOfPartMap qIndexMap pm))

      (baselineMap, baselineScore)
        | not useBeam = (seedMap, rawScoreOf seedMap)
        | exact       = exhaustiveQubitSplitAlgebraicWith ops circ qIndexMap seedMap eps
        | otherwise   = beamSearchQubitSplitAlgebraicWith ops circ qIndexMap seedMap
                                                          eps (ssBeamWidth s) (ssDepth s)

      -- Persistence predicts only tie order. Raw algebraic cost is ALWAYS
      -- the first element of the ordering pair (raw, -predictedSaving).
      (tieMap, tieScore)
        | not useBeam = (seedMap, tieScoreOf seedMap)
        | exact       = exhaustiveQubitSplitPersistenceTieBreakWith ops circ qIndexMap seedMap eps
        | otherwise   = beamSearchQubitSplitPersistenceTieBreakWith ops circ qIndexMap seedMap
                                                                    eps (ssBeamWidth s) (ssDepth s)

      -- Preserve the baseline in case the tie-aware beam follows a worse
      -- route. When both searches choose the same map, synthesize once.
      finalists
        | not (ssCompareRawBaseline s) || baselineMap == tieMap =
            [("persistence tie-break", tieMap)]
        | otherwise =
            [("raw-algebraic baseline", baselineMap),
             ("persistence tie-break", tieMap)]

      evaluateFinalist (origin, pm) =
        let (fIds0, fIds1) = splitOfPartMap qIndexMap pm
            (rawPredicted, reusePredicted, _) =
              persistenceScoreBreakdownWith ops ids summaries bounds invalidations fIds0
            -- Finalists only: this is NEVER called by a beam score.
            (rawCirc, rawEbits) = moSynth ops circ fIds0 fIds1
            (optCirc, saved)    = moFuse ops rawCirc
            total               = max 0 (rawEbits - saved)
        in EvaluatedSplit
             { evaluatedSource    = origin
             , evaluatedMap       = pm
             , evaluatedCircuit   = optCirc
             , evaluatedRawEbits  = rawEbits
             , evaluatedSaved     = saved
             , evaluatedEbits     = total
             , evaluatedAlgebraic = rawPredicted
             , evaluatedPredicted = reusePredicted
             , evaluatedValid     = verifyDist optCirc (partitionsOf fIds0 fIds1)
             }

      evaluated    = map evaluateFinalist finalists
      winner       = foldl1 betterFinalist evaluated
      (ids0, ids1) = splitOfPartMap qIndexMap (evaluatedMap winner)

  reportDist $ "Qubit assignment: " ++ searchModeLabel s n ++ " from " ++ seedLabel s
  reportDist $ "Search objective: lexicographic (" ++ moCostName ops ++ ", -predicted reuse)"
  reportDist $ "Raw baseline search score: " ++ show baselineScore
  reportDist $ "Tie-break search score (raw, -reuse): " ++ show tieScore
  reportDist $ "Finalists synthesized after search: " ++ show (length finalists)
  mapM_ (\e -> do
    reportDist $ "  Finalist " ++ evaluatedSource e ++
                 ": algebraic=" ++ show (evaluatedAlgebraic e) ++
                 ", predicted reuse=" ++ show (evaluatedPredicted e) ++
                 ", actual saved=" ++ show (evaluatedSaved e) ++
                 ", actual ebits=" ++ show (evaluatedEbits e) ++
                 ", distribution=" ++ (if evaluatedValid e then "PASS" else "FAILED")
    when (ssValidateScore s) $
      reportDist $ "    Algebraic-vs-raw-synthesis: " ++
        (if evaluatedAlgebraic e == evaluatedRawEbits e
         then "PASS" else "MISMATCH")) evaluated

  reportDist $ "Selected finalist: " ++ evaluatedSource winner
  reportQpus ids0 ids1
  when (ssShowSteps s) $ reportSynthesisSteps circ ids0 ids1
  reportDist $ "Raw algebraic cost: " ++ show (evaluatedAlgebraic winner)
  reportDist $ "Predicted persistence saving (tie-break only): " ++
               show (evaluatedPredicted winner)
  reportDist $ "Actual fusion saving: " ++ show (evaluatedSaved winner)
  reportDist $ "Ebit cost: " ++ show (evaluatedEbits winner)
  reportAncillas (evaluatedCircuit winner)
  reportDistribution (evaluatedValid winner)
  return (evaluatedCircuit winner)

{- Strategy 3: synthesize + cat-fuse every candidate -}
runFusedSearch :: SplitSearchSettings -> SplitProblem -> IO [Primitive]
runFusedSearch = runFusedSearchWith generalizedOps

runFusedSearchWith :: MethodOps -> SplitSearchSettings -> SplitProblem -> IO [Primitive]
runFusedSearchWith ops s sp = do
  let circ      = spCirc sp
      qIndexMap = spQIndex sp
      seedMap   = spSeed sp
      n         = length (spQubits sp)
      eps       = ssEpsilon s

      -- Search: every candidate is synthesized and cat-fused.
      (bestMap, searchScore, statsLine)
        | not (ssUseBeamSearch s) =
            (seedMap, fusedSplitScoreWith ops circ qIndexMap seedMap, "no search")
        | n <= ssExactSplitLimit s =
            let (pm, sc) = exhaustiveQubitSplitFusedWith ops circ qIndexMap seedMap eps
                count    = length (allBalancedWirePartitions eps seedMap)
            in (pm, sc, "exhaustive, " ++ show count ++ " splits synthesized")
        | otherwise =
            let (pm, sc, st) = beamSearchQubitSplitFusedWith ops circ qIndexMap seedMap
                                 eps (ssBeamWidth s) (ssDepth s) (ssPatience s)
            in (pm, sc, "beam, " ++ show (statRounds st) ++ " rounds, "
                        ++ show (statEvaluations st) ++ " splits synthesized, stopped: "
                        ++ statStopReason st)

      -- Final synthesis of the chosen split.
      (ids0, ids1)        = splitOfPartMap qIndexMap bestMap
      (rawCirc, rawEbits) = moSynth ops circ ids0 ids1
      (optCirc, saved)    = moFuse ops rawCirc
      distCirc            = resetAncillasEarly optCirc
      totalEbits          = max 0 (rawEbits - saved)

  reportDist $ "Qubit assignment: " ++ statsLine ++ ", from " ++ seedLabel s
  reportDist $ "Search objective: synthesize + cat fusion (ebits after fusion, raw ebits)"
  reportQpus ids0 ids1
  when (ssShowSteps s) $ reportSynthesisSteps circ ids0 ids1
  reportDist $ "Search score: " ++ show searchScore
  when (ssValidateScore s) $
    reportDist $ "Search-score-vs-synthesis: " ++
      (if searchScore == (totalEbits, rawEbits) then "PASS" else "MISMATCH")
  reportDist $ "Raw ebits (before fusion): " ++ show rawEbits
  reportDist $ "Fusion saving: " ++ show saved
  reportDist $ "Ebit cost: " ++ show totalEbits
  reportAncillas distCirc
  reportDistribution (verifyDist distCirc (partitionsOf ids0 ids1))
  return distCirc

buildDistributedCircuitWith :: SplitStrategy -> SplitSearchSettings
                            -> Int -> [ID] -> [Primitive] -> IO [Primitive]
buildDistributedCircuitWith strategy settings numParts qubits circ
  | numParts /= 2 = ioError . userError $
      "buildDistributedCircuit: supports exactly 2 QPUs, got " ++ show numParts
  | otherwise = do
      sp <- mkSplitProblem settings qubits circ
      reportDist $ "Split strategy: " ++ show strategy
      case strategy of
        AlgebraicSearch                 -> runAlgebraicSearchWith           generalizedOps settings sp
        PersistenceTieBreakSearch       -> runPersistenceTieBreakSearchWith generalizedOps settings sp
        FusedSearch                     -> runFusedSearchWith               generalizedOps settings sp
        LegacyAlgebraicSearch           -> runAlgebraicSearchWith           legacyOps      settings sp
        LegacyPersistenceTieBreakSearch -> runPersistenceTieBreakSearchWith legacyOps      settings sp
        LegacyFusedSearch               -> runFusedSearchWith               legacyOps      settings sp


buildDistributedCircuit :: Int -> [ID] -> [Primitive] -> IO [Primitive]
buildDistributedCircuit numParts qubits circ =
  buildDistributedCircuitWith strategy settings numParts qubits circ
  where
    strategy = AlgebraicSearch
    settings = defaultSplitSearchSettings
                 { ssValidateScore = True
                 , ssUseCNOTSeed = False
                 }