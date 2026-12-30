module Feynman.Synthesis.Ranksynth.HBoundarySynthesis
  ( -- * Settings
    GlobalPlanMode(..)
  , RelaxMode(..)
  , ScheduleMode(..)
  , HBoundarySettings(..)
  , defaultHBoundarySettings
    -- * Section 3.1: swaps and variables
  , linearizeCliffords
  , VarBlock(..)
  , VarModel(..)
  , variableModel
  , GlobalPlan(..)
  , globalSharePlan
    -- * Section 3.2: relaxed chunk targets
  , touchedWires
  , applyRelaxation
  , relaxHook
    -- * Synthesis
  , HBPrepared(..)
  , prepareHBoundary
  , HBResult(..)
  , hBoundaryDetailed
  , synthesizeHBoundaryPrepared
  , synthesizeHBoundary
  , hBoundaryCost
  , hBoundaryReport
    -- * Checks
  , simulateEquivalent
  , hBoundaryExamples
  , scheduleExamples
  , hBoundaryTests
  ) where

import Feynman.Core (Primitive(..), ID, Angle(..), getArgs)
import Feynman.Algebra.Linear
import Feynman.Synthesis.Ranksynth.DistributedSynthesis (verifyDist)
import Feynman.Synthesis.Ranksynth.PooledSynthesis
import Feynman.Synthesis.Ranksynth.AncillaSchedule

import Data.Bits (popCount, testBit, complementBit, clearBit, setBit, shiftR)
import Data.Complex (Complex(..), conjugate, magnitude, mkPolar)
import Data.List (foldl', intercalate, minimumBy)
import Data.Maybe (fromMaybe)
import Data.Ord (comparing)

import Data.Map (Map)
import qualified Data.Map as Map
import qualified Data.Set as Set

import Control.Monad (replicateM, foldM)
import Test.QuickCheck (Gen, Property, choose, elements, vectorOf, forAll, quickCheck, counterexample)

{- Settings-}

-- | How the global share plan of Section 3.1 is used.
data GlobalPlanMode
  = GlobalOff       -- ^ no global plan: per-chunk placement only
  | GlobalTieBreak  -- ^ the plan's placement breaks ties between chunk-optimal splits
  | GlobalForced    -- ^ the plan's placement is used as it is
  | GlobalBest      -- ^ run tie-break, forced and per-chunk; keep the fewest ebits
  deriving (Show, Eq, Enum, Bounded)

-- | Whether a chunk before a barrier may end in a relaxed map (Section 3.2).
data RelaxMode
  = RelaxOff   -- ^ every chunk ends in its exact linear map
  | RelaxOn    -- ^ 'relaxHook' at every chunk followed by a barrier and a chunk
  | RelaxBest  -- ^ run both; keep the fewest ebits (ties: RelaxOff)
  deriving (Show, Eq, Enum, Bounded)

data HBoundarySettings = HBoundarySettings
  { hbPool        :: PoolSettings    -- ^ pool knobs (tie-break, cap, look-ahead, horizon)
  , hbClearLocal  :: Bool            -- ^ Section 3 rule at barriers (False: original evict rule)
  , hbGlobalPlan  :: GlobalPlanMode  -- ^ Section 3.1 single matroid problem
  , hbGlobalLimit :: Int             -- ^ skip the global plan above this many phase terms
  , hbRelaxH      :: RelaxMode       -- ^ Section 3.2 relaxed chunk targets
  , hbSchedule    :: ScheduleMode    -- ^ Section 4 order of shares and phases (fewer ancillas);
                                     --   needs hbClearLocal = True
  } deriving (Show)

defaultHBoundarySettings :: HBoundarySettings
defaultHBoundarySettings = HBoundarySettings
  { hbPool        = defaultPoolSettings
  , hbClearLocal  = True
  , hbGlobalPlan  = GlobalBest
  , hbGlobalLimit = 512
  , hbRelaxH      = RelaxBest
  , hbSchedule    = ScheduleSplit
  }

poolFor :: HBoundarySettings -> PoolSettings
poolFor cfg = (hbPool cfg) { psBarrier = if hbClearLocal cfg then ClearLocal else EvictKilled }

{-----------------------------------
 Section 3.1: swaps are linear
 -----------------------------------}

-- | Rewrite Swap and CZ as CNOT-dihedral gates, so they join the phase
--   chunks instead of cutting them (and a Swap or CZ across the split is
--   paid for by the chunk's rank instead of being an illegal barrier gate):
--
--   > Swap a b = CNOT a b; CNOT b a; CNOT a b
--   > CZ a b   = S a; S b; CNOT a b; S* b; CNOT a b
--
--   Returns the new circuit and the number of rewritten gates.
linearizeCliffords :: [Primitive] -> ([Primitive], Int)
linearizeCliffords circ = (concatMap rewrite circ, length (filter isRewritten circ))
  where
    rewrite (Swap a b) = [CNOT a b, CNOT b a, CNOT a b]
    rewrite (CZ a b)   = [S a, S b, CNOT a b, Sinv b, CNOT a b]
    rewrite g          = [g]
    isRewritten (Swap _ _) = True
    isRewritten (CZ _ _)   = True
    isRewritten _          = False

{-Section 3.1: variables-}

-- | One CNOT-dihedral block written over the variables.
data VarBlock = VarBlock
  { vbSegment :: Int               -- ^ position of the block in the segment list
  , vbTerms   :: [(F2Vec, F2Vec)]  -- ^ nonzero phase terms: (over the block input wires, over the variables)
  , vbOutput  :: [F2Vec]           -- ^ row i: value of wire i at the block end, over the variables
  , vbFixed   :: Maybe [Int]       -- ^ Just touched wires: the block is followed by a barrier and
                                   --   another block, so Section 3.2 may relax its other rows
  }

-- | The variables of a circuit: one per input wire, and one fresh variable
--   for every wire a barrier gate changes (the output of an H). Variable v
--   is owned by the QPU of wire (vmOwner !! v); its bit in every vector is v.
data VarModel = VarModel
  { vmWidth  :: Int
  , vmOwner  :: [Int]
  , vmFresh  :: Int
  , vmBlocks :: [VarBlock]
  }

-- | Follow the wire values over the variables through the segments.
--   Split-independent: compute it once per circuit.
variableModel :: [ID] -> [Segment] -> VarModel
variableModel ids segs =
  VarModel { vmWidth = vw, vmOwner = [0 .. nw - 1] ++ events
           , vmFresh = length events, vmBlocks = reverse blocks }
  where
    nw     = length ids
    events = [ j | BarrierSegment gs _ <- segs, g <- gs, j <- changedWires ids g ]
    vw     = nw + length events
    zero   = bitVec vw (0 :: Int)

    (_, _, blocks) = foldl' step ([ bitI vw i | i <- [0 .. nw - 1] ], nw, [])
                            (zip3 [0 ..] segs fixedAt)

    -- Touched wires of the next barrier, when another block follows it.
    fixedAt = [ case (s1, s2) of
                  (Just (BarrierSegment gs _), Just PPSegment{}) -> Just (touchedWires ids gs)
                  _                                              -> Nothing
              | (s1, s2) <- zip (map Just (drop 1 segs) ++ repeat Nothing)
                                (map Just (drop 2 segs) ++ repeat Nothing) ]

    -- Combine wire values: the parity v over the wires, over the variables.
    over ws v = foldl' (+) zero [ w | (j, w) <- zip [0 :: Int ..] ws, v @. j ]

    step (ws, next, acc) (k, seg, fixed) = case seg of
      PPSegment phases a _ _ ->
        let terms = [ (p, over ws p) | (p, _) <- phases, popCount p /= 0 ]
            outs  = map (over ws) (toList a)
        in (outs, next, VarBlock k terms outs fixed : acc)
      BarrierSegment gs _ ->
        let changed       = [ j | g <- gs, j <- changedWires ids g ]
            fresh (w, x) j = ([ if i == j then bitI vw x else u | (i, u) <- zip [0 ..] w ], x + 1)
            (ws', next')  = foldl' fresh (ws, next) changed
        in (ws', next', acc)

{-Section 3.1: one matroid problem for the whole circuit-}

data GlobalPlan = GlobalPlan
  { gpPlace  :: Map Int (Map F2Vec Bool)  -- ^ block -> phase parity (block input wires) -> on QPU0?
  , gpBound  :: Int                       -- ^ rank(R0 u pi_1 E) + rank(R1 u pi_0 (S - E)), a lower bound
  , gpLinear :: (Int, Int)                -- ^ (rank R0, rank R1): the linear parts alone
  , gpTerms  :: Int                       -- ^ phase terms in the problem
  }

-- | Solve the sharing problem of all blocks at once (Section 3.1) for the
--   split with QPU0 wires 'ids0'. R0 is spanned by the QPU1-variable parts
--   of the QPU0 wires at every block end (the B^i), R1 by the QPU0-variable
--   parts of the QPU1 wires (the C^i); the phase terms of every block are
--   the ground set. With relax = True (Section 3.2), a block that a barrier
--   and another block follow adds only the rows of the touched wires: its
--   other rows may end in any basis of their span, so they force nothing.
globalSharePlan :: Bool -> [ID] -> VarModel -> [ID] -> GlobalPlan
globalSharePlan relax ids vm ids0 =
  GlobalPlan { gpPlace  = place
             , gpBound  = gsCost gs
             , gpLinear = gsLinear gs
             , gpTerms  = length terms }
  where
    side0Ids = Set.fromList ids0
    side0    = Set.fromList [ j | (j, q) <- zip [0 :: Int ..] ids, Set.member q side0Ids ]
    vOn0     = [ Set.member w side0 | w <- vmOwner vm ]
    vmask0   = fromBits (reverse vOn0)
    vmask1   = fromBits (reverse (map not vOn0))

    keepRow b j = case vbFixed b of
      Just touched | relax -> j `elem` touched
      _                    -> True
    outRows keep = [ r | b <- vmBlocks vm, (j, r) <- zip [0 ..] (vbOutput b)
                       , keepRow b j, keep (Set.member j side0) ]
    rows0    = outRows id
    rows1    = outRows not

    terms    = [ (vbSegment b, p, g) | b <- vmBlocks vm, (p, g) <- vbTerms b ]
    gs       = generalizedRankSplit vmask0 vmask1 rows0 rows1 [ g | (_, _, g) <- terms ]
    place    = Map.fromListWith Map.union
                 [ (k, Map.singleton p onQ0) | ((k, p, _), onQ0) <- zip terms (gsOnQpu0 gs) ]

{-Section 3.2: relaxed chunk targets-}

-- | Indices (into 'ids') of the wires that some gate of the barrier acts on.
--   A map on the other wires commutes with the whole barrier.
touchedWires :: [ID] -> [Primitive] -> [Int]
touchedWires ids gates = [ j | (j, q) <- zip [0 ..] ids, any (\g -> q `elem` getArgs g) gates ]

-- | The Section 3.2 rewrite of a chunk and the next chunk. 'newRows' gives
--   the new row (over the chunk input) of every untouched wire; together
--   they must span the same space as the old untouched rows. With M the
--   matrix that maps the old rows to the new ones (identity on the touched
--   wires), the chunk becomes M A (affine bits M b) and the next chunk
--   becomes A' M^(-1) with phase parities p M^(-1). The third result maps a
--   parity of the new next chunk back to the old one (p' |-> p' M).
--   Any valid 'newRows' gives the same circuit.
applyRelaxation :: Int -> Segment -> Segment -> [Int] -> [(Int, F2Vec)]
                -> (Segment, Segment, F2Vec -> F2Vec)
applyRelaxation nw seg next touched newRows = (seg', next', key)
  where
    (phases, a, aff)    = ppParts seg
    (nphases, na, naff) = ppParts next
    rows    = toList a
    zero    = bitVec nw (0 :: Int)
    tset    = Set.fromList touched
    uIdx    = [ j | j <- [0 .. nw - 1], Set.notMember j tset ]
    coordsU = spanCoordinates [ rows !! j | j <- uIdx ]
    newRow  = Map.fromList newRows

    -- Row i of M: which old rows make up the new row of wire i.
    mRow i
      | Set.member i tset = bitI nw i
      | otherwise =
          let c = fromMaybe (error "applyRelaxation: new row outside the span of the untouched rows")
                            (coordsU (newRow Map.! i))
          in foldl' (+) zero [ bitI nw j | (k, j) <- zip [0 ..] uIdx, c @. (k :: Int) ]
    mRows   = map mRow [0 .. nw - 1]
    solveM  = spanCoordinates mRows
    -- Row i of M^(-1): the combination of rows of M that gives e_i.
    mInv    = [ fromMaybe (error "applyRelaxation: the new rows are not independent")
                          (solveM (bitI nw i)) | i <- [0 .. nw - 1] ]

    -- comb v vs = v (as a row vector) times the matrix with rows vs
    comb v vs = foldl' (+) zero [ x | (j, x) <- zip [0 :: Int ..] vs, v @. j ]
    bvec      = fromBits (reverse aff)

    seg'  = mkPPSegment phases [ comb m rows | m <- mRows ]
                        [ odd (popCount (m * bvec)) | m <- mRows ]
    next' = mkPPSegment [ (comb p mInv, ang) | (p, ang) <- nphases ]
                        [ comb r mInv | r <- toList na ]
                        naff
    key p = comb p mRows

    ppParts (PPSegment ph m af _) = (ph, m, af)
    ppParts _ = error "applyRelaxation: not a phase chunk"

-- | Section 3.2 choice of G. The untouched rows span V. Each QPU's
--   untouched wires get, as far as possible, vectors of V that the QPU can
--   compute without a new import (other-QPU part covered by what it holds
--   and by the imports its touched rows need anyway). The rest of V is
--   filled from the old rows. Both orders (QPU1 first, QPU0 first) are
--   tried; the rewrite is used only when it needs fewer imports for the
--   untouched rows than the exact map.
relaxHook :: [ID] -> RelaxHook
relaxHook ids rv = case (rvSeg rv, rvBarrier rv, rvNext rv) of
  (seg@(PPSegment _ a _ _), BarrierSegment gates _, next@PPSegment{})
    | not (null uIdx) && bestCost < origCost ->
        Just (applyRelaxation nw seg next touched (zip u0 best0 ++ zip u1 best1))
    where
      nw      = length ids
      rows    = toList a
      zero    = bitVec nw (0 :: Int)
      mask0   = rvMask0 rv
      mask1   = rvMask1 rv
      touched = touchedWires ids gates
      tset    = Set.fromList touched
      on0 j   = mask0 @. j
      uIdx    = [ j | j <- [0 .. nw - 1], Set.notMember j tset ]
      u0      = filter on0 uIdx
      u1      = filter (not . on0) uIdx
      basisV  = [ rows !! j | j <- uIdx ]

      -- What a vector still needs on each QPU (zero = free there).
      q0 = quotientBy (rvHeld0 rv ++ [ r * mask1 | (j, r) <- zip [0 ..] rows, Set.member j tset, on0 j ])
      q1 = quotientBy (rvHeld1 rv ++ [ r * mask0 | (j, r) <- zip [0 ..] rows, Set.member j tset, not (on0 j) ])
      need0 v = q0 (v * mask1)
      need1 v = q1 (v * mask0)
      cost0 vs = spanRank (map need0 vs)
      cost1 vs = spanRank (map need1 vs)

      comb c = foldl' (+) zero [ b | (k, b) <- zip [0 :: Int ..] basisV, c @. k ]
      free0  = map comb (kernelCombos (map need0 basisV))
      free1  = map comb (kernelCombos (map need1 basisV))

      origCost = cost0 [ rows !! j | j <- u0 ] + cost1 [ rows !! j | j <- u1 ]

      n0 = length u0
      n1 = length u1
      -- QPU1 first, then QPU0, then fill from the old rows.
      (a1, a0) = let b1 = takeIndep n1 [] free1
                     b0 = takeIndep n0 b1 free0
                     f0 = b0 ++ takeIndep (n0 - length b0) (b1 ++ b0) basisV
                     f1 = b1 ++ takeIndep (n1 - length b1) (b1 ++ f0) basisV
                 in (f1, f0)
      -- QPU0 first.
      (c1, c0) = let b0 = takeIndep n0 [] free0
                     b1 = takeIndep n1 b0 free1
                     f1 = b1 ++ takeIndep (n1 - length b1) (b0 ++ b1) basisV
                     f0 = b0 ++ takeIndep (n0 - length b0) (b0 ++ f1) basisV
                 in (f1, f0)
      costA = cost0 a0 + cost1 a1
      costC = cost0 c0 + cost1 c1
      (bestCost, best0, best1)
        | costA <= costC = (costA, a0, a1)
        | otherwise      = (costC, c0, c1)
  _ -> Nothing

-- | Up to n vectors of 'cands', independent of each other and of 'base'
--   ('base' itself independent).
takeIndep :: Int -> [F2Vec] -> [F2Vec] -> [F2Vec]
takeIndep n base = go []
  where
    go acc [] = reverse acc
    go acc (v : vs)
      | length acc >= n = reverse acc
      | spanRank (v : base ++ acc) > length base + length acc = go (v : acc) vs
      | otherwise = go acc vs

-- | A basis of the combinations c with sum [ vs !! k | c @. k ] = 0.
kernelCombos :: [F2Vec] -> [F2Vec]
kernelCombos vs = go [] [] (zip vs [ bitI k i | i <- [0 .. k - 1] ])
  where
    k = length vs
    go _ ker [] = reverse ker
    go basis ker ((v, t) : rest) =
      let (v', t') = reduceTagged basis (v, t)
      in case lowestSetBit v' of
           Nothing -> go basis (t' : ker) rest
           Just p  -> go ((p, v', t') : [ if b @. p then (q, b + v', u + t') else (q, b, u)
                                        | (q, b, u) <- basis ]) ker rest

{-Synthesis-}

-- | Everything that does not depend on the split.
data HBPrepared = HBPrepared
  { hpIds        :: [ID]
  , hpSegs       :: [Segment]
  , hpVars       :: VarModel
  , hpTerms      :: Int   -- ^ nonzero phase terms over all blocks
  , hpLinearized :: Int   -- ^ Swap / CZ gates folded into blocks
  }

-- | Fold Swap / CZ into the blocks, cut the circuit and build the variables.
prepareHBoundary :: [ID] -> [Primitive] -> HBPrepared
prepareHBoundary ids circ =
  HBPrepared { hpIds = ids, hpSegs = segs, hpVars = vm
             , hpTerms = sum (map (length . vbTerms) (vmBlocks vm))
             , hpLinearized = nLin }
  where
    (circ', nLin) = linearizeCliffords circ
    segs          = segmentCircuit ids circ'
    vm            = variableModel ids segs

data HBResult = HBResult
  { hrGates      :: [Primitive]
  , hrEbits      :: Int
  , hrStats      :: PoolStats
  , hrChoice     :: String          -- ^ the placement that won
  , hrCandidates :: [(String, Int)] -- ^ every placement tried, with its ebits
  , hrPlan       :: Maybe GlobalPlan  -- ^ the plan of the winning run
  , hrRelaxed    :: Bool              -- ^ the winning run used Section 3.2
  , hrSchedule   :: Maybe Schedule    -- ^ Section 4 schedule of the winning run ('hrGates' and
                                      --   'hrEbits' are taken from it); Nothing for 'ScheduleOff'
  , hrPoolGates  :: [Primitive]       -- ^ the winning run before scheduling
  }

-- | Synthesis for the split with QPU0 wires 'ids0' (all other wires of
--   'hpIds' are on QPU1).
hBoundaryDetailed :: HBoundarySettings -> HBPrepared -> [ID] -> HBResult
hBoundaryDetailed cfg prep ids0 =
  HBResult { hrGates = maybe poolGates scGates sched
           , hrEbits = ebitsOf best, hrStats = stats
           , hrChoice = name
           , hrCandidates = [ (n, ebitsOf c) | c@(n, _, _, _, _) <- results ]
           , hrPlan = planW, hrRelaxed = relaxedW
           , hrSchedule = sched, hrPoolGates = poolGates }
  where
    ids  = hpIds prep
    mode = hbGlobalPlan cfg
    hook r = if r then Just (relaxHook ids) else Nothing
    run r pl = synthesizePooledSegsTraced (poolFor cfg) pl (hook r) ids (hpSegs prep) ids0

    -- Section 4: reorder a run. The schedule relies on the Section 3 rule at
    -- barriers, so the original evict rule keeps the pooled circuit.
    scheduled (_, _, _, trace)
      | hbClearLocal cfg = scheduleTrace (hbSchedule cfg) ids ids0 trace
      | otherwise        = Nothing
    ebitsOf (_, _, _, (_, e, _, _), s) = maybe e scEbits s
    peakOf  (_, _, _, _, s)            = maybe 0 scPeak s

    relaxes = case hbRelaxH cfg of
      RelaxOff  -> [False]
      RelaxOn   -> [True]
      RelaxBest -> [False, True]

    planFor r
      | mode == GlobalOff                 = Nothing
      | hpTerms prep > hbGlobalLimit cfg  = Nothing
      | otherwise                         = Just (globalSharePlan r ids (hpVars prep) ids0)
    planOff = planFor False
    planOn  = planFor True

    look gp k p = Map.lookup k (gpPlace gp) >>= Map.lookup p

    candidatesFor planM = case planM of
      Nothing -> [ ("per-chunk", LocalPlacement) ]
      Just gp -> case mode of
        GlobalTieBreak -> [ ("global tie-break", PreferPlacement (look gp)) ]
        GlobalForced   -> [ ("global forced",    ForcePlacement  (look gp)) ]
        _              -> [ ("global tie-break", PreferPlacement (look gp))
                          , ("global forced",    ForcePlacement  (look gp))
                          , ("per-chunk",        LocalPlacement) ]

    results = [ (n ++ (if r then " + Sec. 3.2" else ""), r, planM, res, scheduled res)
              | r <- relaxes
              , let planM = if r then planOn else planOff
              , (n, pl) <- candidatesFor planM
              , let res = run r pl ]
    -- Fewest ebits, then (Section 4) fewest ancillas. The first candidate
    -- wins ties (minimumBy keeps the first minimum), so the exact-map runs
    -- win over Section 3.2 runs with equal cost.
    best = minimumBy (comparing (\c -> (ebitsOf c, peakOf c))) results
    (name, relaxedW, planW, (poolGates, _, stats, _), sched) = best

synthesizeHBoundaryPrepared :: HBoundarySettings -> HBPrepared -> [ID] -> ([Primitive], Int)
synthesizeHBoundaryPrepared cfg prep ids0 =
  let r = hBoundaryDetailed cfg prep ids0 in (hrGates r, hrEbits r)

-- | Synthesis of a circuit; the wire order is ids0 ++ ids1.
synthesizeHBoundary :: HBoundarySettings -> [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
synthesizeHBoundary cfg circ ids0 ids1 =
  synthesizeHBoundaryPrepared cfg (prepareHBoundary (ids0 ++ ids1) circ) ids0

-- | Ebits only (no Gray synthesis runs).
hBoundaryCost :: HBoundarySettings -> HBPrepared -> [ID] -> Int
hBoundaryCost cfg prep ids0 = hrEbits (hBoundaryDetailed cfg prep ids0)

-- | Report lines for the split with QPU0 wires 'ids0'.
hBoundaryReport :: HBoundarySettings -> HBPrepared -> [ID] -> [String]
hBoundaryReport cfg prep ids0 =
  [ "H-boundary synthesis (generalized ranksynth, Sections 3, 3.1, 3.2 and 4):" ] ++
  [ "  Swap / CZ gates folded into CNOT-dihedral blocks: " ++ show (hpLinearized prep)
  | hpLinearized prep > 0 ] ++
  [ "  variables: " ++ show (length (hpIds prep)) ++ " inputs + "
      ++ show (vmFresh (hpVars prep)) ++ " fresh (outputs of H and other Z-changing gates)"
  , planLine
  , "  placements tried (ebits): "
      ++ intercalate ", " [ n ++ " = " ++ show e | (n, e) <- hrCandidates r ]
      ++ "; chosen: " ++ hrChoice r
  , "  barrier rule: " ++ (if hbClearLocal cfg
                             then "Section 3 (clear on the own QPU, drop <= 1 ancilla per changed wire on the other)"
                             else "evict (original pool rule)")
  , "  pooled run, at barriers: " ++ show (pstClears st) ++ " local clears (step 3), "
      ++ show (pstRotations st) ++ " ancilla rotations (step 4), "
      ++ show (pstDropped st) ++ " ancillas dropped (step 5)"
  , "  pooled run, ancillas dropped by the cap: " ++ show (pstCapped st)
      ++ ", closed at the end: " ++ show (pstAtEnd st)
  , "  Section 3.2 relaxed chunk targets: " ++ show (hbRelaxH cfg)
      ++ "; winning run " ++ (if hrRelaxed r then "uses it (" ++ show (pstRelaxed st) ++ " chunks relaxed)"
                                              else "uses exact chunk maps")
  , "  reference, original pool rule on the same blocks: " ++ show refEbits ++ " ebits"
  ] ++ scheduleLines
  where
    scheduleLines = case hrSchedule r of
      Nothing
        | hbSchedule cfg == ScheduleOff -> [ "  Section 4 ancilla schedule: off" ]
        | otherwise -> [ "  Section 4 ancilla schedule: skipped (needs the Section 3 barrier rule)" ]
      Just s  -> [ "  Section 4 ancilla schedule (" ++ show (hbSchedule cfg) ++ "): " ++ scLabel s
                 , "    ancillas at once: " ++ show (maxAncillasInUse (hrPoolGates r)) ++ " (pooled run) -> "
                     ++ show (scPeak s) ++ "; QPU 0 needs " ++ show (scPerQpu s `at` Q0)
                     ++ ", QPU 1 needs " ++ show (scPerQpu s `at` Q1) ]
    r  = hBoundaryDetailed cfg prep ids0
    st = hrStats r
    refEbits = snd (synthesizePooledSegs ((hbPool cfg) { psBarrier = EvictKilled })
                                         (hpIds prep) (hpSegs prep) ids0)
    planLine = case hrPlan r of
      Just gp ->
        let (l0, l1) = gpLinear gp
        in "  global share plan (one matroid problem over all blocks, Sec. 3.1): lower bound "
             ++ show (gpBound gp) ++ " ebits"
             ++ (if hrRelaxed r then " for relaxed chunk maps (Sec. 3.2)" else " for exact chunk maps")
             ++ " (rank R0 = " ++ show l0 ++ ", rank R1 = "
             ++ show l1 ++ ", extra for phases = " ++ show (gpBound gp - l0 - l1)
             ++ ", " ++ show (gpTerms gp) ++ " phase terms)"
      Nothing
        | hbGlobalPlan cfg == GlobalOff -> "  global share plan: off"
        | otherwise -> "  global share plan: skipped (" ++ show (hpTerms prep)
                         ++ " phase terms > limit " ++ show (hbGlobalLimit cfg) ++ ")"


{-State-vector check-} 
type Amp = Complex Double

-- Sparse state: basis index -> amplitude. Data wire j is bit j; every other
-- qubit gets the next free bit when it is first used.
data SimState = SimState { ssSlots :: Map ID Int, ssAmps :: Map Integer Amp }

angleToDouble :: Angle -> Double
angleToDouble (Discrete a)   = pi * fromRational (toRational a)
angleToDouble (Continuous a) = a

simGate :: SimState -> Primitive -> Either String SimState
simGate st g = case g of
  H q       -> one q hadamard
  X q       -> one q (\s -> Map.mapKeys (`complementBit` s))
  Y q       -> one q yGate
  Z q       -> one q (phase pi)
  S q       -> one q (phase (pi / 2))
  Sinv q    -> one q (phase (-pi / 2))
  T q       -> one q (phase (pi / 4))
  Tinv q    -> one q (phase (-pi / 4))
  Rz a q    -> one q (phase (angleToDouble a))
  CNOT c t  -> two c t $ \sc stt -> Map.mapKeys (\k -> if testBit k sc then complementBit k stt else k)
  CZ a b    -> two a b $ \sa sb -> Map.mapWithKey (\k v -> if testBit k sa && testBit k sb then negate v else v)
  Swap a b  -> two a b $ \sa sb -> Map.mapKeys (\k -> if testBit k sa /= testBit k sb
                                                       then complementBit (complementBit k sa) sb else k)
  Measure q -> Right (snd (slotOf st q))   -- deferred measurement: later classical controls act coherently
  Reset q   -> let (s, st') = slotOf st q in resetSlot q s st'
  _         -> Left ("simulator: unsupported gate " ++ show g)
  where
    onAmps s f = s { ssAmps = prune (f (ssAmps s)) }
    one q f    = let (s, st') = slotOf st q in Right (onAmps st' (f s))
    two a b f  = let (sa, st1) = slotOf st a
                     (sb, st2) = slotOf st1 b
                 in Right (onAmps st2 (f sa sb))
    phase th s = Map.mapWithKey (\k v -> if testBit k s then v * mkPolar 1 th else v)
    hadamard s amps = Map.fromListWith (+) $ concat
      [ [ (clearBit k s, v / sqrt 2)
        , (setBit k s, if testBit k s then negate v / sqrt 2 else v / sqrt 2) ]
      | (k, v) <- Map.toList amps ]
    yGate s amps = Map.fromList
      [ (complementBit k s, if testBit k s then v * (0 :+ (-1)) else v * (0 :+ 1))
      | (k, v) <- Map.toList amps ]

-- The bit of a qubit; a new qubit gets the next free bit.
slotOf :: SimState -> ID -> (Int, SimState)
slotOf st q = case Map.lookup q (ssSlots st) of
  Just s  -> (s, st)
  Nothing -> let s = Map.size (ssSlots st)
             in (s, st { ssSlots = Map.insert q s (ssSlots st) })

prune :: Map Integer Amp -> Map Integer Amp
prune = Map.filter (\v -> magnitude v > 1e-12)

-- Reset is only allowed on a qubit that is not entangled with the rest.
resetSlot :: ID -> Int -> SimState -> Either String SimState
resetSlot q s st
  | n1 < 1e-18 = Right st { ssAmps = zero }
  | n0 < 1e-18 = Right st { ssAmps = one }
  | resid < 1e-9 = Right st { ssAmps = Map.map (* (sqrt ((n0 + n1) / n0) :+ 0)) zero }
  | otherwise = Left ("simulator: Reset " ++ q ++ " on an entangled qubit")
  where
    (zero, oneRaw) = Map.partitionWithKey (\k _ -> not (testBit k s)) (ssAmps st)
    one   = Map.mapKeys (`clearBit` s) oneRaw
    n0    = norm2 zero
    n1    = norm2 one
    c     = inner zero one / (n0 :+ 0)
    resid = norm2 (Map.unionWith (+) one (Map.map (\v -> negate (v * c)) zero))

norm2 :: Map Integer Amp -> Double
norm2 = sum . map (\v -> magnitude v ^ (2 :: Int)) . Map.elems

inner :: Map Integer Amp -> Map Integer Amp -> Amp
inner a b = sum [ conjugate v * Map.findWithDefault 0 k b | (k, v) <- Map.toList a ]

-- | Run 'original' and 'distributed' on the same input state over the data
--   wires 'ids' (deferred measurement, every Reset must hit an unentangled
--   qubit). Right True: equal up to a global phase, and every non-data qubit
--   ends in |0>.
simulateEquivalent :: [ID] -> [Amp] -> [Primitive] -> [Primitive] -> Either String Bool
simulateEquivalent ids input original distributed = do
  let start = SimState (Map.fromList (zip ids [0 ..]))
                       (prune (Map.fromList (zip [0 ..] input)))
  ideal  <- foldM simGate start original
  actual <- foldM simGate start distributed
  let nw     = length ids
      clean  = all (\k -> shiftR k nw == 0) (Map.keys (ssAmps actual))
      fidel  = magnitude (inner (ssAmps ideal) (ssAmps actual))
  return (clean && abs (fidel - 1) < 1e-9)

{-Examples and tests-}

-- | The examples of Sections 3 and 3.1 and the Section 3 clear rule:
--   (name, ebits, distribution valid and equivalent to the input).
hBoundaryExamples :: [(String, Int, Bool)]
hBoundaryExamples =
  [ run "Sec. 3 motivating example, x | y (expect 1)" defaultHBoundarySettings motivating ["x"] ["y"]
  , run "Sec. 3.1 swap example, x | y (expect 2)" defaultHBoundarySettings swapEx ["x"] ["y"]
  , run "Sec. 3 clear rule example, a b c | y (expect 2)" defaultHBoundarySettings clearEx ["a", "b", "c"] ["y"]
  , run "  same, evict rule (expect 3)" evict clearEx ["a", "b", "c"] ["y"]
  , run "Sec. 3.2 example, x a | y (expect 1)" defaultHBoundarySettings relaxEx ["x", "a"] ["y"]
  , run "  same, exact chunk maps (expect 2)" exact relaxEx ["x", "a"] ["y"]
  ]
  where
    evict = defaultHBoundarySettings { hbClearLocal = False }
    exact = defaultHBoundarySettings { hbRelaxH = RelaxOff }
    run name cfg circ i0 i1 =
      let ids       = i0 ++ i1
          (out, e)  = synthesizeHBoundary cfg circ i0 i1
          parts     = Map.fromList ([ (q, 0) | q <- i0 ] ++ [ (q, 1) | q <- i1 ])
          dim       = 2 ^ length ids :: Int
          psi       = [ mkPolar (1 / sqrt (fromIntegral dim)) (0.7 * fromIntegral k + 0.3)
                      | k <- [0 .. dim - 1] ]
          same      = simulateEquivalent ids psi circ out == Right True
      in (name, e, verifyDist out parts && same)
    body       = [CNOT "x" "y", T "y", CNOT "x" "y"]
    motivating = body ++ [H "x"] ++ body
    swapEx     = body ++ [Swap "x" "y", H "x"] ++ body
    clearEx    = [ CNOT "b" "y", T "y", CNOT "b" "y"
                 , CNOT "c" "y", T "y", CNOT "c" "y"
                 , CNOT "a" "y"
                 , H "a"
                 , CNOT "b" "y", T "y", CNOT "b" "y" ]
    -- Chunk 1 ends with y = x + y on QPU1 (QPU1 must import x). Under
    -- Section 3.2 wire y may end with y instead (the span {x, x + y} of the
    -- untouched rows is kept), and the second CNOT x y absorbs the change.
    -- The gate CNOT x y cannot be moved past H a by reordering, because
    -- CNOT y a sits between them.
    relaxEx    = [ CNOT "x" "y", CNOT "y" "a", T "a", CNOT "y" "a"
                 , H "a"
                 , CNOT "x" "y" ]

-- | Section 4: (name, ebits, most ancillas at once, the schedule in words,
--   distribution valid and equivalent to the input). The sender half of a
--   Bell pair counts while it is alive, so k live shares give k or k + 1.
scheduleExamples :: [(String, Int, Int, String, Bool)]
scheduleExamples =
  [ run "Sec. 4 example, x1 x2 x3 | y1 y2 y3 y4 (expect 3 ebits, 3 at once, 2 of them shares)"
        ScheduleSplit example ["x1", "x2", "x3"] ["y1", "y2", "y3", "y4"]
  , run "  same, schedule off (expect 3 ebits, 4 at once, 3 of them shares)"
        ScheduleOff example ["x1", "x2", "x3"] ["y1", "y2", "y3", "y4"]
  , run "linear map only, a b | c d (expect 4 ebits, 3 at once)"
        ScheduleSplit linear ["a", "b"] ["c", "d"]
  , run "  same, linear shares pinned (expect 4 ebits, 5 at once)"
        SchedulePinned linear ["a", "b"] ["c", "d"]
  ]
  where
    run name mode circ i0 i1 =
      let ids   = i0 ++ i1
          r     = hBoundaryDetailed defaultHBoundarySettings { hbSchedule = mode }
                                    (prepareHBoundary ids circ) i0
          out   = hrGates r
          parts = Map.fromList ([ (q, 0) | q <- i0 ] ++ [ (q, 1) | q <- i1 ])
          dim   = 2 ^ length ids :: Int
          psi   = [ mkPolar (1 / sqrt (fromIntegral dim)) (0.7 * fromIntegral k + 0.3)
                  | k <- [0 .. dim - 1] ]
      in ( name, hrEbits r, maxAncillasInUse out
         , maybe "" (showSchedule ids . scActions) (hrSchedule r)
         , verifyDist out parts && simulateEquivalent ids psi circ out == Right True )
    parity cs t = [ CNOT c t | c <- cs ] ++ [T t] ++ [ CNOT c t | c <- cs ]
    example = parity ["x1"] "y1" ++ parity ["x1", "x2"] "y2"
              ++ parity ["x2", "x3"] "y3" ++ parity ["x3"] "y4"
    linear  = [CNOT "a" "c", CNOT "b" "d", CNOT "c" "a", CNOT "d" "b"]

testWires :: [ID]
testWires = ["a", "b", "c", "d"]

arbitraryCircuit :: Gen [Primitive]
arbitraryCircuit = do
  k <- choose (0, 24)
  replicateM k gate
  where
    gate = do
      c <- choose (0 :: Int, 10)
      q <- elements testWires
      r <- elements (filter (/= q) testWires)
      return $ case c of
        0 -> H q
        1 -> H q
        2 -> T q
        3 -> Tinv q
        4 -> S q
        5 -> X q
        6 -> Swap q r
        7 -> CZ q r
        _ -> CNOT q r

arbitrarySettings :: Gen HBoundarySettings
arbitrarySettings = do
  clear <- elements [True, False]
  mode  <- elements [minBound .. maxBound]
  cap   <- elements [Nothing, Just 0, Just 1, Just 2]
  look  <- elements [0, 4]
  tie   <- elements [True, False]
  relax <- elements [minBound .. maxBound]
  sched <- elements [minBound .. maxBound]
  return defaultHBoundarySettings
    { hbClearLocal = clear, hbGlobalPlan = mode, hbRelaxH = relax, hbSchedule = sched
    , hbPool = (hbPool defaultHBoundarySettings) { psMaxHeld = cap, psLookahead = look, psTieBreak = tie } }

arbitraryState :: Int -> Gen [Amp]
arbitraryState nw = do
  let dim = 2 ^ nw :: Int
  rs <- vectorOf dim (choose (0.1, 1.0))
  ts <- vectorOf dim (choose (0, 2 * pi))
  let raw  = zipWith mkPolar rs ts
      norm = sqrt (sum (map (\v -> magnitude v ^ (2 :: Int)) raw))
  return (map (/ (norm :+ 0)) raw)

-- The distributed circuit is legal, equal to the input up to a global
-- phase, uses exactly the reported number of Bell pairs, and never beats
-- the Section 3.1 lower bound.
prop_HBoundaryCorrect :: Property
prop_HBoundaryCorrect =
  forAll arbitraryCircuit $ \circ ->
  forAll (choose (1, length testWires - 1)) $ \n0 ->
  forAll arbitrarySettings $ \cfg ->
  forAll (arbitraryState (length testWires)) $ \psi ->
    let ids0     = take n0 testWires
        ids1     = drop n0 testWires
        prep     = prepareHBoundary testWires circ
        r        = hBoundaryDetailed cfg prep ids0
        out      = hrGates r
        parts    = Map.fromList ([ (q, 0) | q <- ids0 ] ++ [ (q, 1) | q <- ids1 ])
        bells    = length [ () | Reset q <- out, take 4 q == "bell" ] `div` 2
        sim      = simulateEquivalent testWires psi circ out
        boundOk  = maybe True (\gp -> gpBound gp <= hrEbits r) (hrPlan r)
    in counterexample (unlines [ "circuit: " ++ show circ, "QPU0: " ++ show ids0
                               , "out: " ++ show out, "sim: " ++ show sim
                               , "ebits: " ++ show (hrEbits r) ++ ", bells: " ++ show bells ]) $
         verifyDist out parts && sim == Right True && bells == hrEbits r && boundOk

-- Section 3.2 with a RANDOM choice of G at every chunk: the circuit must
-- stay legal and equivalent. This checks 'applyRelaxation' on its own,
-- independent of how 'relaxHook' chooses G.
prop_RandomRelaxCorrect :: Property
prop_RandomRelaxCorrect =
  forAll arbitraryCircuit $ \circ ->
  forAll (choose (1, length testWires - 1)) $ \n0 ->
  forAll (vectorOf 16 (vectorOf (length testWires) (elements [False, True]))) $ \coeffs ->
  forAll (arbitraryState (length testWires)) $ \psi ->
    let ids0  = take n0 testWires
        ids1  = drop n0 testWires
        nw    = length testWires
        prep  = prepareHBoundary testWires circ
        hook rv = case (rvSeg rv, rvBarrier rv, rvNext rv) of
          (seg@(PPSegment _ a _ _), BarrierSegment gates _, next@PPSegment{}) ->
            let touched = touchedWires testWires gates
                uIdx    = [ j | j <- [0 .. nw - 1], j `notElem` touched ]
                basisV  = [ toList a !! j | j <- uIdx ]
                zero    = bitVec nw (0 :: Int)
                mix c   = foldl' (+) zero [ b | (b, True) <- zip basisV c ]
                newV    = takeIndep (length uIdx) [] (map mix coeffs ++ basisV)
            in if null uIdx then Nothing
               else Just (applyRelaxation nw seg next touched (zip uIdx newV))
          _ -> Nothing
        cfg   = (hbPool defaultHBoundarySettings) { psBarrier = ClearLocal }
        (out, e, _) = synthesizePooledSegsFull cfg LocalPlacement (Just hook) testWires (hpSegs prep) ids0
        parts = Map.fromList ([ (q, 0) | q <- ids0 ] ++ [ (q, 1) | q <- ids1 ])
        bells = length [ () | Reset q <- out, take 4 q == "bell" ] `div` 2
        sim   = simulateEquivalent testWires psi circ out
    in counterexample (unlines [ "circuit: " ++ show circ, "QPU0: " ++ show ids0
                               , "out: " ++ show out, "sim: " ++ show sim ]) $
         verifyDist out parts && sim == Right True && bells == e

-- 'GlobalBest' is never worse than the per-chunk pool with the same rule.
prop_BestNoWorse :: Property
prop_BestNoWorse =
  forAll arbitraryCircuit $ \circ ->
  forAll (choose (1, length testWires - 1)) $ \n0 ->
    let prep  = prepareHBoundary testWires circ
        ids0  = take n0 testWires
        best  = hBoundaryCost defaultHBoundarySettings prep ids0
        local = hBoundaryCost defaultHBoundarySettings { hbGlobalPlan = GlobalOff, hbRelaxH = RelaxOff } prep ids0
    in best <= local

-- Section 4: scheduling never adds ebits or ancillas to the pooled run, and
-- the predicted peak is the peak of the circuit.
prop_ScheduleNoWorse :: Property
prop_ScheduleNoWorse =
  forAll arbitraryCircuit $ \circ ->
  forAll (choose (1, length testWires - 1)) $ \n0 ->
  forAll (elements [SchedulePinned, ScheduleSplit]) $ \mode ->
    let cfg  = defaultHBoundarySettings { hbGlobalPlan = GlobalOff, hbRelaxH = RelaxOff, hbSchedule = mode }
        prep = prepareHBoundary testWires circ
        ids0 = take n0 testWires
        off  = hBoundaryDetailed cfg { hbSchedule = ScheduleOff } prep ids0
        r    = hBoundaryDetailed cfg prep ids0
        peak = maxAncillasInUse (hrGates r)
    in hrEbits r <= hrEbits off && peak <= maxAncillasInUse (hrGates off)
         && fmap scPeak (hrSchedule r) == Just peak

hBoundaryTests :: IO ()
hBoundaryTests = do
  quickCheck prop_HBoundaryCorrect
  quickCheck prop_RandomRelaxCorrect
  quickCheck prop_BestNoWorse
  quickCheck prop_ScheduleNoWorse
  mapM_ (\(name, e, ok) -> putStrLn (name ++ ": " ++ show e ++ " ebits, "
                                     ++ (if ok then "valid + equivalent" else "FAILED")))
        hBoundaryExamples
  mapM_ (\(name, e, peak, text, ok) -> do
           putStrLn (name ++ ": " ++ show e ++ " ebits, " ++ show peak ++ " at once, "
                     ++ (if ok then "valid + equivalent" else "FAILED"))
           if null text then return () else putStrLn ("    " ++ text))
        scheduleExamples