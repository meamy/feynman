module Feynman.Synthesis.Ranksynth.DistributedSynthesis where
import Feynman.Core (Primitive(..), ID, Block, Vertex(..), PartitionData,
                     isZBasisPhaseGate, getArgs,
                     catEntangler, catDisentangler,
                     catEntanglerMulti, catDisentanglerMulti)
import Feynman.Algebra.Linear
import Feynman.Algebra.Matroid (matroidIntersection)
import Feynman.Synthesis.Reversible (Phase, LinearTrans, linearSynth)
import qualified Feynman.Synthesis.Reversible.Gray as Gray
import Feynman.Optimization.TPar (AnalysisState(..), applyGate)

import Data.List (foldl', groupBy, partition, nub)
import Data.Bits (popCount)
import Data.Maybe (fromMaybe)

import Data.Map (Map)
import qualified Data.Map as Map

import qualified Data.Set as Set

import Control.Monad (foldM)
import Control.Monad.State.Strict (runState)


-- | Gates absorbed into a phase-polynomial chunk. X is affine (it only flips
-- the constant bit TPar already tracks), so CNOT + X + Z-phases form one
-- affine phase polynomial. Every chunking site must use this one definition.
isPP :: Primitive -> Bool
isPP (CNOT _ _) = True
isPP (X _)      = True
isPP g          = isZBasisPhaseGate g

verifyDist :: [Primitive] -> PartitionData -> Bool
verifyDist circuit initialPartitions = go circuit initialPartitions Set.empty
  where
    go :: [Primitive] -> Map ID Int -> Set.Set ID -> Bool
    go [] _ _ = True

    -- Bell pair creation: H b1; CNOT b1 b2 on two fresh Bell qubits.
    -- This is the one quantum gate allowed between the QPUs (it costs the ebit).
    go (H a : CNOT a' b : gs) env measured
      | a == a', isBell a, isBell b, unplaced env a, unplaced env b = go gs env measured

    go (gate:gs) env measured =
      case gate of
        Measure q -> go gs env (Set.insert q measured)

        -- Only Bell IDs are freed; a data wire keeps its QPU after a reset.
        Reset q
          | isBell q  -> go gs (Map.delete q env) (Set.delete q measured)
          | otherwise -> go gs env (Set.delete q measured)

        -- Classically controlled gates: the control was measured, so only a
        -- classical bit crosses (cat fix-up CNOT, disentangler CZ corrections).
        CNOT c _ | Set.member c measured -> go gs env measured
        CZ a b   | Set.member a measured || Set.member b measured -> go gs env measured

        -- Every other gate on 2+ qubits (CNOT, CZ, Swap, Ctrl, Uninterp, ...)
        -- must have all its qubits on one QPU.
        _ -> case getArgs gate of
               qs@(_:_:_) -> case placeAll qs env of
                               Just env' -> go gs env' measured
                               Nothing   -> False   -- real cross-partition violation
               _          -> go gs env measured     -- single-qubit gate

    isBell :: ID -> Bool
    isBell q = take 4 q == "bell"

    unplaced :: Map ID Int -> ID -> Bool
    unplaced env q = Map.notMember q env

    -- All qubits of one gate must be on one QPU; unplaced (Bell) qubits join it.
    placeAll :: [ID] -> Map ID Int -> Maybe (Map ID Int)
    placeAll qs env =
      case nub [ p | q <- qs, Just p <- [Map.lookup q env] ] of
        []  -> Just env                                   -- only unplaced Bell qubits
        [p] -> Just (foldr (\q -> Map.insert q p) env qs)
        _   -> Nothing

{-----------------------------------
 Legacy pipeline (block-ULDU linear part + separate phase imports).
 -----------------------------------}

synthSplitRank :: [ID] -> F2Mat -> Int -> Bool -> [Primitive]
synthSplitRank ids b n down
  | m b == 0 || Feynman.Algebra.Linear.n b == 0 = []   -- empty biadjacency: nothing to do
  | otherwise = concatMap synthTerm (zip (toList (transpose c)) (toList f))
  where
    (c, f) = rankFactorization b
    numRowsB = m b   -- number of rows of B = size of first group involved
    numColsB = Feynman.Algebra.Linear.n b  -- number of cols of B = size of second group

    synthTerm (u, v) =
      let ii = lsb1 u
          jj = lsb1 v
          -- u has width numRowsB, index into ids directly (these are group-0 local indices)
          fanU = [ if down then CNOT (ids !! k)       (ids !! ii)
                           else CNOT (ids !! ii)      (ids !! k)
                 | k <- [0 .. numRowsB - 1], u @. k, k /= ii ]
          -- v has width numColsB, offset by n into ids
          fanV = [ if down then CNOT (ids !! (jj+n))  (ids !! (k+n))
                           else CNOT (ids !! (k+n))   (ids !! (jj+n))
                 | k <- [0 .. numColsB - 1], v @. k, k /= jj ]
          prep  = fanU ++ fanV
          cross = if down then CNOT (ids !! ii)       (ids !! (jj+n))
                          else CNOT (ids !! (jj+n))   (ids !! ii)
      in  prep ++ [cross] ++ reverse prep

synthDistributedLinear :: [ID] -> F2Mat -> Int -> [Primitive]
synthDistributedLinear ids a n =
  let sz        = m a
      (u, l, d, u2) = blockUlduFact a n
      -- Biadjacency blocks:
      uBlock    = subMat u  (0, n)  (n, sz)
      lBlock    = subMat l  (n, sz) (0, n)
      d0        = subMat d  (0, n)  (0, n)
      d1        = subMat d  (n, sz) (n, sz)
      u2Block   = subMat u2 (0, n)  (n, sz)

      -- Local synthesis via existing linearSynth
      ids0      = take n ids
      ids1      = drop n ids
      toTrans xs = Map.fromList $ zip xs (toList . identity . length $ xs)
      synthLocal blk localIds =
        let target = Map.fromList $ zip localIds (toList blk)
        in  linearSynth (toTrans localIds) target

      -- Gate groups in order:
      gatesU    = synthSplitRank ids uBlock  n False
      gatesL    = synthSplitRank ids (transpose lBlock) n True
      gatesD0   = synthLocal d0 ids0
      gatesD1   = synthLocal d1 ids1
      gatesU2   = synthSplitRank ids u2Block n False

  in  gatesU2 ++ gatesD0 ++ gatesD1 ++ gatesL ++ gatesU

buildPartitionMasks :: [ID] -> Map ID Int -> Map Vertex Block -> (F2Vec, F2Vec)
buildPartitionMasks qubits qIndexMap partMap =
  let getPart q = case Map.lookup q qIndexMap of
                    Just wIdx -> Map.findWithDefault 0 (Wire wIdx) partMap
                    Nothing   -> 0

      isQPU0 = reverse [ getPart q == 0 | q <- qubits ]
      isQPU1 = reverse [ getPart q == 1 | q <- qubits ]

  in (fromBits isQPU0, fromBits isQPU1)

synthPhases :: [ID] -> Int -> [Phase] -> Map F2Vec Int -> Map ID Int 
            -> Map Vertex Block -> ([Primitive], [ID])
synthPhases ids numQpu0 phases parityToPart qIndexMap partMap =
  let
      n = length ids
      (mask0, mask1) = buildPartitionMasks ids qIndexMap partMap
      parities = map fst phases

      -- Safely partition parities using the translated KaHyPar assignment
      s0_parities = [ p | p <- parities, Map.findWithDefault 0 p parityToPart == 0 ]
      s1_parities = [ p | p <- parities, Map.findWithDefault 0 p parityToPart == 1 ]

      (rewrittenS0, basisF0) = rewriteParities s0_parities mask0 mask1
      fRows0    = toList basisF0
      numBells0 = length fRows0

      bellIds0  = ["bellA" ++ show (i * 2) | i <- [0 .. numBells0 - 1]]
      -- Track all generated Bell pair IDs for QPU 0
      allBells0 = ["bellA" ++ show j | j <- [0 .. (numBells0 * 2) - 1]]

      -- 1. Cat-Entanglers (Computed on QPU 1, sent to QPU 0)
      entanglers0 = concat $ do
            (i, row) <- zip [0..] fRows0
            let activeSrcs = [ ids !! j | j <- [0 .. length ids - 1], row @. j ]
                bell1 = "bellA" ++ show (i * 2)
                bell2 = "bellA" ++ show (i * 2 + 1)
            return $ catEntanglerMulti activeSrcs bell1 bell2

      -- 2. Setup Gray Synthesis for QPU 0
      localIds0 = take numQpu0 ids ++ bellIds0
      n0 = length localIds0
      initialState0 = Map.fromList $ zip localIds0 [bitI n0 i | i <- [0 .. n0 - 1]]

      phasesForGray0 = do
            (s0_orig, (localP, basisP)) <- zip s0_parities rewrittenS0
            let localBits = [ localP @. j | j <- [0 .. numQpu0 - 1] ]
                basisBits = [ basisP @. j | j <- [0 .. numBells0 - 1] ]
                -- FIX: Reverse bits before passing to fromBits so LSB maps correctly
                targetVec = fromBits (reverse (localBits ++ basisBits))
                angle = case lookup s0_orig phases of
                          Just ang -> ang
                          Nothing  -> error "Phase lost mapping S0"
            return (targetVec, angle)

      -- 3. Execute Gray Synthesis (input state == output state to force uncomputation)
      (grayGates0, _) = Gray.cnotMinGrayPointed initialState0 initialState0 phasesForGray0 []

      -- 4. Cat-Disentanglers
      disentanglers0 = concat $ do
            (i, row) <- zip [0..] fRows0
            let activeSrcs = [ ids !! j | j <- [0 .. length ids - 1], row @. j ]
                bell1 = "bellA" ++ show (i * 2)
            return $ catDisentanglerMulti activeSrcs bell1

      (rewrittenS1, basisF1) = rewriteParities s1_parities mask1 mask0
      fRows1    = toList basisF1
      numBells1 = length fRows1

      bellIds1  = ["bellB" ++ show (i * 2) | i <- [0 .. numBells1 - 1]]
      -- Track all generated Bell pair IDs for QPU 1
      allBells1 = ["bellB" ++ show j | j <- [0 .. (numBells1 * 2) - 1]]

      -- 1. Cat-Entanglers (Computed on QPU 0, sent to QPU 1)
      entanglers1 = concat $ do
            (i, row) <- zip [0..] fRows1
            let activeSrcs = [ ids !! j | j <- [0 .. length ids - 1], row @. j ]
                bell1 = "bellB" ++ show (i * 2)
                bell2 = "bellB" ++ show (i * 2 + 1)
            return $ catEntanglerMulti activeSrcs bell1 bell2

      -- 2. Setup Gray Synthesis for QPU 1
      localIds1 = drop numQpu0 ids ++ bellIds1
      n1 = length localIds1
      initialState1 = Map.fromList $ zip localIds1 [bitI n1 i | i <- [0 .. n1 - 1]]

      phasesForGray1 = do
            (s1_orig, (localP, basisP)) <- zip s1_parities rewrittenS1
            let localBits = [ localP @. j | j <- [numQpu0 .. length ids - 1] ]
                basisBits = [ basisP @. j | j <- [0 .. numBells1 - 1] ]
                -- FIX: Reverse bits before passing to fromBits so LSB maps correctly
                targetVec = fromBits (reverse (localBits ++ basisBits))
                angle = case lookup s1_orig phases of
                          Just ang -> ang
                          Nothing  -> error "Phase lost mapping S1"
            return (targetVec, angle)

      -- 3. Execute Gray Synthesis
      (grayGates1, _) = Gray.cnotMinGrayPointed initialState1 initialState1 phasesForGray1 []

      -- 4. Cat-Disentanglers
      disentanglers1 = concat $ do
            (i, row) <- zip [0..] fRows1
            let activeSrcs = [ ids !! j | j <- [0 .. length ids - 1], row @. j ]
                bell1 = "bellB" ++ show (i * 2)
            return $ catDisentanglerMulti activeSrcs bell1
  in
      -- trace debugMsg
      ( entanglers0 ++ grayGates0 ++ disentanglers0 ++
        entanglers1 ++ grayGates1 ++ disentanglers1
      , allBells0 ++ allBells1
      )

-- | Intercepts cross-partition CNOTs and routes them using Bell pair teleportation
routeLinearGates :: [Primitive] -> Int -> Map ID Int -> ([Primitive], [ID])
routeLinearGates circ startBell env = go circ startBell []
  where
    go [] _ accBells = ([], accBells)
    go (CNOT c t : gs) bellCount accBells =
      let pC = Map.findWithDefault 0 c env
          pT = Map.findWithDefault 0 t env
      in if pC /= pT
         then
           -- Route using 1 Bell pair proxy
           let b1 = "bellL" ++ show (bellCount * 2)
               b2 = "bellL" ++ show (bellCount * 2 + 1)
               proxyGates = catEntangler c b1 b2 ++ [CNOT b1 t] ++ catDisentangler c b1
               (rest, bells) = go gs (bellCount + 1) (b1 : b2 : accBells)
           in (proxyGates ++ rest, bells)
         else
           let (rest, bells) = go gs bellCount accBells
           in (CNOT c t : rest, bells)
    go (g:gs) bellCount accBells =
      let (rest, bells) = go gs bellCount accBells
      in (g : rest, bells)

distSynth :: [ID] -> F2Mat -> Int -> [Phase] -> Map F2Vec Int 
          -> Map ID Int -> Map Vertex Block -> ([Primitive], Int)
distSynth ids finalMat numQPUs phases parityToPart qIndexMap partMap =
  let
    (phaseGates, phaseBells) = synthPhases ids numQPUs phases parityToPart qIndexMap partMap
    rawLinearGates = synthDistributedLinear ids finalMat numQPUs

    -- Map native qubit IDs to their assigned partition
    env = Map.fromList [ (q, Map.findWithDefault 0 (Wire wIdx) partMap) | (q, wIdx) <- Map.toList qIndexMap ]

    -- Ensure fresh Bell IDs by offsetting with the ones used in synthPhases
    startBellIdx = length phaseBells `div` 2
    (routedLinearGates, linearBells) = routeLinearGates rawLinearGates startBellIdx env

    resetGates  = [Reset bell | bell <- phaseBells ++ linearBells]

    -- Every ebit requires two proxy qubits, so we divide the total generated Bell IDs by 2
    chunkEbits = (length phaseBells + length linearBells) `div` 2
  in
    (phaseGates ++ routedLinearGates ++ resetGates, chunkEbits)

-- | Returns (phase terms, linear part A, affine bits b) such that the chunk maps
-- |x> to w^f(x) |A x + b>, up to the global phase held in (phase finalSt).
extractPhasesAndMatrix :: [ID] -> [Primitive] -> F2Mat -> ([Phase], F2Mat, [Bool])
extractPhasesAndMatrix ids circ inMat =
  let
      n = length ids

      -- 1. Initialize the state using the threaded matrix
      initVals = Map.fromList [ (v, (row inMat i, False)) | (v, i) <- zip ids [0..] ]
      initState = SOP {
          dim   = n,
          ivals = initVals,
          qvals = initVals,
          terms = Map.empty,
          phase = 0
      }

      -- 2. Run the circuit through TPar's analysis engine
      (_, finalSt) = runState (foldM applyGate [] circ) initState

      -- 3. Extract the Phases
      phases = Map.toList (terms finalSt)

      -- 4. Extract the Final Matrix B
      finalVecs = [ fst (qvals finalSt Map.! v) | v <- ids ]
      finalMat  = fromList finalVecs

      -- 5. Affine bits: True means an X must be applied after the linear part
      finalAff  = [ snd (qvals finalSt Map.! v) | v <- ids ]

  in (phases, finalMat, finalAff)

{- Helpers for usage of matroid intersection-}
matroidPhaseSplit :: F2Vec -> F2Vec -> [F2Vec] -> ([F2Vec], [F2Vec], Int)
matroidPhaseSplit mask0 mask1 parities = (s0, s1, Set.size common)
  where
    -- Work over indices so that parities with equal projections stay
    -- distinct elements of the ground set (they are parallel, not equal).
    byIdx  = Map.fromList (zip [0 :: Int ..] parities)
    ground = Map.keysSet byIdx

    proj mask i = (byIdx Map.! i) * mask

    indepBy mask s
      | Set.null s = True
      | otherwise  = let vs = map (proj mask) (Set.toList s)
                     in rank (fromList vs) == length vs

    -- M1 = QPU-1 projections (what QPU 0 must import),
    -- M2 = QPU-0 projections (what QPU 1 must import).
    (common, reachable, _) = matroidIntersection ground (indepBy mask1) (indepBy mask0)

    side i
      | wt (proj mask1 i) == 0   = 0 :: Int
      | wt (proj mask0 i) == 0   = 1
      | Set.member i reachable   = 1
      | otherwise                = 0

    s0 = [ byIdx Map.! i | i <- Set.toList ground, side i == 0 ]
    s1 = [ byIdx Map.! i | i <- Set.toList ground, side i == 1 ]

synthDistributedMatroid :: [ID] -> Int -> LinearTrans -> [Phase] -> ([Primitive], Int)
synthDistributedMatroid ids numQpu0 outB phases =
  let n     = length ids
      mask0 = fromBits (reverse [ i <  numQpu0 | i <- [0 .. n - 1] ])
      mask1 = fromBits (reverse [ i >= numQpu0 | i <- [0 .. n - 1] ])

      (s0, s1, _)  = matroidPhaseSplit mask0 mask1 (map fst phases)
      parityToPart = Map.fromList ([ (p, 0) | p <- s0 ] ++ [ (p, 1) | p <- s1 ])

      finalMat = fromList [ outB Map.! q | q <- ids ]

      -- The (ids, numQpu0) split in the Map form distSynth expects.
      localQIdx = Map.fromList (zip ids [1 ..])
      localPart = Map.fromList [ (Wire i, if i <= numQpu0 then 0 else 1) | i <- [1 .. n] ]
  in distSynth ids finalMat numQpu0 phases parityToPart localQIdx localPart


-- | One QPU's half of a chunk.
data LocalSide = LocalSide
  { lsWires   :: [ID]        -- ^ data wires on this QPU (local coords 0..)
  , lsGlobal  :: [Int]       -- ^ global index of each data wire
  , lsOther   :: F2Vec       -- ^ mask of the OTHER QPU's wires
  , lsImports :: [F2Vec]     -- ^ received basis (global coords, on the other QPU)
  , lsBells   :: [(ID, ID)]  -- ^ per import: (receiver here, sender on the other QPU)
  }


-- | The algebra of one side, without gates: how chunk-input parities are
--   written in the local register (data wires ++ receiving ancillas), the
--   target rows of the data wires, and the final rows of the ancillas after
--   completing to an invertible map.
data LocalPlan = LocalPlan
  { lpEncode  :: F2Vec -> F2Vec   -- ^ chunk-input parity -> local coords
  , lpDecode  :: F2Vec -> F2Vec   -- ^ local coords -> chunk-input parity
  , lpTarget  :: [F2Vec]          -- ^ final rows of the data wires (local coords)
  , lpAncRows :: [F2Vec]          -- ^ final rows of the ancillas (local coords)
  }


localPlan :: Int -> [Int] -> F2Vec -> [F2Vec] -> [F2Vec] -> LocalPlan
localPlan n global other imports rows =
  LocalPlan { lpEncode = encode, lpDecode = decode
            , lpTarget = targetRows, lpAncRows = ancRows }
  where
    nl = length global
    k  = length imports
    w  = nl + k

    coords   = spanCoordinates imports
    encode v =
      let c = fromMaybe (error "localPlan: parity not covered by the imported basis")
                        (coords (v * other))
      in fromBits (reverse ([ v @. g | g <- global ] ++ [ c @. m | m <- [0 .. k - 1] ]))

    decode r = foldl' (+) (bitVec n 0) $
                 [ bitI n g | (j, g) <- zip [0 ..] global, r @. (j :: Int) ] ++
                 [ v | (m, v) <- zip [0 ..] imports, r @. (nl + m) ]

    targetRows = map encode rows
    extras     = completeToInvertible w targetRows

    -- Ancilla m keeps e_{nl+m} (its received value) whenever the completion
    -- allows it; the remaining completion vectors fill the other ancillas.
    unitIndex e = fromMaybe (error "localPlan: zero completion vector") (lowestSetBit e)
    own      = Map.fromList [ (unitIndex e - nl, e) | e <- extras, unitIndex e >= nl ]
    rest     = [ e | e <- extras, unitIndex e < nl ]
    free     = [ m | m <- [0 .. k - 1], Map.notMember m own ]
    assigned = Map.union own (Map.fromList (zip free rest))
    ancRows  = [ assigned Map.! m | m <- [0 .. k - 1] ]

-- | Local synthesis of one side: its phases and its part of the linear map.
synthLocalSide :: LocalSide -> LocalPlan -> [Phase] -> [Primitive]
synthLocalSide side lp phases
  | w == 0    = []
  | otherwise = fst (Gray.cnotMinGrayPointed input output phasesL [])
  where
    localIds = lsWires side ++ map fst (lsBells side)
    w        = length localIds
    input    = Map.fromList (zip localIds [ bitI w i | i <- [0 .. w - 1] ])
    output   = Map.fromList (zip localIds (lpTarget lp ++ lpAncRows lp))
    -- The zero parity is a global phase.
    phasesL  = [ (lpEncode lp p, ang) | (p, ang) <- phases, popCount p /= 0 ]

-- | The two local plans of a chunk (QPU0-first coordinates).
generalizedLocalPlans :: Int -> F2Mat -> GeneralizedSplit -> (LocalPlan, LocalPlan)
generalizedLocalPlans numQpu0 a plan =
  ( localPlan n [0 .. numQpu0 - 1] mask1 (gsImport0 plan) rows0
  , localPlan n [numQpu0 .. n - 1] mask0 (gsImport1 plan) rows1 )
  where
    n              = m a
    (mask0, mask1) = qpuMasks n numQpu0
    (rows0, rows1) = splitAt numQpu0 (toList a)

-- | Z-correction wires (as a vector over the data wires) of every receiving
--   ancilla when it is disentangled at the end of the chunk:
--   ([bellA ancillas on QPU0], [bellB ancillas on QPU1]), in import order.
--   The ancilla holds a parity p of the chunk input, and the data wires hold
--   A z, so the correction is p A^(-1).
generalizedCorrections :: Int -> F2Mat -> GeneralizedSplit -> ([F2Vec], [F2Vec])
generalizedCorrections numQpu0 a plan = (map correction anc0, map correction anc1)
  where
    (lp0, lp1) = generalizedLocalPlans numQpu0 a plan
    anc0       = map (lpDecode lp0) (lpAncRows lp0)
    anc1       = map (lpDecode lp1) (lpAncRows lp1)
    solveOut   = spanCoordinates (toList a)
    correction p = fromMaybe (error "generalizedCorrections: parity outside the output space (A singular?)")
                             (solveOut p)

synthGeneralizedRank :: [ID] -> Int -> F2Mat -> [Phase] -> ([Primitive], [ID], Int)
synthGeneralizedRank ids numQpu0 a phases = (circ, bellIds, gsCost plan)
  where
    n              = length ids
    (mask0, mask1) = qpuMasks n numQpu0
    (rows0, rows1) = splitAt numQpu0 (toList a)
    plan           = generalizedRankSplit mask0 mask1 rows0 rows1 (map fst phases)
    (tagged0, tagged1) = partition snd (zip phases (gsOnQpu0 plan))
    (ph0, ph1)     = (map fst tagged0, map fst tagged1)

    mkBells pre imps = [ (pre ++ show (2 * i), pre ++ show (2 * i + 1))
                       | i <- [0 .. length imps - 1] ]
    side0 = LocalSide { lsWires = take numQpu0 ids, lsGlobal = [0 .. numQpu0 - 1]
                      , lsOther = mask1, lsImports = gsImport0 plan
                      , lsBells = mkBells "bellA" (gsImport0 plan) }
    side1 = LocalSide { lsWires = drop numQpu0 ids, lsGlobal = [numQpu0 .. n - 1]
                      , lsOther = mask0, lsImports = gsImport1 plan
                      , lsBells = mkBells "bellB" (gsImport1 plan) }

    support v = [ ids !! j | j <- [0 .. n - 1], v @. j ]

    -- 1. Share the bases (sources are untouched data wires of the other QPU)
    entangle side = concat [ catEntanglerMulti (support v) recv send
                           | (v, (recv, send)) <- zip (lsImports side) (lsBells side) ]

    -- 2. One local synthesis per QPU
    (lp0, lp1) = generalizedLocalPlans numQpu0 a plan
    local0     = synthLocalSide side0 lp0 ph0
    local1     = synthLocalSide side1 lp1 ph1

    -- 3. Disentangle: Z-correct on the data wires whose parity equals the ancilla
    (corr0, corr1) = generalizedCorrections numQpu0 a plan
    disentangle side corrs = concat [ catDisentanglerMulti (support wv) recv
                                    | (wv, (recv, _)) <- zip corrs (lsBells side) ]

    circ = entangle side0 ++ entangle side1 ++
           local0 ++ local1 ++
           disentangle side0 corr0 ++ disentangle side1 corr1

    bellIds = concat [ [r, s] | (r, s) <- lsBells side0 ++ lsBells side1 ]

-- | Ebits of a chunk under a split, without synthesizing (exact).
generalizedChunkCost :: F2Vec -> F2Vec -> F2Mat -> [F2Vec] -> Int
generalizedChunkCost mask0 mask1 a parities =
  gsCost (generalizedRankSplitMat mask0 mask1 a parities)

-- | Which distributed synthesis to run on each CNOT/X/phase chunk.
data SynthMethod
  = GeneralizedRank  -- ^ generalizedrank.tex: shared bases + one local pass per QPU
  | BlockULDU        -- ^ legacy: Edmonds phase split, then block-ULDU linear part
  deriving (Show, Eq, Enum, Bounded)

synthesizeUnderQubitSplit :: [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
synthesizeUnderQubitSplit = synthesizeUnderQubitSplitWith GeneralizedRank

synthesizeUnderQubitSplitWith :: SynthMethod -> [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
synthesizeUnderQubitSplitWith method circ ids0 ids1 =
  let sortedIds = ids0 ++ ids1
      numQpu0   = length ids0
      n         = length sortedIds

      chunks = groupBy (\g1 g2 -> isPP g1 == isPP g2) circ

      -- Consecutive CNOT/X/phase gates always land in one chunk, so every such
      -- chunk starts from a non-PP chunk (or the circuit start): its input
      -- is the identity, which is why no A matrix is needed.

      processChunk (accCirc, accEbits) chunk
        | not (isPP (head chunk)) = (accCirc ++ chunk, accEbits)
        | otherwise =
            let (phases, finalMat, finalAff) =
                  extractPhasesAndMatrix sortedIds chunk (identity n)
                (gates, ebits) = case method of
                  GeneralizedRank ->
                    let (g, bells, e) = synthGeneralizedRank sortedIds numQpu0 finalMat phases
                    in (g ++ map Reset bells, e)
                  BlockULDU ->
                    let outB = Map.fromList (zip sortedIds (toList finalMat))
                    in synthDistributedMatroid sortedIds numQpu0 outB phases
                -- Output is A x + b: X on every wire whose affine bit is set,
                -- AFTER the linear synthesis. Single-qubit, so 0 ebits.
                xFix           = [ X q | (q, True) <- zip sortedIds finalAff ]
            in (accCirc ++ gates ++ xFix, accEbits + ebits)
  in foldl' processChunk ([], 0) chunks

data ChunkSummary = ChunkSummary
  {
     -- phase parities, bit i <-> ids !! i
    chunkParities :: [F2Vec],
     -- linear map B, row i = image of ids !! i
    chunkFinal    :: F2Mat

  }

-- | Summarize every CNOT/X/phase chunk once, in the given qubit order.
summarizeChunks :: [ID] -> [Primitive] -> [ChunkSummary]
summarizeChunks ids circ =
  [ summarize chunk | chunk <- chunks, isPP (head chunk) ]
  where
    n = length ids

    chunks = groupBy (\g1 g2 -> isPP g1 == isPP g2) circ

    summarize chunk =
      let (phases, finalMat, _) = extractPhasesAndMatrix ids chunk (identity n)
      in ChunkSummary { chunkParities = map fst phases, chunkFinal = finalMat }