module Feynman.Synthesis.Ranksynth.PooledSynthesis
  ( PoolSettings(..)
  , defaultPoolSettings
  , BarrierMode(..)
  , PhasePlacement(..)
  , PoolStats(..)
  , Segment(..)
  , mkPPSegment
  , segmentCircuit
  , barrierKillMask
  , changedWires
  , generalizedRankSplitWith
  , fixedSplitWith
  , localPlanFull
  , Held(..)
  , rotateHeld
  , clearWireLocal
  , synthesizePooledSegs
  , synthesizePooledSegsWith
  , RelaxView(..)
  , RelaxHook
  , synthesizePooledSegsFull
  , PoolTrace
  , synthesizePooledSegsTraced
  , synthesizePooled
  , pooledCost
  , pooledExamples
  , poolTests
  ) where

import Feynman.Core (Primitive(..), ID, getArgs, catEntanglerMulti, catDisentanglerMulti)
import Feynman.Algebra.Linear
import Feynman.Algebra.Matroid (minSumPartitionPreferring)
import Feynman.Synthesis.Reversible (Phase)
import Feynman.Synthesis.Ranksynth.DistributedSynthesis
  (isPP, extractPhasesAndMatrix, LocalPlan(..), LocalSide(..), synthLocalSide)
import Feynman.Synthesis.Ranksynth.CatStateOptimizer (preservesZValue)

import Data.List (foldl', groupBy, partition, sortOn)
import Data.Maybe (fromMaybe, isJust)
import Data.Bits (popCount)

import qualified Data.Map as Map
import qualified Data.Set as Set

import Control.Monad (replicateM)
import Test.QuickCheck (Gen, choose, elements, quickCheck)

{-Settings-}

-- | What happens to held ancillas at a barrier.
data BarrierMode
  = EvictKilled  -- ^ original rule: rotate, then disentangle every ancilla that
                 --   still touches a wire the barrier changes
  | ClearLocal   -- ^ Section 3: CNOT the changed wire out of the ancillas on its
                 --   own QPU; rotate and drop at most one ancilla on the other QPU
  deriving (Show, Eq, Enum, Bounded)

data PoolSettings = PoolSettings
  { psTieBreak  :: Bool        -- ^ step 2: window-aware tie-break between optimal splits
  , psMaxHeld   :: Maybe Int   -- ^ step 3: most ancillas one QPU keeps across a chunk end
  , psLookahead :: Int         -- ^ step 4: future chunks checked for usefulness (0 = off)
  , psHorizon   :: Int         -- ^ segments followed when measuring a window
  , psBarrier   :: BarrierMode -- ^ barrier rule ('EvictKilled' = original behaviour)
  } deriving (Show)

defaultPoolSettings :: PoolSettings
defaultPoolSettings = PoolSettings
  { psTieBreak  = True
  , psMaxHeld   = Nothing
  , psLookahead = 4
  , psHorizon   = 32
  , psBarrier   = EvictKilled
  }

-- | Who decides on which QPU each phase term of a chunk is implemented.
--   The Int is the position of the chunk in the segment list; the vector is
--   the phase parity over the chunk input (the key of 'segPhases').
data PhasePlacement
  = LocalPlacement
    -- ^ per-chunk matroid intersection (with the step 2/4 tie-break)
  | PreferPlacement (Int -> F2Vec -> Maybe Bool)
    -- ^ per-chunk optimum; Just True / Just False is a strong wish for
    --   QPU0 / QPU1 that only chooses between optimal splits
  | ForcePlacement (Int -> F2Vec -> Maybe Bool)
    -- ^ fixed placement; a term without an entry goes to a side where it is
    --   free if there is one, else to QPU0

-- | Counters of one pooled synthesis run.
data PoolStats = PoolStats
  { pstImports   :: !Int  -- ^ new cat imports (= ebits)
  , pstClears    :: !Int  -- ^ Section 3 step 3: CNOT(changed wire, ancilla) on the same QPU
  , pstRotations :: !Int  -- ^ CNOTs between ancillas of one QPU before a barrier gate
  , pstDropped   :: !Int  -- ^ ancillas disentangled at a barrier
  , pstCapped    :: !Int  -- ^ ancillas disentangled by the 'psMaxHeld' cap
  , pstAtEnd     :: !Int  -- ^ ancillas disentangled at the end of the circuit
  , pstRelaxed   :: !Int  -- ^ chunks whose target a 'RelaxHook' changed (Section 3.2)
  } deriving (Show)

noStats :: PoolStats
noStats = PoolStats 0 0 0 0 0 0 0

{-Segments (split-independent)-}

data Segment
  = PPSegment
      { segPhases :: [Phase]            -- ^ phase terms over the chunk input
      , segMat    :: F2Mat              -- ^ linear part A (row i = parity on wire i)
      , segAff    :: [Bool]             -- ^ affine bits (X after the linear part)
      , segToOut  :: F2Vec -> F2Vec     -- ^ p |-> p A^(-1)
      }
  | BarrierSegment
      { segGates  :: [Primitive]        -- ^ the non-PP gates, unchanged
      , segKill   :: F2Vec              -- ^ wires whose Z value a gate changes
      }

-- | A phase chunk from its phase terms, the rows of its linear part (row i =
--   parity on wire i at the chunk end, over the chunk input) and its affine
--   bits. The rows must be linearly independent.
mkPPSegment :: [Phase] -> [F2Vec] -> [Bool] -> Segment
mkPPSegment phases rows aff = PPSegment phases (fromList rows) aff toOut
  where
    solve   = spanCoordinates rows
    toOut v = fromMaybe (error "mkPPSegment: parity outside the output space") (solve v)

-- | Cut the circuit into phase chunks and barriers, over the wires 'ids'.
segmentCircuit :: [ID] -> [Primitive] -> [Segment]
segmentCircuit ids circ = map toSegment (groupBy (\g1 g2 -> isPP g1 == isPP g2) circ)
  where
    nw = length ids
    toSegment chunk
      | isPP (head chunk) =
          let (phases, a, aff) = extractPhasesAndMatrix ids chunk (identity nw)
          in mkPPSegment phases (toList a) aff
      | otherwise = BarrierSegment chunk (barrierKillMask ids chunk)

-- | Mask of the wires whose computational-basis value some gate changes.
barrierKillMask :: [ID] -> [Primitive] -> F2Vec
barrierKillMask ids gates = fromBits (reverse [ killed q | q <- ids ])
  where killed q = any (\g -> q `elem` getArgs g && not (preservesZValue q g)) gates

-- | Indices (into 'ids') of the wires whose computational-basis value the
--   gate changes. For H q this is [index of q].
changedWires :: [ID] -> Primitive -> [Int]
changedWires ids g = [ j | (j, q) <- zip [0 ..] ids, q `elem` getArgs g, not (preservesZValue q g) ]

{-----------------------------------
 Split with held ancillas and a tie-break
 -----------------------------------}

-- | 'generalizedRankSplit' with ancillas held from earlier chunks and a
--   tie-break.
--
--   * held0: QPU1-wire parts of what QPU0 already holds (free imports to QPU0).
--   * held1: QPU0-wire parts of what QPU1 already holds.
--   * prefer p = Just (True, s) asks to place parity p on QPU0 with strength
--     s, Just (False, s) asks for QPU1, Nothing has no wish. Wishes only
--     choose between optimal splits.
--
--   gsImport0 / gsImport1 are the NEW imports only. gsCost counts new ebits.
generalizedRankSplitWith :: (F2Vec -> Maybe (Bool, Int))
                         -> [F2Vec] -> [F2Vec]
                         -> F2Vec -> F2Vec -> [F2Vec] -> [F2Vec] -> [F2Vec]
                         -> GeneralizedSplit
generalizedRankSplitWith prefer held0 held1 mask0 mask1 rows0 rows1 parities =
  GeneralizedSplit { gsOnQpu0  = onQpu0
                   , gsImport0 = imp0
                   , gsImport1 = imp1
                   , gsLinear  = (length lin0, length lin1)
                   , gsCommon  = length imp0 + length imp1 - length lin0 - length lin1 }
  where
    a12  = map (* mask1) rows0
    a21  = map (* mask0) rows1
    h0   = quotientBy held0          -- remove what QPU0 already holds
    h1   = quotientBy held1
    lin0 = spanBasis (map h0 a12)
    lin1 = spanBasis (map h1 a21)
    q0   = quotientBy (held0 ++ a12)  -- M[pi_1] / (Held0 u A12)
    q1   = quotientBy (held1 ++ a21)  -- M[pi_0] / (Held1 u A21)

    -- Work over indices so equal projections stay distinct (parallel) elements.
    idx  = zip [0 :: Int ..] parities
    m0   = Map.fromList [ (i, q0 (p * mask1)) | (i, p) <- idx ]
    m1   = Map.fromList [ (i, q1 (p * mask0)) | (i, p) <- idx ]
    vecsOf mm s  = map (mm Map.!) (Set.toList s)
    indepIn mm s = let vs = vecsOf mm s in spanRank vs == length vs
    rankIn  mm s = spanRank (vecsOf mm s)

    -- Strongest wishes first.
    wishes = sortOn (negate . snd . snd)
               [ (i, (toQpu0, s)) | (i, p) <- idx, Just (toQpu0, s) <- [prefer p] ]
    prefs  = [ (i, toQpu0) | (i, (toQpu0, _)) <- wishes ]

    (_, side0, _) = minSumPartitionPreferring (Map.keysSet m0)
                      (indepIn m0) (indepIn m1) (rankIn m0) (rankIn m1) prefs

    onQpu0 = [ Set.member i side0 | (i, _) <- idx ]
    -- Representatives modulo the held span: still supported on the other
    -- QPU's wires, and they span exactly the new part.
    imp0   = spanBasis (map h0 (a12 ++ [ p * mask1 | (p, True)  <- zip parities onQpu0 ]))
    imp1   = spanBasis (map h1 (a21 ++ [ p * mask0 | (p, False) <- zip parities onQpu0 ]))

-- | Like 'generalizedRankSplitWith', but the placement of the phase terms is
--   given (onQpu0 has one entry per parity). Imports are whatever this
--   placement needs on top of the held ancillas.
fixedSplitWith :: [Bool]
               -> [F2Vec] -> [F2Vec]
               -> F2Vec -> F2Vec -> [F2Vec] -> [F2Vec] -> [F2Vec]
               -> GeneralizedSplit
fixedSplitWith onQpu0 held0 held1 mask0 mask1 rows0 rows1 parities =
  GeneralizedSplit { gsOnQpu0  = onQpu0
                   , gsImport0 = imp0
                   , gsImport1 = imp1
                   , gsLinear  = (length lin0, length lin1)
                   , gsCommon  = length imp0 + length imp1 - length lin0 - length lin1 }
  where
    a12  = map (* mask1) rows0
    a21  = map (* mask0) rows1
    h0   = quotientBy held0
    h1   = quotientBy held1
    lin0 = spanBasis (map h0 a12)
    lin1 = spanBasis (map h1 a21)
    imp0 = spanBasis (map h0 (a12 ++ [ p * mask1 | (p, True)  <- zip parities onQpu0 ]))
    imp1 = spanBasis (map h1 (a21 ++ [ p * mask0 | (p, False) <- zip parities onQpu0 ]))

{-----------------------------------
 Local plan with ancillas that hold full parities
 -----------------------------------}

-- | Like 'localPlan', but an import may also have a part on this QPU's own
--   wires (a held ancilla's parity, written over the current wires). For a
--   parity v: c = coordinates of v's other-QPU part in the imports' other-QPU
--   parts, and the residual v + sum c_m imports_m lives on this QPU only.
--   With pure other-QPU imports this is exactly 'localPlan'.
localPlanFull :: Int -> [Int] -> F2Vec -> [F2Vec] -> [F2Vec] -> LocalPlan
localPlanFull nw global other imports rows =
  LocalPlan { lpEncode = encode, lpDecode = decode
            , lpTarget = targetRows, lpAncRows = ancRows }
  where
    nl = length global
    k  = length imports
    w  = nl + k

    coords   = spanCoordinates [ v * other | v <- imports ]
    encode v =
      let c = fromMaybe (error "localPlanFull: parity not covered by the held and imported ancillas")
                        (coords (v * other))
          residual = foldl' (+) v [ h | (j, h) <- zip [0 ..] imports, c @. (j :: Int) ]
      in fromBits (reverse ([ residual @. g | g <- global ] ++ [ c @. j | j <- [0 .. k - 1] ]))

    decode r = foldl' (+) (bitVec nw (0 :: Int)) $
                 [ bitI nw g | (j, g) <- zip [0 ..] global, r @. (j :: Int) ] ++
                 [ v | (j, v) <- zip [0 ..] imports, r @. (nl + j) ]

    targetRows = map encode rows
    extras     = completeToInvertible w targetRows

    -- Ancilla j keeps e_{nl+j} (its current value) whenever the completion
    -- allows it, so held parities persist as far as possible.
    unitIndex e = fromMaybe (error "localPlanFull: zero completion vector") (lowestSetBit e)
    own      = Map.fromList [ (unitIndex e - nl, e) | e <- extras, unitIndex e >= nl ]
    rest     = [ e | e <- extras, unitIndex e < nl ]
    free     = [ j | j <- [0 .. k - 1], Map.notMember j own ]
    assigned = Map.union own (Map.fromList (zip free rest))
    ancRows  = [ assigned Map.! j | j <- [0 .. k - 1] ]

{-----------------------------------
 The ancilla pool
 -----------------------------------}

-- | A receiving ancilla that stays alive, and the parity it holds over the
--   current data wires (bit j = ids !! j).
data Held = Held { hRecv :: ID, hVec :: F2Vec } deriving (Show)

-- | Window-aware basis maintenance before a barrier. 'kill' marks the wires
--   the barrier changes. Local CNOTs between the ancillas of one QPU rotate
--   the held span so that as many ancillas as possible hold parities with no
--   killed wire. Returns (CNOTs, survivors, ancillas to disentangle).
--   The survivors span every held parity that avoids the killed wires.
--   With a single killed wire at most one ancilla is returned for
--   disentangling (Section 3, steps 4-5).
rotateHeld :: F2Vec -> [Held] -> ([Primitive], [Held], [Held])
rotateHeld kill = go [] [] []
  where
    -- pivots: newest first, as (kill bit, ancilla)
    go gates pivots keep [] = (gates, reverse keep, reverse (map snd pivots))
    go gates pivots keep (h : hs) =
      let (gs, h') = foldl' reduceBy ([], h) (reverse pivots)
          gates'   = gates ++ gs
      in case lowestSetBit (hVec h' * kill) of
           Nothing -> go gates' pivots (h' : keep) hs
           Just p  -> go gates' ((p, h') : pivots) keep hs

    reduceBy (gs, Held r v) (p, Held pr pv)
      | v @. p    = (gs ++ [CNOT pr r], Held r (v + pv))
      | otherwise = (gs, Held r v)

-- | Section 3, step 3. Wire j (named q) is about to change and the ancillas
--   'hs' are on the same QPU as q. Every ancilla whose parity uses wire j gets
--   CNOT(q, ancilla), so its parity r becomes r + e_j and no longer depends
--   on wire j. Returns (CNOTs, updated ancillas). Nothing is disentangled.
clearWireLocal :: Int -> Int -> ID -> [Held] -> ([Primitive], [Held])
clearWireLocal nw j q hs =
  ( [ CNOT q (hRecv h) | h <- hs, hVec h @. j ]
  , [ if hVec h @. j then h { hVec = hVec h + bitI nw j } else h | h <- hs ] )

{-----------------------------------
 Windows and look-ahead
 -----------------------------------}

-- A segment with this split's demand tests: does a phase chunk need a
-- vector imported to QPU0 (first) or to QPU1 (second)?
data DSeg = DPP Segment (F2Vec -> Bool) (F2Vec -> Bool)
          | DBarrier Segment

inSpan :: [F2Vec] -> F2Vec -> Bool
inSpan vs = let solve = spanCoordinates vs in \v -> isJust (solve v)

-- | Follow a parity through the segments. The parity is given over the input
--   of the first segment. Returns the later phase chunks it reaches (with the
--   parity over their input), and the number of segments it survives
--   ('horizon' when no barrier kills it within the horizon).
--
--   remote = Nothing: the 'EvictKilled' rule (any changed wire kills it).
--   remote = Just r:  the 'ClearLocal' rule for an ancilla whose other-QPU
--   wires are r. Only a change on r kills it; a change on its own QPU's
--   wires is CNOTed out of the parity (Section 3, step 3).
walk :: Int -> Maybe F2Vec -> [DSeg] -> F2Vec -> ([(DSeg, F2Vec)], Int)
walk horizon remote segs v0 = go 0 False segs v0
  where
    go _ _ [] _ = ([], horizon)
    go d started (s : ss) v
      | d >= horizon = ([], horizon)
      | otherwise = case s of
          DPP seg _ _ ->
            let (more, life) = go (d + 1) True ss (segToOut seg v)
            in (if started then (s, v) : more else more, life)
          DBarrier seg -> case remote of
            Nothing
              | popCount (v * segKill seg) /= 0 -> ([], d)
              | otherwise                       -> go (d + 1) True ss v
            Just r
              | popCount (v * segKill seg * r) /= 0 -> ([], d)
              | otherwise -> go (d + 1) True ss (v + v * segKill seg)

{-----------------------------------
 Pooled synthesis
 -----------------------------------}

data PoolState = PoolState
  { stHeld0 :: [Held]   -- ^ receiving ancillas on QPU0
  , stHeld1 :: [Held]   -- ^ receiving ancillas on QPU1
  , stNext  :: !Int     -- ^ next fresh Bell index
  , stEbits :: !Int
  , stStats :: !PoolStats
  , stKeys  :: Map.Map Int (F2Vec -> F2Vec)
    -- ^ per chunk whose phases a 'RelaxHook' rewrote: new parity -> the
    --   parity the 'PhasePlacement' knows
  , stTrace :: PoolTrace
    -- ^ segments synthesized so far, newest first
  }

-- | What a pooled run decided: every segment as it was synthesized (after a
--   'RelaxHook'), and for a phase chunk the QPU of each of its 'segPhases'
--   (True = QPU0; empty for a barrier). It does not depend on the gates, so
--   reading it never runs the Gray synthesis.
type PoolTrace = [(Segment, [Bool])]

-- | What a 'RelaxHook' sees at a chunk that is followed by a barrier and
--   another chunk. All vectors are over the data wires ('ids' order).
data RelaxView = RelaxView
  { rvMask0   :: F2Vec     -- ^ QPU0 wires
  , rvMask1   :: F2Vec     -- ^ QPU1 wires
  , rvHeld0   :: [F2Vec]   -- ^ QPU1-wire parts of what QPU0 holds at the chunk start
  , rvHeld1   :: [F2Vec]   -- ^ QPU0-wire parts of what QPU1 holds at the chunk start
  , rvSeg     :: Segment   -- ^ the chunk (a 'PPSegment')
  , rvBarrier :: Segment   -- ^ the barrier after it (a 'BarrierSegment')
  , rvNext    :: Segment   -- ^ the chunk after the barrier (a 'PPSegment')
  }

-- | Section 3.2 hook: Nothing keeps the chunk; Just (chunk', next', key)
--   synthesizes chunk' in place of the chunk and next' in place of the next
--   chunk. key maps a phase parity of next' back to the parity of the
--   original next chunk (used for 'PhasePlacement' lookups). The hook must
--   keep the circuit the same.
type RelaxHook = RelaxView -> Maybe (Segment, Segment, F2Vec -> F2Vec)

-- | Pooled synthesis over precomputed segments. 'ids' is the wire order of
--   the segments and 'ids0' the wires on QPU0. Returns (gates, ebits).
--   The ebit count does not depend on the gates, so 'pooledCost' (which
--   only reads the count) never runs the Gray synthesis.
synthesizePooledSegs :: PoolSettings -> [ID] -> [Segment] -> [ID] -> ([Primitive], Int)
synthesizePooledSegs cfg ids segs ids0 =
  let (gates, ebits, _) = synthesizePooledSegsWith cfg LocalPlacement ids segs ids0
  in (gates, ebits)

-- | 'synthesizePooledSegsFull' without a relax hook.
synthesizePooledSegsWith :: PoolSettings -> PhasePlacement -> [ID] -> [Segment] -> [ID]
                         -> ([Primitive], Int, PoolStats)
synthesizePooledSegsWith cfg placement = synthesizePooledSegsFull cfg placement Nothing


synthesizePooledSegsFull :: PoolSettings -> PhasePlacement -> Maybe RelaxHook
                         -> [ID] -> [Segment] -> [ID]
                         -> ([Primitive], Int, PoolStats)
synthesizePooledSegsFull cfg placement relax ids segs ids0 =
  let (gates, ebits, stats, _) = synthesizePooledSegsTraced cfg placement relax ids segs ids0
  in (gates, ebits, stats)

-- | 'synthesizePooledSegsFull' that also returns the decisions of the run,
--   the input of the ancilla scheduler (Section 4, 'AncillaSchedule').
synthesizePooledSegsTraced :: PoolSettings -> PhasePlacement -> Maybe RelaxHook
                           -> [ID] -> [Segment] -> [ID]
                           -> ([Primitive], Int, PoolStats, PoolTrace)
synthesizePooledSegsTraced cfg placement relax ids segs ids0 =
  go (PoolState [] [] 0 0 noStats Map.empty []) (zip [0 ..] (map decorate segs))
  where
    nw       = length ids
    side0Set = Set.fromList ids0
    onSide0  = [ Set.member q side0Set | q <- ids ]
    mask0    = fromBits (reverse onSide0)
    mask1    = fromBits (reverse (map not onSide0))
    global0  = [ i | (i, True)  <- zip [0 ..] onSide0 ]
    global1  = [ i | (i, False) <- zip [0 ..] onSide0 ]
    wires0   = [ ids !! i | i <- global0 ]
    wires1   = [ ids !! i | i <- global1 ]
    horizon  = max 1 (psHorizon cfg)

    -- Window rule for an ancilla whose other-QPU wires are 'remote'.
    remoteFor remote = case psBarrier cfg of
      EvictKilled -> Nothing
      ClearLocal  -> Just remote

    -- A global wish always beats a window wish.
    globalStrength = maxBound `div` 2 :: Int

    support v = [ q | (j, q) <- zip [0 :: Int ..] ids, v @. j ]

    disentangle h = catDisentanglerMulti (support (hVec h)) (hRecv h) ++ [Reset (hRecv h)]

    decorate seg@(PPSegment phases a _ _) =
      let (rows0, rows1) = splitRowsByMask mask0 a
          parities       = map fst phases
      in DPP seg (inSpan (map (* mask1) (rows0 ++ parities)))
                 (inSpan (map (* mask0) (rows1 ++ parities)))
    decorate seg = DBarrier seg

    go st [] =
      let final = stHeld0 st ++ stHeld1 st
      in ( concatMap disentangle final
         , stEbits st
         , (stStats st) { pstAtEnd = length final }
         , reverse (stTrace st) )
    go st ((k, s0) : rest0) =
      let (s, rest, st0) = relaxAt st s0 rest0
          (gates, st') = case s of
            DPP seg _ _  -> stepPP st0 k s seg (map snd rest)
            DBarrier seg -> stepBarrier st0 seg
          (more, total, stats, trace) = go st' rest
      in (gates ++ more, total, stats, trace)

    -- Section 3.2: let the hook change this chunk and the next one.
    relaxAt st s rest = case (relax, s, rest) of
      (Just hook, DPP seg _ _, (kb, b@(DBarrier bseg)) : (kn, DPP nseg _ _) : more) ->
        let view = RelaxView { rvMask0 = mask0, rvMask1 = mask1
                             , rvHeld0 = map ((* mask1) . hVec) (stHeld0 st)
                             , rvHeld1 = map ((* mask0) . hVec) (stHeld1 st)
                             , rvSeg = seg, rvBarrier = bseg, rvNext = nseg }
        in case hook view of
             Nothing -> (s, rest, st)
             Just (seg', nseg', key) ->
               let -- a key the next chunk already had (from an earlier
                   -- rewrite) is applied after the new one
                   old   = Map.findWithDefault id kn (stKeys st)
                   stats = (stStats st) { pstRelaxed = pstRelaxed (stStats st) + 1 }
               in ( decorate seg'
                  , (kb, b) : (kn, decorate nseg') : more
                  , st { stKeys = Map.insert kn (old . key) (stKeys st), stStats = stats } )
      _ -> (s, rest, st)

    -- Barrier: see 'BarrierMode'.
    stepBarrier st seg = case psBarrier cfg of
      EvictKilled ->
        let kill               = segKill seg
            (rot0, keep0, ev0) = rotateHeld kill (stHeld0 st)
            (rot1, keep1, ev1) = rotateHeld kill (stHeld1 st)
            stats = (stStats st)
                      { pstRotations = pstRotations (stStats st) + length rot0 + length rot1
                      , pstDropped   = pstDropped (stStats st) + length ev0 + length ev1 }
        in ( rot0 ++ rot1 ++ concatMap disentangle (ev0 ++ ev1) ++ segGates seg
           , st { stHeld0 = keep0, stHeld1 = keep1, stStats = stats
                , stTrace = (seg, []) : stTrace st } )
      ClearLocal ->
        let (revChunks, h0, h1, stats) =
              foldl' clearGate ([], stHeld0 st, stHeld1 st, stStats st) (segGates seg)
        in ( concat (reverse revChunks)
           , st { stHeld0 = h0, stHeld1 = h1, stStats = stats
                , stTrace = (seg, []) : stTrace st } )

    -- Section 3, steps 1-6, for one barrier gate: clear every wire the gate
    -- changes, then apply the gate. Chunks are collected newest first.
    clearGate (revChunks, h0, h1, stats) g =
      let (revChunks', h0', h1', stats') =
            foldl' clearWire (revChunks, h0, h1, stats) (changedWires ids g)
      in ([g] : revChunks', h0', h1', stats')

    clearWire (revChunks, h0, h1, stats) j
      | mask0 @. j =
          -- wire j is on QPU0: step 3 on QPU0, steps 4-5 on QPU1
          let (cl, h0')      = clearWireLocal nw j q h0
              (rot, h1', ev) = rotateHeld (bitI nw j) h1
          in ( concatMap disentangle ev : rot : cl : revChunks, h0', h1'
             , count (length cl) (length rot) (length ev) )
      | otherwise =
          -- wire j is on QPU1: step 3 on QPU1, steps 4-5 on QPU0
          let (cl, h1')      = clearWireLocal nw j q h1
              (rot, h0', ev) = rotateHeld (bitI nw j) h0
          in ( concatMap disentangle ev : rot : cl : revChunks, h0', h1'
             , count (length cl) (length rot) (length ev) )
      where
        q = ids !! j
        count c r e = stats { pstClears    = pstClears stats + c
                            , pstRotations = pstRotations stats + r
                            , pstDropped   = pstDropped stats + e }

    -- Phase chunk: new imports, one local synthesis per QPU, carry the pool.
    stepPP st k cur seg rest =
      let a              = segMat seg
          phases         = segPhases seg
          parities       = map fst phases
          (rows0, rows1) = splitRowsByMask mask0 a
          held0          = stHeld0 st
          held1          = stHeld1 st
          heldV0         = map ((* mask1) . hVec) held0
          heldV1         = map ((* mask0) . hVec) held1
          keyOf    = Map.findWithDefault id k (stKeys st)
          plan = case placement of
            LocalPlacement ->
              generalizedRankSplitWith (preferFor cur rest)
                heldV0 heldV1 mask0 mask1 rows0 rows1 parities
            PreferPlacement wish ->
              let prefer p = case wish k (keyOf p) of
                    Just b  -> Just (b, globalStrength)
                    Nothing -> preferFor cur rest p
              in generalizedRankSplitWith prefer
                   heldV0 heldV1 mask0 mask1 rows0 rows1 parities
            ForcePlacement force ->
              fixedSplitWith [ fromMaybe (freeSide p) (force k (keyOf p)) | p <- parities ]
                heldV0 heldV1 mask0 mask1 rows0 rows1 parities
          new0 = gsImport0 plan
          new1 = gsImport1 plan
          k0   = length new0
          k1   = length new1
          base = stNext st
          bellNames i = ("bellP" ++ show (2 * i), "bellP" ++ show (2 * i + 1))
          bells0 = map bellNames [base .. base + k0 - 1]
          bells1 = map bellNames [base + k0 .. base + k0 + k1 - 1]
          -- The sender is measured inside the entangler, so it is reset at once.
          entangle vs bs = concat [ catEntanglerMulti (support v) r s ++ [Reset s]
                                  | (v, (r, s)) <- zip vs bs ]

          recv0    = map hRecv held0 ++ map fst bells0
          recv1    = map hRecv held1 ++ map fst bells1
          imports0 = map hVec held0 ++ new0
          imports1 = map hVec held1 ++ new1
          lp0      = localPlanFull nw global0 mask1 imports0 rows0
          lp1      = localPlanFull nw global1 mask0 imports1 rows1

          (tagged0, tagged1) = partition snd (zip phases (gsOnQpu0 plan))
          side0 = LocalSide { lsWires = wires0, lsGlobal = global0, lsOther = mask1
                            , lsImports = imports0, lsBells = [ (r, r) | r <- recv0 ] }
          side1 = LocalSide { lsWires = wires1, lsGlobal = global1, lsOther = mask0
                            , lsImports = imports1, lsBells = [ (r, r) | r <- recv1 ] }
          local0 = synthLocalSide side0 lp0 (map fst tagged0)
          local1 = synthLocalSide side1 lp1 (map fst tagged1)

          -- Output is A z + b. X on the data wires with b set. An ancilla that
          -- holds c.(A z) must hold c.(A z + b), so it gets X when c.b is odd.
          aff    = segAff seg
          bvec   = fromBits (reverse aff)
          xFix   = [ X q | (q, True) <- zip ids aff ]
          carry lp recvs = [ Held r (segToOut seg (lpDecode lp row))
                           | (r, row) <- zip recvs (lpAncRows lp) ]
          out0   = carry lp0 recv0
          out1   = carry lp1 recv1
          ancFix = [ X (hRecv h) | h <- out0 ++ out1, odd (popCount (hVec h * bvec)) ]

          (cap0, keep0, n0) = applyCap rest mask1 out0
          (cap1, keep1, n1) = applyCap rest mask0 out1

          gates = entangle new0 bells0 ++ entangle new1 bells1
               ++ local0 ++ local1 ++ xFix ++ ancFix ++ cap0 ++ cap1
          stats = (stStats st) { pstImports = pstImports (stStats st) + k0 + k1
                               , pstCapped  = pstCapped (stStats st) + n0 + n1 }
          st'   = st { stHeld0 = keep0, stHeld1 = keep1
                     , stNext = base + k0 + k1, stEbits = stEbits st + k0 + k1
                     , stStats = stats, stTrace = (seg, gsOnQpu0 plan) : stTrace st }
      in (gates, st')

    -- Forced placement without an entry: a side where the term is free.
    freeSide p = popCount (p * mask0) /= 0 || popCount (p * mask1) == 0

    -- Step 3 cap: keep the ancillas with the longest remaining window.
    -- 'remote' is the other QPU's wire mask for these ancillas.
    applyCap rest remote hs = case psMaxHeld cfg of
      Just cap | length hs > max 0 cap ->
        let life h   = snd (walk horizon (remoteFor remote) rest (hVec h))
            ranked   = sortOn life hs
            (ev, kp) = splitAt (length hs - max 0 cap) ranked
        in (concatMap disentangle ev, kp, length ev)
      _ -> ([], hs, 0)

    -- Steps 2 and 4: wish for the side whose import is useful in more of the
    -- next 'psLookahead' chunks, then for the side whose import lives longer.
    preferFor cur rest p
      | not (psTieBreak cfg)                 = Nothing
      | popCount v0 == 0 || popCount v1 == 0 = Nothing   -- one side is free anyway
      | s0 > s1                              = Just (True,  strength s0 s1)
      | s1 > s0                              = Just (False, strength s1 s0)
      | otherwise                            = Nothing
      where
        v0 = p * mask1          -- what QPU0 would import for p
        v1 = p * mask0          -- what QPU1 would import for p
        need0 d = case d of { DPP _ f _ -> f; _ -> const False }
        need1 d = case d of { DPP _ _ f -> f; _ -> const False }
        s0 = future mask1 need0 v0
        s1 = future mask0 need1 v1
        future remote needOf v =
          let (reached, life) = walk horizon (remoteFor remote) (cur : rest) v
              useful = length [ () | (d, u) <- take (max 0 (psLookahead cfg)) reached
                                   , let r = u * remote
                                   , popCount r /= 0
                                   , needOf d r ]
          in (useful, life)
        strength (u, l) (u', l') = (u - u') * (horizon + 1) + (l - l')

-- | Pooled synthesis of a circuit. The wire order is ids0 ++ ids1.
synthesizePooled :: PoolSettings -> [Primitive] -> [ID] -> [ID] -> ([Primitive], Int)
synthesizePooled cfg circ ids0 ids1 =
  synthesizePooledSegs cfg ids (segmentCircuit ids circ) ids0
  where ids = ids0 ++ ids1

-- | Ebits only (no Gray synthesis runs).
pooledCost :: PoolSettings -> [ID] -> [Segment] -> [ID] -> Int
pooledCost cfg ids segs ids0 = snd (synthesizePooledSegs cfg ids segs ids0)

{-----------------------------------
 Examples and tests
 -----------------------------------}

-- | The examples from the discussion, with x on QPU0 and y on QPU1, and one
--   example for the Section 3 barrier rule.
pooledExamples :: [(String, Int)]
pooledExamples =
  [ ("H x between the phases (expect 1)", cost defaultPoolSettings hx ["x"] ["y"])
  , ("H y between the phases (expect 1)", cost defaultPoolSettings hy ["x"] ["y"])
  , ("CNOT y x; H y; CNOT y x; T x (expect 2, Z-basis limit)", cost defaultPoolSettings yy ["x"] ["y"])
  , ("Section 3 example, evict rule (expect 3)", cost defaultPoolSettings sec3 ["a", "b", "c"] ["y"])
  , ("Section 3 example, clear rule (expect 2)", cost clearCfg sec3 ["a", "b", "c"] ["y"])
  ]
  where
    cost cfg c i0 i1 = snd (synthesizePooled cfg c i0 i1)
    clearCfg = defaultPoolSettings { psBarrier = ClearLocal }
    body   = [CNOT "x" "y", T "y", CNOT "x" "y"]
    hx     = body ++ [H "x"] ++ body
    hy     = body ++ [H "y"] ++ body
    yy     = [CNOT "y" "x", H "y", CNOT "y" "x", T "x"]
    -- QPU0 imports y for the phases b+y, c+y; CNOT a y makes that ancilla
    -- hold a + y over the chunk output. At H a, the clear rule CNOTs a out
    -- of it (it keeps y), the evict rule drops it. The phase b + y after
    -- the H is then free only under the clear rule.
    sec3   = [ CNOT "b" "y", T "y", CNOT "b" "y"
             , CNOT "c" "y", T "y", CNOT "c" "y"
             , CNOT "a" "y"
             , H "a"
             , CNOT "b" "y", T "y", CNOT "b" "y" ]

-- The split is exact and optimal with held ancillas and any wishes.
prop_SplitWithOptimal :: Gen Bool
prop_SplitWithOptimal = do
  nw  <- choose (2, 7)
  n0  <- choose (1, nw - 1)
  a   <- arbitraryInvertible nw
  k   <- choose (0, 6)
  ps  <- arbitraryVecs k nw
  hk0 <- choose (0, 3)
  hk1 <- choose (0, 3)
  hv0 <- arbitraryVecs hk0 nw
  hv1 <- arbitraryVecs hk1 nw
  ws  <- replicateM k (elements [Nothing, Just (True, 1), Just (False, 1), Just (True, 5), Just (False, 5)])
  let (mask0, mask1) = qpuMasks nw n0
      (rows0, rows1) = splitRowsByMask mask0 a
      held0          = map (* mask1) hv0
      held1          = map (* mask0) hv1
      prefer p       = maybe Nothing id (lookup p (zip ps ws))
      g              = generalizedRankSplitWith prefer held0 held1 mask0 mask1 rows0 rows1 ps
      costOf asg     = spanRank (held0 ++ map (* mask1) (rows0 ++ [ p | (p, True)  <- zip ps asg ]))
                     - spanRank held0
                     + spanRank (held1 ++ map (* mask0) (rows1 ++ [ p | (p, False) <- zip ps asg ]))
                     - spanRank held1
      best           = minimum [ costOf asg | asg <- replicateM k [False, True] ]
  return $ gsCost g == costOf (gsOnQpu0 g) && gsCost g == best

-- A fixed placement costs exactly what it needs on top of the held span.
prop_FixedSplitExact :: Gen Bool
prop_FixedSplitExact = do
  nw  <- choose (2, 7)
  n0  <- choose (1, nw - 1)
  a   <- arbitraryInvertible nw
  k   <- choose (0, 6)
  ps  <- arbitraryVecs k nw
  asg <- replicateM k (elements [False, True])
  hk0 <- choose (0, 3)
  hk1 <- choose (0, 3)
  hv0 <- arbitraryVecs hk0 nw
  hv1 <- arbitraryVecs hk1 nw
  let (mask0, mask1) = qpuMasks nw n0
      (rows0, rows1) = splitRowsByMask mask0 a
      held0          = map (* mask1) hv0
      held1          = map (* mask0) hv1
      g              = fixedSplitWith asg held0 held1 mask0 mask1 rows0 rows1 ps
      need           = spanRank (held0 ++ map (* mask1) (rows0 ++ [ p | (p, True)  <- zip ps asg ]))
                     - spanRank held0
                     + spanRank (held1 ++ map (* mask0) (rows1 ++ [ p | (p, False) <- zip ps asg ]))
                     - spanRank held1
  return $ gsCost g == need && gsOnQpu0 g == asg

-- Encoding then decoding gives the parity back, with imports that have
-- parts on both QPUs.
prop_LocalPlanFullRoundTrip :: Gen Bool
prop_LocalPlanFullRoundTrip = do
  nw   <- choose (2, 7)
  n0   <- choose (1, nw - 1)
  k    <- choose (0, 4)
  imps <- arbitraryVecs k nw
  cs   <- replicateM k (elements [False, True])
  loc  <- fromBits <$> replicateM nw (elements [False, True])
  let (mask0, mask1) = qpuMasks nw n0
      v  = (loc * mask0) + foldl' (+) (bitVec nw (0 :: Int)) [ h | (h, True) <- zip imps cs ]
      lp = localPlanFull nw [0 .. n0 - 1] mask1 imps []
  return $ lpDecode lp (lpEncode lp v) == v

-- Survivors avoid the killed wires, the total span is unchanged, and the
-- survivors span every held parity that avoids the killed wires.
prop_RotateHeld :: Gen Bool
prop_RotateHeld = do
  nw   <- choose (1, 8)
  k    <- choose (0, 5)
  vs   <- arbitraryVecs k nw
  kill <- fromBits <$> replicateM nw (elements [False, True])
  let held          = [ Held ("anc" ++ show i) v | (i, v) <- zip [0 :: Int ..] vs ]
      (_, keep, ev) = rotateHeld kill held
      keptVs        = map hVec keep
  return $ all (\v -> popCount (v * kill) == 0) keptVs
        && spanRank (keptVs ++ map hVec ev) == spanRank vs
        && spanRank keptVs == spanRank vs - spanRank (map (* kill) vs)

-- Section 3: one changed wire drops at most one ancilla on the other QPU,
-- and after the local clear no ancilla on either QPU depends on the wire.
prop_ClearOneWire :: Gen Bool
prop_ClearOneWire = do
  nw <- choose (1, 8)
  j  <- choose (0, nw - 1)
  k0 <- choose (0, 4)
  k1 <- choose (0, 4)
  vs0 <- arbitraryVecs k0 nw
  vs1 <- arbitraryVecs k1 nw
  let same           = [ Held ("s" ++ show i) v | (i, v) <- zip [0 :: Int ..] vs0 ]
      other          = [ Held ("o" ++ show i) v | (i, v) <- zip [0 :: Int ..] vs1 ]
      (_, same')     = clearWireLocal nw j "q" same
      (_, keep, ev)  = rotateHeld (bitI nw j) other
  return $ length same' == length same
        && all (\h -> not (hVec h @. j)) (same' ++ keep)
        && length ev <= 1
        && length keep + length ev == length other

poolTests :: IO ()
poolTests = do
  quickCheck prop_SplitWithOptimal
  quickCheck prop_FixedSplitExact
  quickCheck prop_LocalPlanFullRoundTrip
  quickCheck prop_RotateHeld
  quickCheck prop_ClearOneWire
  mapM_ (\(name, e) -> putStrLn (name ++ ": " ++ show e ++ " ebits")) pooledExamples