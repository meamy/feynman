module Feynman.Synthesis.Ranksynth.AncillaSchedule
  ( ScheduleMode(..)
  , Qpu(..)
  , Pair(..)
  , at
  , Action(..)
  , Schedule(..)
  , scheduleTrace
  , showSchedule
  , isBellAncilla
  , maxAncillasInUse
  ) where

import Feynman.Core (Primitive(..), ID, Angle, getArgs, catEntanglerMulti, catDisentanglerMulti)
import Feynman.Algebra.Linear
import Feynman.Synthesis.Ranksynth.DistributedSynthesis (LocalPlan(..), LocalSide(..), synthLocalSide)
import Feynman.Synthesis.Ranksynth.PooledSynthesis

import Data.Bits (popCount)
import Data.List (foldl', intercalate, mapAccumL, minimumBy, partition)
import Data.Maybe (fromMaybe)
import Data.Ord (comparing)

import Data.Map (Map)
import qualified Data.Map as Map
import qualified Data.Set as Set

{-Settings and result-}

data ScheduleMode
  = ScheduleOff     -- ^ keep the circuit of the pooled run
  | SchedulePinned  -- ^ Section 4 as written: the shares of a block's linear part
                    --   are all live when the block's linear map is applied
  | ScheduleSplit   -- ^ also try to do the linear map one QPU at a time ('splitBlock')
  deriving (Show, Eq, Enum, Bounded)

data Schedule = Schedule
  { scActions :: [Action]
  , scGates   :: [Primitive]
  , scEbits   :: Int
  , scPeak    :: Int       -- ^ most ancillas in use at once, both QPUs together
                           --   (the number 'maxAncillasInUse' counts on 'scGates')
  , scPerQpu  :: Pair Int  -- ^ most ancillas in use at once on each QPU
  , scLabel   :: String    -- ^ which variant won
  }

{-The two QPUs-}

data Qpu = Q0 | Q1 deriving (Show, Eq, Ord)

-- | One value per QPU.
data Pair a = Pair a a deriving (Show, Eq)

at :: Pair a -> Qpu -> a
at (Pair a _) Q0 = a
at (Pair _ b) Q1 = b

put :: Qpu -> a -> Pair a -> Pair a
put Q0 a (Pair _ b) = Pair a b
put Q1 b (Pair a _) = Pair a b

both :: (Qpu -> a) -> Pair a
both f = Pair (f Q0) (f Q1)

other :: Qpu -> Qpu
other Q0 = Q1
other Q1 = Q0

data Layout = Layout
  { loIds   :: [ID]
  , loWidth :: Int
  , loMask  :: Pair F2Vec  -- ^ the wires of each QPU
  , loWires :: Pair [Int]
  }

mkLayout :: [ID] -> [ID] -> Layout
mkLayout ids ids0 = Layout
  { loIds   = ids
  , loWidth = length ids
  , loMask  = Pair (mask on0) (mask (map not on0))
  , loWires = Pair [ j | (j, True) <- zip [0 ..] on0 ] [ j | (j, False) <- zip [0 ..] on0 ] }
  where
    side0 = Set.fromList ids0
    on0   = [ Set.member q side0 | q <- ids ]
    mask  = fromBits . reverse

-- | The part of a parity that a QPU does not have on its own wires.
need :: Layout -> Qpu -> F2Vec -> F2Vec
need lo s v = v * (loMask lo `at` other s)

-- | Values of the QPU's own wires (unit vectors).
unitsOf :: Layout -> Qpu -> [F2Vec]
unitsOf lo s = [ bitI (loWidth lo) j | j <- loWires lo `at` s ]

-- | Rows of a block's linear part that end on the QPU's wires.
rowsOf :: Layout -> Qpu -> Segment -> [F2Vec]
rowsOf lo s seg = [ r | (j, r) <- zip [0 :: Int ..] (toList (segMat seg)), (loMask lo `at` s) @. j ]

{-Subspaces-}

isZero :: F2Vec -> Bool
isZero v = popCount v == 0

-- | v as a row vector times the matrix with the given rows.
combine :: Int -> F2Vec -> [F2Vec] -> F2Vec
combine nw v rows = foldl' (+) (bitVec nw (0 :: Int)) [ r | (j, r) <- zip [0 :: Int ..] rows, v @. j ]

-- | For pairs (key, vector): the combinations of the vectors whose keys sum
--   to 0. Independent vectors give a basis.
kernelOf :: [(F2Vec, F2Vec)] -> [F2Vec]
kernelOf = go []
  where
    go _ [] = []
    go pivots (kv : rest) =
      let (k, v) = foldl' reduceBy kv (reverse pivots)
      in case lowestSetBit k of
           Nothing -> v : go pivots rest
           Just p  -> go ((p, k, v) : pivots) rest
    reduceBy (k, v) (p, k', v') = if k @. p then (k + k', v + v') else (k, v)

-- | A basis of span us /\ span ws, for independent us.
meet :: [F2Vec] -> [F2Vec] -> [F2Vec]
meet us ws = let q = quotientBy ws in kernelOf [ (q u, u) | u <- us ]

-- | A basis of the vectors in span vs that use no wire of 'kill' (vs independent).
avoiding :: F2Vec -> [F2Vec] -> [F2Vec]
avoiding kill vs = kernelOf [ (v * kill, v) | v <- vs ]

-- | For each vector: is it independent of 'base' and of the ones before it?
newDirections :: [F2Vec] -> [F2Vec] -> [Bool]
newDirections base = go base (spanRank base)
  where
    go _ _ [] = []
    go acc r (v : vs)
      | spanRank (v : acc) > r = True  : go (v : acc) (r + 1) vs
      | otherwise              = False : go acc r vs

{-Steps: what the pooled run decided-}

data BlockPhase = BlockPhase { bpQpu :: Qpu, bpParity :: F2Vec, bpAngle :: Angle }

data Step
  = Block Segment [BlockPhase]  -- ^ a CNOT-dihedral block; its 'segPhases' are not used
  | Barrier Segment

toSteps :: PoolTrace -> [Step]
toSteps = map toStep
  where
    toStep (seg@PPSegment{}, on0) =
      Block seg [ BlockPhase (if b then Q0 else Q1) p a
                | ((p, a), b) <- zip (segPhases seg) on0, not (isZero p) ]
    toStep (seg, _) = Barrier seg

{-----------------------------------
 Splitting the linear part of a block
 -----------------------------------}

-- | Write a block as two blocks: the first gives the wires of QPU s their
--   final values, the second only changes the other QPU. The shares of the
--   two linear parts are then never live together, and the ebits stay
--   rank A12 + rank A21.
--
--   Let s = QPU0, A = [A11 A12; A21 A22], a = rank A12, b = rank A21, and
--   d = n0 - rank A11. The first block ends in [A11 A12; R], where R has
--
--     * d rows of [A21 A22] whose left parts complete the row space of A11,
--     * the n1 - b independent combinations of [A21 A22] with left part 0,
--     * b - d unit rows that make the matrix invertible.
--
--   It needs a shares on QPU0 and d on QPU1. All but b - d dimensions of
--   [A21 A22] are then on QPU1, so the second block needs b - d shares:
--   a + d + (b - d) = a + b ebits, and max (a + d) (b - d) live shares
--   instead of a + b.
splitBlock :: Layout -> Qpu -> Step -> [Step]
splitBlock lo s step = case step of
  Block seg phases
    | all (needsShares seg) [s, o] ->
        [ Block first [ p | p <- phases, bpQpu p == s ]
        , Block second [ p { bpParity = segToOut first (bpParity p) } | p <- phases, bpQpu p == o ] ]
    where
      rows     = toList (segMat seg)
      final    = rowsOf lo s seg
      wiresO   = loWires lo `at` o
      own v    = v * (loMask lo `at` s)
      swapped  = [ (j, rows !! j) | (j, True) <- zip wiresO (newDirections (spanBasis (map own final))
                                                                [ own (rows !! j) | j <- wiresO ]) ]
      pure0    = kernelOf [ (own (rows !! j), rows !! j) | j <- wiresO ]
      units    = [ (j, bitI nw j) | (j, True) <- zip wiresO (newDirections (final ++ map snd swapped ++ pure0)
                                                                [ bitI nw j | j <- wiresO ]) ]
      -- Rows with a natural wire stay there; the others fill the free wires.
      fixed    = Map.union (Map.fromList swapped) (Map.fromList units)
      loose    = pure0 ++ [ u | (j, u) <- units, j `elem` map fst swapped ]
      temp     = Map.union fixed (Map.fromList (zip [ j | j <- wiresO, Map.notMember j fixed ] loose))
      middle   = [ Map.findWithDefault r j temp | (j, r) <- zip [0 ..] rows ]
      first    = mkPPSegment [] middle (map (const False) middle)
      second   = mkPPSegment [] (map (segToOut first) rows) (segAff seg)
  _ -> [step]
  where
    nw = loWidth lo
    o  = other s
    needsShares seg q = any (not . isZero . need lo q) (rowsOf lo q seg)

{-----------------------------------
 Phase windows (boundary edges of the phase nodes)
 -----------------------------------}

-- | A phase term and its parity and angle in every block where it can be
--   applied. Moving a phase over an X on its parity negates the angle (up to
--   a global phase).
data Movable = Movable
  { mvQpu  :: Qpu
  , mvHome :: Int                     -- ^ the step it comes from
  , mvAt   :: Map Int (F2Vec, Angle)  -- ^ step -> (parity over the step's input, angle)
  }

-- | Steps a phase may move in each direction.
windowLimit :: Int
windowLimit = 32

windows :: [Step] -> [Movable]
windows steps =
  [ Movable (bpQpu p) k (Map.fromList ((k, here) : later 0 k here ++ earlier 0 k here))
  | (k, Block _ phases) <- zip [0 ..] steps, p <- phases, let here = (bpParity p, bpAngle p) ]
  where
    stepAt    = Map.fromList (zip [0 :: Int ..] steps)
    affine    = fromBits . reverse . segAff
    signed b a = if b then negate a else a

    later n k (p, a)
      | n >= windowLimit = []
      | otherwise = case (Map.lookup k stepAt, Map.lookup (k + 1) stepAt) of
          (Just (Block seg _), Just _) ->
            let p' = segToOut seg p
            in arrive (k + 1) (p', signed (odd (popCount (p' * affine seg))) a)
          (Just (Barrier seg), Just _) | isZero (p * segKill seg) -> arrive (k + 1) (p, a)
          _ -> []
      where arrive k' v = [ (k', v) | isBlock k' ] ++ later (n + 1) k' v

    earlier n k (p, a)
      | n >= windowLimit = []
      | otherwise = case Map.lookup (k - 1) stepAt of
          Just (Block seg _) ->
            let rows = toList (segMat seg)
                v    = (combine (length rows) p rows, signed (odd (popCount (p * affine seg))) a)
            in (k - 1, v) : earlier (n + 1 :: Int) (k - 1) v
          Just (Barrier seg) | isZero (p * segKill seg) -> earlier (n + 1) (k - 1) (p, a)
          _ -> []

    isBlock k = case Map.lookup k stepAt of { Just (Block _ _) -> True; _ -> False }

-- | When a phase must be applied at the latest.
data Due = DueHome    -- ^ in its own block
         | DueLatest  -- ^ in the last block of its window

-- | Move phases inside their windows: a phase is applied in the first block
--   where the shares sent so far already cover it, and otherwise when it is
--   due. A phase that is local in its own block does not move.
movePhases :: Layout -> Due -> [Step] -> [Step]
movePhases lo due steps =
  [ case st of
      Block seg phases -> Block seg (filter isLocal phases ++ Map.findWithDefault [] k moved)
      _                -> st
  | (k, st) <- zip [0 ..] steps ]
  where
    isLocal p = isZero (need lo (bpQpu p) (bpParity p))
    movable   = [ (f, dueStep f) | f <- windows steps
                                 , not (isZero (need lo (mvQpu f) (fst (mvAt f Map.! mvHome f)))) ]
    dueStep f = case due of
      DueHome   -> mvHome f
      DueLatest -> fst (Map.findMax (mvAt f))
    moved = Map.fromListWith (flip (++))
              [ (k, [BlockPhase (mvQpu f) p a]) | (f, k) <- assign (Pair [] []) (zip [0 ..] steps) movable
                                                , let (p, a) = mvAt f Map.! k ]

    -- 'sent': span of the shares each QPU has received and could still hold.
    assign _ [] _ = []
    assign sent ((_, Barrier seg) : rest) fs =
      assign (both (\s -> avoiding (need lo s (segKill seg)) (sent `at` s))) rest fs
    assign sent ((k, Block seg _) : rest) fs =
      let needAt f  = need lo (mvQpu f) (fst (mvAt f Map.! k))
          now       = both (\s -> spanBasis (sent `at` s ++ map (need lo s) (rowsOf lo s seg)
                                               ++ [ needAt f | (f, d) <- fs, d == k, mvQpu f == s ]))
          missing   = both (\s -> quotientBy (now `at` s))
          ready (f, d) = d == k || (Map.member k (mvAt f) && isZero ((missing `at` mvQpu f) (needAt f)))
          (here, left) = partition ready fs
      in [ (f, k) | (f, _) <- here ] ++ assign (both (\s -> afterLinear lo s seg (now `at` s))) rest left

-- | The shares of QPU s after the linear map of a block, over its output
--   wires. The QPU keeps the span of its wires and shares, so the dimension
--   does not change.
afterLinear :: Layout -> Qpu -> Segment -> [F2Vec] -> [F2Vec]
afterLinear lo s seg shares = spanBasis [ need lo s (segToOut seg v) | v <- unitsOf lo s ++ shares ]

{-----------------------------------
 Demands (backward pass)
 -----------------------------------}

-- | What each QPU needs from the other one, as bases over the input wires
--   of the step ('dmAfter': over its output wires).
data Demand = Demand
  { dmMust  :: Pair [F2Vec]  -- ^ to apply the linear map of the block
  , dmKeep  :: Pair [F2Vec]  -- ^ 'dmMust' and everything later steps can still use
  , dmAfter :: Pair [F2Vec]  -- ^ everything later steps can use, after this step
  }

demands :: Layout -> [Step] -> [Demand]
demands lo = snd . foldr step (Pair [] [], [])
  where
    step (Barrier seg) (after, acc) =
      -- a share that uses a wire the barrier changes ends here
      let before = both (\s -> avoiding (need lo s (segKill seg)) (after `at` s))
      in (before, Demand before before before : acc)
    step (Block seg phases) (after, acc) =
      let rows   = toList (segMat seg)
          must   = both (\s -> spanBasis (map (need lo s) (rowsOf lo s seg)))
          keep   = both (\s -> spanBasis (must `at` s ++ [ need lo s (combine (loWidth lo) v rows) | v <- after `at` s ]))
          before = both (\s -> spanBasis (keep `at` s ++ [ need lo s (bpParity p) | p <- phases, bpQpu p == s ]))
      in (before, Demand must keep after : acc)

{-----------------------------------
 Greedy ordering (forward pass)
 -----------------------------------}

-- | One item of the ordering. Vectors are over the wires at that point.
data Action
  = Send Qpu F2Vec                    -- ^ the QPU receives this parity of the other QPU's wires (1 ebit)
  | Phases Qpu [BlockPhase]           -- ^ phases the QPU can apply with its wires and shares
  | Keep Qpu [F2Vec]                  -- ^ keep a basis of this space, free the other ancillas
  | Linear Segment (Pair [BlockPhase]) -- ^ the last phases and the linear map of a block
  | Gates Segment                     -- ^ the gates of a barrier

-- | Order the shares and phases of every block. The state is a basis of what
--   each QPU holds. Phases that the held shares cover are applied when that
--   frees an ancilla (else together with a later group, which saves CNOTs).
--   When no phase is covered, the next share is the missing part of the phase
--   that leaves the fewest live ancillas after everything it makes possible;
--   ties: the one that completes most phases.
order :: Layout -> [Step] -> [Action]
order lo steps = concat (snd (mapAccumL block (Pair [] []) (zip steps (demands lo steps))))
  where
    block held (Barrier seg, _) = (held, [Gates seg])
    block held (Block seg phases, dm) = go held (both (\s -> filter ((== s) . bpQpu) phases))
      where
        needOf p = need lo (bpQpu p) (bpParity p)
        covered shares = let missing = quotientBy shares in isZero . missing . needOf
        wanted s phs = dmKeep dm `at` s ++ map needOf phs

        go h left =
          let (a0, h0, l0, b0) = release Q0
              (a1, h1, l1, b1) = release Q1
              h' = Pair h0 h1
              (s, v) = bestShare h' (Pair b0 b1)
              (end, more) = go (put s (v : h' `at` s) h') (Pair l0 l1)
          in if null b0 && null b1
               then finish (a0 ++ a1) h' (Pair l0 l1)
               else (end, a0 ++ a1 ++ Send s v : more)
          where
            -- (actions, held, phases left, phases left that are not covered)
            release s =
              let hs              = h `at` s
                  (ready, blocked) = partition (covered hs) (left `at` s)
                  hs'             = meet hs (wanted s blocked)
              in if length hs' < length hs
                   then ([ Phases s ready | not (null ready) ] ++ [Keep s hs'], hs', blocked, blocked)
                   else ([], hs, left `at` s, blocked)

        bestShare h blocked = snd (minimumBy (comparing fst)
          [ (score s v, (s, v))
          | s <- [Q0, Q1]
          , v <- Set.toList (Set.fromList (map (quotientBy (h `at` s) . needOf) (blocked `at` s))) ])
          where
            score s v =
              let hs              = v : h `at` s
                  (ready, blocked') = partition (covered hs) (blocked `at` s)
              in ( length (meet hs (wanted s blocked')) + length (h `at` other s)
                 , negate (length ready) )

        finish acts h left =
          let new    = both (\s -> spanBasis (map (quotientBy (h `at` s)) (dmMust dm `at` s)))
              h'     = both (\s -> meet (afterLinear lo s seg (h `at` s ++ new `at` s)) (dmAfter dm `at` s))
          in ( h', acts ++ [ Send s v | s <- [Q0, Q1], v <- new `at` s ]
                     ++ [Linear seg left, Keep Q0 (h' `at` Q0), Keep Q1 (h' `at` Q1)] )

-- | (ebits, peak over both QPUs, peak per QPU). A 'Send' uses one ancilla on
--   each QPU: the receiver stays, the sender is freed at once.
costOf :: [Action] -> (Int, Int, Pair Int)
costOf = finish . foldl' step (Pair 0 0, 0, 0, Pair 0 0)
  where
    finish (_, e, p, q) = (e, p, q)
    step (h, e, p, q) act = case act of
      Send s _ ->
        let mine = h `at` s + 1
            his  = h `at` other s + 1
        in e `seq` p `seq` ( put s mine h, e + 1, max p (mine + his)
                           , put s (max mine (q `at` s)) (put (other s) (max his (q `at` other s)) q) )
      Keep s vs -> (put s (length vs) h, e, p, q)
      _         -> (h, e, p, q)

{-----------------------------------
 Gates
 -----------------------------------}

data Emit = Emit
  { emHeld :: Pair [Held]
  , emBusy :: Pair (Set.Set ID)  -- ^ ancilla names in use
  }

-- | Turn the ordering into gates. Ancillas are reused: QPU0 uses bellA0,
--   bellA1, ... and QPU1 bellB0, bellB1, ..., always the first free name, so
--   the number of names of a QPU is its peak.
emit :: Layout -> [Action] -> [Primitive]
emit lo = concat . snd . mapAccumL step (Emit (Pair [] []) (Pair Set.empty Set.empty))
  where
    ids       = loIds lo
    nw        = loWidth lo
    support v = [ q | (j, q) <- zip [0 :: Int ..] ids, v @. j ]
    freeName st s = head [ n | i <- [0 :: Int ..], let n = prefix s ++ show i, Set.notMember n (emBusy st `at` s) ]
    prefix Q0 = "bellA"
    prefix Q1 = "bellB"

    step st act = case act of
      Send s v ->
        let recv = freeName st s
            send = freeName st (other s)
        in ( st { emHeld = put s (emHeld st `at` s ++ [Held recv v]) (emHeld st)
                , emBusy = put s (Set.insert recv (emBusy st `at` s)) (emBusy st) }
           , catEntanglerMulti (support v) recv send ++ [Reset send] )
      Phases s phases -> (st, snd (local st s (unitsOf lo s) phases))
      Keep s vs       -> keep st s vs
      Linear seg phases ->
        let run s         = local st s (rowsOf lo s seg) (phases `at` s)
            carried s     = [ Held (hRecv h) (segToOut seg (lpDecode lp r))
                            | let lp = fst (run s), (h, r) <- zip (emHeld st `at` s) (lpAncRows lp) ]
            held          = both carried
            aff           = segAff seg
            bvec          = fromBits (reverse aff)
        in ( st { emHeld = held }
           , snd (run Q0) ++ snd (run Q1) ++ [ X q | (q, True) <- zip ids aff ]
             ++ [ X (hRecv h) | h <- held `at` Q0 ++ held `at` Q1, odd (popCount (hVec h * bvec)) ] )
      Gates seg ->
        let (st', gs) = mapAccumL gate st (segGates seg) in (st', concat gs)

    -- One Gray synthesis on a QPU: the phases, and 'rows' on its data wires.
    local st s rows phases =
      let held = emHeld st `at` s
          rest = loMask lo `at` other s
          lp   = localPlanFull nw (loWires lo `at` s) rest (map hVec held) rows
          side = LocalSide { lsWires   = [ ids !! j | j <- loWires lo `at` s ]
                           , lsGlobal  = loWires lo `at` s, lsOther = rest
                           , lsImports = map hVec held
                           , lsBells   = [ (hRecv h, hRecv h) | h <- held ] }
          -- moved phases can meet on one parity
          merged = Map.toList (Map.fromListWith (+) [ (bpParity p, bpAngle p) | p <- phases ])
      in (lp, synthLocalSide side lp merged)

    -- Section 3, step 3: no ancilla on a wire's own QPU depends on it when
    -- a gate changes it. On the other QPU 'demands' already took care of it.
    gate st g = let (st', cl) = mapAccumL clear st (changedWires ids g) in (st', concat cl ++ [g])
    clear st j =
      let s          = if (loMask lo `at` Q0) @. j then Q0 else Q1
          (cl, held) = clearWireLocal nw j (ids !! j) (emHeld st `at` s)
      in (st { emHeld = put s held (emHeld st) }, cl)

    -- Rotate the ancillas with local CNOTs until some of them span the space
    -- to keep, and disentangle the others.
    keep st s vs =
      let held   = emHeld st `at` s
          coords = spanCoordinates [ need lo s (hVec h) | h <- held ]
          target = spanBasis [ fromMaybe (error "AncillaSchedule: kept space is not held") (coords v) | v <- vs ]
          rowAt  = Map.fromList [ (p, c) | c <- target, Just p <- [lowestSetBit c] ]
          name j = hRecv (held !! j)
          cnots  = [ CNOT (name j) (name p) | (p, c) <- Map.toList rowAt
                                            , j <- [0 .. length held - 1], j /= p, c @. j ]
          kept   = [ h { hVec = combine nw c (map hVec held) }
                   | (p, h) <- zip [0 ..] held, Just c <- [Map.lookup p rowAt] ]
          freed  = [ h | (p, h) <- zip [0 ..] held, Map.notMember p rowAt ]
      in ( st { emHeld = put s kept (emHeld st)
              , emBusy = put s (foldr (Set.delete . hRecv) (emBusy st `at` s) freed) (emBusy st) }
         , cnots ++ concat [ catDisentanglerMulti (support (hVec h)) (hRecv h) ++ [Reset (hRecv h)] | h <- freed ] )

{-----------------------------------
 Main entry
 -----------------------------------}

-- | Schedule a pooled run for the split with QPU0 wires 'ids0'; Nothing for
--   'ScheduleOff'. Several variants are ordered (phases in their own block or
--   moved in their windows; linear parts whole or split) and the best one is
--   kept: fewest ebits, then lowest peak, then lowest peak on one QPU, then
--   fewest CNOTs. The first variant keeps every decision of the pooled run
--   and only changes the order, so the result never needs more ebits or more
--   ancillas than the pooled circuit (with the Section 3 barrier rule and no
--   'psMaxHeld' cap; a cap buys fewer ancillas with extra ebits).
scheduleTrace :: ScheduleMode -> [ID] -> [ID] -> PoolTrace -> Maybe Schedule
scheduleTrace mode ids ids0 trace = case mode of
  ScheduleOff    -> Nothing
  SchedulePinned -> Just (best (moves "" steps))
  ScheduleSplit  -> Just (best (moves "" steps ++ concat
                      [ moves (", linear parts split, " ++ name ++ " first") split
                      | (s, name) <- [(Q0, "QPU0"), (Q1, "QPU1")]
                      , let split = concatMap (splitBlock lo s) steps
                      , length split > length steps ]))
  where
    lo    = mkLayout ids ids0
    steps = toSteps trace
    moves suffix st = [ variant ("phases in their own block" ++ suffix) st
                      , variant ("phases moved early" ++ suffix) (movePhases lo DueHome st)
                      , variant ("phases moved late" ++ suffix) (movePhases lo DueLatest st) ]
    variant label st =
      let acts = order lo st
          (ebits, peak, perQpu) = costOf acts
      in Schedule { scActions = acts, scGates = emit lo acts, scEbits = ebits
                  , scPeak = peak, scPerQpu = perQpu, scLabel = label }
    best = minimumBy (comparing (\s -> ( scEbits s, scPeak s, max (scPerQpu s `at` Q0) (scPerQpu s `at` Q1)
                                       , length [ () | CNOT _ _ <- scGates s ] )))

-- | The ordering in the notation of Section 4, for example
--   "[x1] < x1+y1 < [x2] < x1+x2+y2 < free 1 < ...". [v] is a share that is
--   sent. Parities are over the wires at the start of the block.
showSchedule :: [ID] -> [Action] -> String
showSchedule ids = intercalate " < " . snd . foldl' step (Pair 0 0, [])
  where
    parity v = intercalate "+" [ q | (j, q) <- zip [0 :: Int ..] ids, v @. j ]
    step (h, out) act = case act of
      Send s v     -> (put s (h `at` s + 1) h, out ++ ["[" ++ parity v ++ "]"])
      Phases _ ps  -> (h, out ++ map (parity . bpParity) ps)
      Keep s vs    -> let freed = h `at` s - length vs
                      in (put s (length vs) h, out ++ [ "free " ++ show freed | freed > (0 :: Int) ])
      Linear _ ps  -> (h, out ++ map (parity . bpParity) (ps `at` Q0 ++ ps `at` Q1) ++ ["linear"])
      Gates seg    -> (h, out ++ map show (segGates seg))

{-Counting ancillas in a circuit-}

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