module Feynman.Synthesis.Ranksynth.CatStateOptimizer
  ( fusePersistentCats
  , fusePersistentCatsSpan
  , CatSpan(..)
  , findCatSpans
  , parseCatEntangler
  , parseCatDisentangler
  , findMatchingCatClose
  , preservesZValue
  , sameCatResource
  , fusionRemoval
  , CatOpen(..)
  , CatClose(..)
  , findCatOpens
  , findCatCloses
  , parseCatClose
  , fuseCloseOpen
  , FusionEdit(..)
  ) where

import Feynman.Core (Primitive(..), ID, getArgs, isZBasisPhaseGate)

import Data.List (sortBy, find)
import Data.Ord (comparing)

import qualified Data.Map as Map
import Data.Set (Set)
import qualified Data.Set as Set

-- One cat-entangler/disentangler pair found in a circuit. The indices are
-- positions in the gate list; *End indices are exclusive.
data CatSpan = CatSpan
  { catOpenStart  :: Int
  , catOpenEnd    :: Int
  , catCloseStart :: Int
  , catCloseEnd   :: Int
  , catBell1      :: ID
  , catBell2      :: ID
  , catSources    :: [ID]
  } deriving (Show)

{- Span detection -}

parseCatEntangler :: [Primitive] -> Maybe (Int, ID, ID, [ID])
parseCatEntangler (H b1 : CNOT c b2 : rest)
  | c == b1 = collect 2 [] rest
  where
    collect k srcs (CNOT src t : xs)
      | t == b2 = collect (k + 1) (srcs ++ [src]) xs
    collect k srcs (Measure m : CNOT c' t' : _)
      | m == b2 && c' == b2 && t' == b1 && not (null srcs)
      = Just (k + 2, b1, b2, srcs)
    collect _ _ _ = Nothing
parseCatEntangler _ = Nothing

parseCatDisentangler :: ID -> Set ID -> [Primitive] -> Maybe Int
parseCatDisentangler b1 wanted (H b : Measure m : rest)
  | b == b1 && m == b1 = collect 2 Set.empty rest
  where
    collect k srcs (CZ b' src : xs)
      | b' == b1 = collect (k + 1) (Set.insert src srcs) xs
    collect k srcs _
      | srcs == wanted && not (Set.null srcs) = Just k
      | otherwise                            = Nothing
parseCatDisentangler _ _ _ = Nothing

findMatchingCatClose :: [Primitive] -> Int -> ID -> Set ID -> Maybe (Int, Int)
findMatchingCatClose circ start b1 srcs = go start (drop start circ)
  where
    go _ [] = Nothing
    go i xs =
      case parseCatDisentangler b1 srcs xs of
        Just len -> Just (i, i + len)
        Nothing  -> go (i + 1) (tail xs)

findCatSpans :: [Primitive] -> [CatSpan]
findCatSpans circ = go 0 circ
  where
    go _ [] = []
    go i xs =
      let rest = go (i + 1) (tail xs)
      in case parseCatEntangler xs of
           Nothing -> rest
           Just (openLen, b1, b2, srcs) ->
             case findMatchingCatClose circ (i + openLen) b1 (Set.fromList srcs) of
               Nothing -> rest
               Just (closeStart, closeEnd) ->
                 CatSpan i (i + openLen) closeStart closeEnd b1 b2 srcs : rest

-- True when a gate leaves the computational-basis value of q unchanged.
-- This is the invariant needed to keep a cat copy of q valid.
preservesZValue :: ID -> Primitive -> Bool
preservesZValue q g
  | q `notElem` getArgs g = True
  | isZBasisPhaseGate g   = True
  | otherwise =
      case g of
        CNOT c _ -> c == q      -- a CNOT does not change its control
        CZ _ _   -> True        -- diagonal in the computational basis
        _        -> False       -- H/X/reset/measure/target-CNOT/etc. are barriers

sameCatResource :: CatSpan -> CatSpan -> Bool
sameCatResource a b =
     catBell1 a == catBell1 b
  && catBell2 a == catBell2 b
  && Set.fromList (catSources a) == Set.fromList (catSources b)

-- Return indices that can be removed when two adjacent uses of the same cat
-- resource can be joined, together with one saved ebit.
fusionRemoval :: [Primitive] -> CatSpan -> CatSpan -> Maybe (Set Int)
fusionRemoval circ a b
  | not (sameCatResource a b) = Nothing
  | catCloseEnd a > catOpenStart b = Nothing
  | otherwise =
      let lo      = catCloseEnd a
          hi      = catOpenStart b
          middle  = zip [lo .. hi - 1] (take (hi - lo) (drop lo circ))
          b1      = catBell1 a
          b2      = catBell2 a
          srcs    = catSources a

          reset1  = [ i | (i, Reset q) <- middle, q == b1 ]
          reset2  = [ i | (i, Reset q) <- middle, q == b2 ]

          -- Bell qubits may only be idle or reset between the two uses.
          bellSafe (_, Reset q) | q == b1 || q == b2 = True
          bellSafe (_, g) = b1 `notElem` getArgs g && b2 `notElem` getArgs g

          -- All source values must remain valid while the cat state is kept.
          srcSafe (_, g) = all (\q -> preservesZValue q g) srcs

          closeIdx = Set.fromList [catCloseStart a .. catCloseEnd a - 1]
          openIdx  = Set.fromList [catOpenStart b  .. catOpenEnd b  - 1]
          resetIdx = Set.fromList (reset1 ++ reset2)
      in if length reset1 == 1 && length reset2 == 1
            && all bellSafe middle && all srcSafe middle
         then Just (Set.unions [closeIdx, resetIdx, openIdx])
         else Nothing

-- | A cat-entangler occurrence: [start, end) indices, Bell IDs, sources.
data CatOpen = CatOpen
  { coStart   :: Int
  , coEnd     :: Int
  , coBell1   :: ID
  , coBell2   :: ID
  , coSources :: Set ID
  } deriving (Show)

-- | A cat-disentangler occurrence: [start, end) indices, ancilla, Z-corrected wires.
data CatClose = CatClose
  { ccStart   :: Int
  , ccEnd     :: Int
  , ccBell    :: ID
  , ccTargets :: Set ID
  } deriving (Show)

-- | Parses @H b, Measure b, CZ b q1, CZ b q2, ...@ (at least one CZ).
parseCatClose :: [Primitive] -> Maybe (Int, ID, Set ID)
parseCatClose (H b : Measure m : rest)
  | b == m = collect 2 Set.empty rest
  where
    collect k ts (CZ b' q : xs)
      | b' == b = collect (k + 1) (Set.insert q ts) xs
    collect k ts _
      | Set.null ts = Nothing
      | otherwise   = Just (k, b, ts)
parseCatClose _ = Nothing

findCatOpens :: [Primitive] -> [CatOpen]
findCatOpens circ =
  [ CatOpen i (i + len) b1 b2 (Set.fromList srcs)
  | (i, xs) <- zip [0 ..] (suffixes circ)
  , Just (len, b1, b2, srcs) <- [parseCatEntangler xs] ]

findCatCloses :: [Primitive] -> [CatClose]
findCatCloses circ =
  [ CatClose i (i + len) b ts
  | (i, xs) <- zip [0 ..] (suffixes circ)
  , Just (len, b, ts) <- [parseCatClose xs] ]

suffixes :: [a] -> [[a]]
suffixes [] = []
suffixes xs@(_:rest) = xs : suffixes rest

-- | One fusion: gate indices to drop, and gates to insert before an index.
data FusionEdit = FusionEdit
  { feRemove :: Set Int
  , feInsert :: Map.Map Int [Primitive]
  } deriving (Show)

-- | Fuse a cat-disentangler with a later cat-entangler, if it is safe.
fuseCloseOpen :: [Primitive] -> CatClose -> CatOpen -> Maybe FusionEdit
fuseCloseOpen circ c o
  | coBell1 o /= b1                   = Nothing
  | coStart o < ccEnd c               = Nothing
  | coSources o /= ccTargets c        = Nothing
  | length resets /= 1                = Nothing
  | any touchesBellOtherwise middle   = Nothing
  | not (all sourcesSafe middle)      = Nothing
  | otherwise =
      Just FusionEdit
        { feRemove = Set.unions [ Set.fromList [ccStart c .. ccEnd c - 1]
                                , Set.fromList resets
                                , Set.fromList [coStart o .. coEnd o - 1] ]
        , feInsert = if odd flips then Map.singleton (coStart o) [X b1] else Map.empty }
  where
    b1     = ccBell c
    srcs   = ccTargets c
    lo     = ccEnd c
    hi     = coStart o
    middle = zip [lo .. hi - 1] (take (hi - lo) (drop lo circ))

    resets = [ i | (i, Reset q) <- middle, q == b1 ]
    touchesBellOtherwise (_, Reset q) | q == b1 = False
    touchesBellOtherwise (_, g) = b1 `elem` getArgs g

    -- X on a source only flips the cat value; it is compensated on b1.
    sourcesSafe (_, X q) | Set.member q srcs = True
    sourcesSafe (_, g) = all (\q -> preservesZValue q g) (Set.toList srcs)
    flips = length [ () | (_, X q) <- middle, Set.member q srcs ]

-- | Fuse every safe (cat-disentangler, next cat-entangler on the same
--   ancilla) pair. The Int result is the number of ebit initializations
--   removed. Each close is paired with the first open on its ancilla after
--   it; two fusions never touch the same gate (a second close on the same
--   ancilla in between would make the first one unsafe).
fusePersistentCats :: [Primitive] -> ([Primitive], Int)
fusePersistentCats circ =
  let opens    = findCatOpens circ                -- in increasing coStart order
      closes   = findCatCloses circ
      nextOpen c = find (\o -> coBell1 o == ccBell c && coStart o >= ccEnd c) opens
      edits    = [ e | c <- closes, Just o <- [nextOpen c], Just e <- [fuseCloseOpen circ c o] ]
      removeSet = Set.unions (map feRemove edits)
      inserts   = Map.unionsWith (++) (map feInsert edits)
      optimized = concat [ Map.findWithDefault [] i inserts ++
                           [ g | Set.notMember i removeSet ]
                         | (i, g) <- zip [0 ..] circ ]
  in (optimized, length edits)

-- | The original span-based fusion (used by the legacy strategies, so their
--   numbers match the old pipeline exactly). Fuses two uses of the same cat
--   resource when a cat's close corrects on the same wires as its own open
--   and the next open uses the same sources. 'fusePersistentCats' allows
--   every fusion this one does, and more.
fusePersistentCatsSpan :: [Primitive] -> ([Primitive], Int)
fusePersistentCatsSpan circ =
  let spans = findCatSpans circ
      key s = (catBell1 s, catBell2 s, Set.fromList (catSources s))
      grouped = Map.elems $ Map.fromListWith (++) [ (key s, [s]) | s <- spans ]
      ordered = map (sortBy (comparing catOpenStart)) grouped
      pairs   = concatMap (\xs -> zip xs (drop 1 xs)) ordered
      removals = [ r | (a,b) <- pairs, Just r <- [fusionRemoval circ a b] ]
      removeSet = Set.unions removals
      optimized = [ g | (i,g) <- zip [0..] circ, Set.notMember i removeSet ]
  in (optimized, length removals)