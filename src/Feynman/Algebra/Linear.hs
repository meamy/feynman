{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE BangPatterns #-}

module Feynman.Algebra.Linear where

import Feynman.Algebra.Matroid

import Data.List hiding (transpose)
--import Data.Tuple
import Control.Monad
import Control.Monad.Writer

import Data.Map (Map, (!))
import qualified Data.Map as Map

import Data.Set (Set)
import qualified Data.Set as Set

import Data.Coerce

import Data.Bits
import qualified Data.BitVector as BitVector

import Test.QuickCheck hiding ((.&.))

{- Finite products of GF(2), convenience type to redefine show & num -}
newtype F2Vec = F2Vec { getBV :: BitVector.BV } deriving (Eq, Ord, Bits)

bitVec :: Integral a => Int -> a -> F2Vec
bitVec n i = coerce $ BitVector.bitVec n i

bitI :: Int -> Int -> F2Vec
bitI n i = coerce $ BitVector.bitVec n (shift 1 i :: Integer)

ones :: Int -> F2Vec
ones = coerce $ BitVector.ones

(@.) :: Integral a => F2Vec -> a -> Bool
(@.) v i = coerce $ (BitVector.@.) (coerce v) i

(@@) :: Integral a => F2Vec -> (a, a) -> F2Vec
(@@) v (i, j) = coerce $ (BitVector.@@) (coerce v) (i, j)

zeroExtend :: Integral a => a -> F2Vec -> F2Vec
zeroExtend i v = coerce $ BitVector.zeroExtend i (coerce v)

width :: F2Vec -> Int
width = coerce BitVector.width

fromBits :: [Bool] -> F2Vec
fromBits = coerce BitVector.fromBits

toBits :: F2Vec -> [Bool]
toBits = coerce BitVector.toBits

append :: F2Vec -> F2Vec -> F2Vec
append = coerce BitVector.append

appends :: [F2Vec] -> F2Vec
appends = coerce BitVector.concat

lsb1 :: F2Vec -> Int
lsb1 = coerce BitVector.lsb1

mirror :: F2Vec -> F2Vec
mirror = coerce BitVector.reverse

{- Little-endian -}
instance Show F2Vec where
  show v = map (f . (v @.)) [0..width v - 1]
    where f b = if b then '1' else '0'

{- Num instance coinciding with the vector space GF(2)^n -}
instance Num F2Vec where
  (+)         = xor
  (*)         = (.&.)
  (-)         = xor
  negate      = id
  abs         = id
  signum      = id
  fromInteger = bitVec 32

instance Matroid F2Vec where
  independent s = (Set.size s) == (rank $ fromList $ Set.toList s)

allVecs :: Int -> [F2Vec]
allVecs n = map (bitVec n) [0..2^n-1]

wt :: F2Vec -> Int
wt = popCount

minWt :: F2Vec -> F2Vec -> F2Vec
minWt u v = if wt u < wt v then u else v

{- Matrices over GF(2) -}
data F2Mat = F2Mat {
  m :: Int,
  n :: Int,
  vals :: [F2Vec]
  } deriving (Eq)

instance Show F2Mat where
  show (F2Mat m n vals) = intercalate "\n" $ map show vals

{- Constructors -}
identity :: Int -> F2Mat
identity n = F2Mat n n $ map (\i -> shift (bitVec n 1) i) [0..n-1]

{- Conversions -}
resizeMat :: Int -> Int -> F2Mat -> F2Mat
resizeMat m' n' (F2Mat m n vals) = F2Mat m' n' vals'
  where vals' = (map f $ take m' vals) ++ (replicate (m'-m) $ bitVec n' 0)
        f     = if n' > n
                then zeroExtend (n'-n)
                else (flip (@@)) (n'-1, 0) 

toList :: F2Mat -> [F2Vec]
toList (F2Mat m n vals) = vals

fromList :: [F2Vec] -> F2Mat
fromList []   = F2Mat 0 0 []
fromList vecs@(x:xs) =
  if all ((n ==) . width) xs
    then F2Mat (length vecs) n vecs
    else error "Vectors have differing lengths"
  where n = width x

fromListSafe :: [F2Vec] -> F2Mat
fromListSafe xs = fromList (map go xs) where
  go bv = if width bv < n then zeroExtend (n - width bv) bv else bv
  n     = maximum $ map width xs

fromVec :: F2Vec -> F2Mat
fromVec x = F2Mat 1 n [x]
  where n = width x

-- Extract a sub-matrix
subMat :: F2Mat -> (Int, Int) -> (Int, Int) -> F2Mat
subMat (F2Mat _ _ vs) (r0,r1) (c0,c1) = 
   fromList [ v @@ (c1 - 1, c0) | v <- take (r1 - r0) (drop r0 vs) ]

stackMat :: F2Mat -> F2Mat -> F2Mat
stackMat (F2Mat m1 n vs1) (F2Mat m2 _ vs2) = F2Mat (m1+m2) n (vs1 ++ vs2)

findBasis :: [F2Vec] -> [F2Vec]
findBasis vecs
  | null vecs = []
  | otherwise = toList .removeZeroRows .rowReduce $ fromList vecs

{- Accessors -}
row :: F2Mat -> Int -> F2Vec
row (F2Mat m n vals) i
  | 0 <= i && i < m = vals !! i
  | otherwise       = error "Row index out of bounds"

index :: F2Mat -> Int -> Int -> Bool
index mat@(F2Mat m n vals) i j
  | 0 <= j && j < n = (row mat i) @. j
  | otherwise       = error "Column index out of bounds"

{- Linear algebra -}

{- Expensive (relatively speaking) -}
transpose :: F2Mat -> F2Mat
transpose (F2Mat m n vals) = F2Mat n m vals'
  where vals'    = map f [0..n-1]
        f j      = fromBits $ foldl' (g j) [] vals
        g j xs v = (v @. j):xs

{- If A is a set of vectors over B, coc A gives the change of coordinates matrix from A to B -}
coc :: [F2Vec] -> F2Mat
coc = transpose . fromList

{- Matrix multiplication -}
mult :: F2Mat -> F2Mat -> F2Mat
mult a@(F2Mat am an avals) b@(F2Mat bm bn bvals)
  | an /= bm  = error $ "Incompatible matrix dimensions:\n" ++ show a ++ "\n\n" ++ show b ++ "\n"
  | otherwise = F2Mat am bn $ map multRow avals
    where multRow v       = foldl' (f v) (bitVec bn 0) $ zip bvals [0..]
          f v sum (v', i) = if  v @. i then sum + v' else sum

{- Swap the arguments of mult. If A and B are stored column-major, multT A B = A * B -}
multT :: F2Mat -> F2Mat -> F2Mat
multT a b = mult b a

{- Right-multiply a row vector by a matrix -}
multRow :: F2Vec -> F2Mat -> F2Vec
multRow v = head . toList . mult (fromVec v)

{- Left-multiply a column vector by a matrix -}
multVec :: F2Mat -> F2Vec -> F2Vec
multVec m = head . toList . multT (transpose m) . fromVec

{- Matrix addition -}
add :: F2Mat -> F2Mat -> F2Mat
add a@(F2Mat am an avals) b@(F2Mat bm bn bvals)
  | am /= bm || an /= bn = error "Incompatible matrix dimensions"
  | otherwise = F2Mat am an $ zipWith (+) avals bvals

{- Row operations -}
data ROp = Exchange Int Int | Add Int Int deriving (Eq, Show)

removeZeroRows :: F2Mat -> F2Mat
removeZeroRows a@(F2Mat _ n vals) = 
  a { vals = filter (bitVec n 0 /=) vals }

swapRow :: Int -> Int -> F2Mat -> F2Mat
swapRow i j mat@(F2Mat m n vals)
  | i > j           = swapRow j i mat
  | 0 > i || j >= m = error "SwapRow indices out of bounds"
  | i == j          = mat
  | otherwise       =
    let (v1, v') = splitAt i vals
        (v2, v3) = splitAt (j-i) v'
    in
      mat { vals = v1 ++ (head v3):(tail v2) ++ (head v2):(tail v3) }

addRow :: Int -> Int -> F2Mat -> F2Mat
addRow i j mat@(F2Mat m n vals)
  | 0 <= i && 0 <= j && i < m && j < m =
    let (v1, v2) = splitAt j vals
        newV     = (head v2) + (vals !! i)
    in
      mat { vals = v1 ++ newV:(tail v2) }
  | otherwise                          = error "Add indices out of bounds"

applyROp :: ROp -> F2Mat -> F2Mat
applyROp (Exchange i j) = swapRow i j
applyROp (Add  i j) = addRow  i j
applyROps = foldl' (flip applyROp) 

transposeROp :: ROp -> ROp
transposeROp (Exchange i j) = Exchange j i
transposeROp (Add  i j) = Add  j i
transposeROps = foldl' (\acc rop -> (transposeROp rop):acc) []

moveAddsIn :: [ROp] -> [ROp]
moveAddsIn xs =
  let move sx []     = reverse sx
      move sx (x:xs) = case x of
        Exchange _ _ -> move (x:sx) xs
        Add  _ _ -> move (toLeft x sx) xs
      toLeft y [] = [y]
      toLeft y (x:xs) = case x of
        Exchange _ _ -> x:toLeft (apply x y) xs
        Add  _ _ -> y:x:xs
      apply (Exchange i j) (Add l k) =
        let sw x = if x == i then j else if x == j then i else x in
          Add (sw l) (sw k)
  in
    move [] xs

moveSwapsIn :: [ROp] -> [ROp]
moveSwapsIn xs =
  let move sx []     = reverse sx
      move sx (x:xs) = case x of
        Add  _ _ -> move (x:sx) xs
        Exchange _ _ -> move (toLeft x sx) xs
      toLeft y [] = [y]
      toLeft y (x:xs) = case x of
        Add  _ _ -> (apply y x):toLeft y xs
        Exchange _ _ -> y:x:xs
      apply (Exchange i j) (Add l k) =
        let sw x = if x == i then j else if x == j then i else x in
          Add (sw l) (sw k)
  in
    move [] xs

permute :: Int -> [ROp] -> Int
permute =
  let permuteROp i (Exchange j k)
        | i == j     = k
        | i == k     = j
      permuteROp i _ = i
  in
    foldl permuteROp 

{- Gaussian elimination methods -}
{-
toUpperEchelon :: F2Mat -> Writer F2Mat [ROp]
toUpperEchelon mat@(F2Mat m n vals) =
  let returnFirstNonzero i j mat
        | i >= m    = Nothing
        | otherwise =
          if index mat i j
          then Just i
          else returnFirstNonzero (i+1) j mat
      zeroAll i j mat =
        let zeroRow (mat, xs) i' =
              if i /= i' && index mat i' j
              then (\(m, p) -> (m, p:xs)) $ addRow mat i i'
              else (mat, xs)
        in
         foldl zeroRow (mat, []) [0..m-1]
      toUpper i j mat
        | (i >= m) || (j >= n) = return mat
        | otherwise =
          case returnFirstNonzero i j mat of
            Nothing -> toUpper i (j+1) mat
            Just i' -> return mat >>= zeroAll i' j >=> swapRow i i' >=> toUpper i+1 j+1
  in 
    toUpper mat 0 0
-}

{- Shortcut out the writer -}
rowReduce :: F2Mat -> F2Mat
rowReduce = fst . runWriter . toReducedEchelon

{- Avoids indexing -}
toEchelon, toReducedEchelon :: F2Mat -> Writer [ROp] F2Mat
toEchelon mat@(F2Mat m n vals) =
  let isOne j (v,_) = v @. j

      zeroAll j y []     = return []
      zeroAll j y (x:xs) =
        if (fst x) @. j
        then do
          tell [Add (snd y) (snd x)]
          xs' <- zeroAll j y xs
          return $ ((fst y) + (fst x), snd x):xs'
        else do
          xs' <- zeroAll j y xs
          return $ x:xs'

      toUpper j [] = return $ []
      toUpper j xs
        | j >= n    = return $ xs
        | otherwise = case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs
            ([], x:xs)   -> do
              xs' <- toUpper (j+1) =<< zeroAll j x xs
              return $ x:xs'
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- toUpper (j+1) =<< zeroAll j x' (xs ++ y':ys)
              return $ x':xs'
  in
    toUpper 0 (zip vals [0..]) >>= return . F2Mat m n . fst . unzip

toReducedEchelon mat@(F2Mat m n vals) =
  let isOne j (v,_) = v @. j

      zeroAll j y []     = return []
      zeroAll j y (x:xs) =
        if (fst x) @. j
        then do
          tell [Add (snd y) (snd x)]
          xs' <- zeroAll j y xs
          return $ ((fst y) + (fst x), snd x):xs'
        else do
          xs' <- zeroAll j y xs
          return $ x:xs'

      toUpper j sx [] = return $ reverse sx
      toUpper j sx xs
        | j >= n    = return $ (reverse sx) ++ xs
        | otherwise = case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) sx xs
            ([], x:xs)   -> do
              sx' <- zeroAll j x sx
              xs' <- zeroAll j x xs
              toUpper (j+1) (x:sx') xs'
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              sx' <- zeroAll j x' sx
              xs' <- zeroAll j x' (xs ++ y':ys)
              toUpper (j+1) (x':sx') xs'
  in
    toUpper 0 [] (zip vals [0..]) >>= return . F2Mat m n . fst . unzip

{- The Patel, Markov & Hayes elimination algorithm for minimizing row operations -}
toEchelonPMH :: Int -> F2Mat -> Writer [ROp] F2Mat
toEchelonPMH width mat@(F2Mat m n vals) =
  let isOne j (v,_) = v @. j

      removeDuplicates j (patterns, vals) v@(bv, r) =
        let subbv = bv @@ (min (j+width-1) (n-1), j) in
          if popCount subbv < 1 then return (patterns, v:vals) else
          case Map.lookup subbv patterns of
            Nothing              -> return (Map.insert subbv v patterns, v:vals)
            Just (bv', r') -> do
              tell [Add r' r]
              return (patterns, (bv + bv', r):vals)

      zeroAll j y []     = return []
      zeroAll j y (x:xs) =
        if (fst x) @. j
        then do
          tell [Add (snd y) (snd x)]
          xs' <- zeroAll j y xs
          return $ ((fst y) + (fst x), snd x):xs'
        else do
          xs' <- zeroAll j y xs
          return $ x:xs'

      toUpper j [] = return $ []
      toUpper j xs
        | j >= n             = return $ xs
        | j `mod` width == 0 = do
          (_, xsR) <- foldM (removeDuplicates j) (Map.empty, []) xs
          case break (isOne j) (reverse xsR) of
            (_, [])      -> toUpper (j+1) (reverse xsR)
            ([], x:xs)   -> do
              xs' <- toUpper (j+1) =<< zeroAll j x xs
              return $ x:xs'
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- toUpper (j+1) =<< zeroAll j x' (xs ++ y':ys)
              return $ x':xs'
        | otherwise =
          case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs
            ([], x:xs)   -> do
              xs' <- toUpper (j+1) =<< zeroAll j x xs
              return $ x:xs'
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- toUpper (j+1) =<< zeroAll j x' (xs ++ y':ys)
              return $ x':xs'
  in
    toUpper 0 (zip vals [0..]) >>= return . F2Mat m n . fst . unzip

{- An alternative row reduction which tries to efficiently sparsify the upper triangle -}
toEchelonA :: F2Mat -> Writer [ROp] F2Mat
toEchelonA mat@(F2Mat m n vals) =
  let isOne j (v,_) = v @. j

      backReduce j x xs =
        let iPop        = wt (fst x)
            f y         = iPop - wt (fst x + fst y)
            g n v y     =
              let r = f y in
                case v of
                  Nothing       -> if r >= n  then Just (r, y) else Nothing
                  Just (r', y') -> if r >= r' then Just (r, y) else Just (r', y')
            maxCutoff n = foldl' (g n) Nothing
        in
          case maxCutoff 2 xs of
            Nothing     -> return x
            Just (_, y) -> do
              tell [Add (snd y) (snd x)]
              backReduce j (fst x + fst y, snd x) xs

      zeroAll j y []     = return []
      zeroAll j y (x:xs) =
        if (fst x) @. j
        then do
          tell [Add (snd y) (snd x)]
          xs' <- zeroAll j y xs
          return $ ((fst y) + (fst x), snd x):xs'
        else do
          xs' <- zeroAll j y xs
          return $ x:xs'

      toUpper j [] = return $ []
      toUpper j xs
        | j >= n    = return $ xs
        | otherwise = case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs
            ([], x:xs)   -> do
              xs' <- zeroAll j x xs
              x'  <- backReduce j x xs'
              toUpper (j+1) xs' >>= return . (x':)
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- zeroAll j x' (xs ++ y':ys)
              x'' <- backReduce j x' xs'
              toUpper (j+1) xs' >>= return . (x'':)
  in
    toUpper 0 (zip vals [0..]) >>= return . F2Mat m n . fst . unzip

{- PMH+A -}
toEchelonPMHA :: Int -> F2Mat -> Writer [ROp] F2Mat
toEchelonPMHA width mat@(F2Mat m n vals) =
  let isOne j (v,_) = v @. j

      removeDuplicates j (patterns, vals) v@(bv, r) =
        let subbv = bv @@ (min (j+width-1) (n-1), j) in
          if popCount subbv < 1 then return (patterns, v:vals) else
          case Map.lookup subbv patterns of
            Nothing              -> return (Map.insert subbv v patterns, v:vals)
            Just (bv', r') -> do
              tell [Add r' r]
              return (patterns, (bv + bv', r):vals)

      backReduce j x xs =
        let iPop        = wt (fst x)
            f y         = iPop - wt (fst x + fst y)
            g n v y     =
              let r = f y in
                case v of
                  Nothing       -> if r >= n  then Just (r, y) else Nothing
                  Just (r', y') -> if r >= r' then Just (r, y) else Just (r', y')
            maxCutoff n = foldl' (g n) Nothing
        in
          case maxCutoff 2 xs of
            Nothing     -> return x
            Just (_, y) -> do
              tell [Add (snd y) (snd x)]
              backReduce j (fst x + fst y, snd x) xs

      zeroAll j y []     = return []
      zeroAll j y (x:xs) =
        if (fst x) @. j
        then do
          tell [Add (snd y) (snd x)]
          xs' <- zeroAll j y xs
          return $ ((fst y) + (fst x), snd x):xs'
        else do
          xs' <- zeroAll j y xs
          return $ x:xs'

      toUpper j [] = return $ []
      toUpper j xs
        | j >= n             = return $ xs
        | j `mod` width == 0 = do
          (_, xsR) <- foldM (removeDuplicates j) (Map.empty, []) xs
          case break (isOne j) (reverse xsR) of
            (_, [])      -> toUpper (j+1) (reverse xsR)
            ([], x:xs)   -> do
              xs' <- zeroAll j x xs
              x'  <- backReduce j x xs'
              toUpper (j+1) xs' >>= return . (x':)
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- zeroAll j x' (xs ++ y':ys)
              x'' <- backReduce j x' xs'
              toUpper (j+1) xs' >>= return . (x'':)
        | otherwise =
          case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs
            ([], x:xs)   -> do
              xs' <- zeroAll j x xs
              x'  <- backReduce j x xs'
              toUpper (j+1) xs' >>= return . (x':)
            (x:xs, y:ys) -> do
              let x' = (fst y, snd x)
              let y' = (fst x, snd y)
              tell [Exchange (snd x) (snd y)]
              xs' <- zeroAll j x' (xs ++ y':ys)
              x'' <- backReduce j x' xs'
              toUpper (j+1) xs' >>= return . (x'':)
  in
    toUpper 0 (zip vals [0..]) >>= return . F2Mat m n . fst . unzip

toReducedEchelonSqr :: F2Mat -> Writer [ROp] F2Mat
toReducedEchelonSqr mat = censor transposeROps . toEchelon . transpose =<< toEchelon mat

toReducedEchelonPMH :: F2Mat -> Writer [ROp] F2Mat
toReducedEchelonPMH mat
  | n mat < 2 = toReducedEchelonSqr mat
  | otherwise =
    let width = (ceiling . (/ 2) . logBase 2.0 . fromIntegral) $ n mat in
      censor transposeROps . (toEchelonPMH width) . transpose =<< (toEchelonPMH width) mat

toReducedEchelonA :: F2Mat -> Writer [ROp] F2Mat
toReducedEchelonA mat = censor transposeROps . toEchelon . transpose =<< toEchelonA mat

toReducedEchelonPMHA :: F2Mat -> Writer [ROp] F2Mat
toReducedEchelonPMHA mat
  | n mat < 2 = toReducedEchelonA mat
  | otherwise =
    let width = (ceiling . (/ 2) . logBase 2.0 . fromIntegral) $ n mat in
      censor transposeROps . (toEchelonPMH width) . transpose =<< toEchelonPMHA width mat

{- Reduces a single vector modulo a matrix -}
reduceVector :: F2Mat -> F2Vec -> F2Vec
reduceVector mat@(F2Mat m n vals) vec = go 0 vals vec where
  go _ []     vec = vec
  go i (x:xs) vec
    | i == n     = vec
    | not (x@.i) = go (i+1) (x:xs) vec
    | otherwise  = go (i+1) xs $ if vec@.i then x + vec else vec

rank :: F2Mat -> Int
rank mat =
  let (echelon, _) = runWriter $ toEchelon mat in
    foldr (\v tot -> if popCount v > 0 then tot + 1 else tot) 0 $ vals echelon

fullRank :: F2Mat -> Bool
fullRank mat = m mat == n mat && rank mat == m mat

columnReduceDry :: F2Mat -> Writer [ROp] Int
columnReduceDry mat@(F2Mat m n vals) =
  let isOne v imap j = v @. (imap ! j)

      swapVals i j imap = Map.insert i (imap ! j) $ Map.insert j (imap ! i) imap

      toLeft j imap [] = return j
      toLeft j imap (x:xs) 
        | j >= n    = return j
        | otherwise = case break (isOne x imap) [j..n-1] of
            (_, [])   -> toLeft j imap xs
            ([], _)   -> toLeft (j+1) imap xs
            (_, j':_) -> do
              tell [Exchange j j']
              toLeft (j+1) (swapVals j j' imap) xs
  in
    toLeft 0 (Map.fromList $ zip [0..n-1] [0..]) vals

pseudoinverseT, pseudoinverse :: F2Mat -> F2Mat
pseudoinverseT mat@(F2Mat m n vals) =
  let (mat', rops) = runWriter $ toReducedEchelon mat
      (rank, cops) = runWriter $ columnReduceDry mat'
      partialInv   = applyROps (resizeMat n m $ identity rank) $ transposeROps cops
  in
    applyROps (transpose partialInv) $ transposeROps rops

pseudoinverse = transpose . pseudoinverseT

increaseRank :: F2Mat -> F2Mat
increaseRank mat@(F2Mat m n vals) = 
  let isOne j v = v @. j

      zeroAll j y []     = []
      zeroAll j y (x:xs) =
        let xs' = zeroAll j y xs in
          if x @. j
          then (y + x):xs'
          else x:xs'

      toUpper j xs
        | j >= n    =
          let mat'@(F2Mat _ _ vals') = resizeMat m (n+1) mat
              vec  = shift (bitVec (n+1) 1) j
          in
            mat' { vals = vals' ++ [vec] }
        | otherwise = case break (isOne j) xs of
            (_, [])      -> mat { vals = vals ++ [shift (bitVec n 1) j] }
            ([], x:xs)   -> toUpper (j+1) (zeroAll j x xs)
            (x:xs, y:ys) -> toUpper (j+1) (zeroAll j y (xs ++ x:ys))
  in
    toUpper 0 vals

increaseRankN :: F2Mat -> Int -> F2Mat
increaseRankN mat@(F2Mat m n vals) r = 
  let isOne j v = v @. j

      zeroAll j y []     = []
      zeroAll j y (x:xs) =
        let xs' = zeroAll j y xs in
          if x @. j
          then (y + x):xs'
          else x:xs'

      toUpper j xs r vecs
        | r == 0    = mat { vals = vals ++ reverse vecs }
        | j >= n    =
          let mat'@(F2Mat _ _ vals') = resizeMat m (n+r) mat
              vecs' = [shift (bitVec (n+r) 1) i | i <- [n..n+r-1]]
          in
            mat' { vals = vals' ++ reverse vecs ++ vecs' }
        | otherwise = case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs (r-1) $ (shift (bitVec n 1) j):vecs
            ([], x:xs)   -> toUpper (j+1) (zeroAll j x xs) r vecs
            (x:xs, y:ys) -> toUpper (j+1) (zeroAll j y (xs ++ x:ys)) r vecs
  in
    toUpper 0 vals r []

increaseRankInd :: F2Mat -> F2Mat
increaseRankInd mat@(F2Mat m n vals) = 
  let isOne j v = v @. j

      zeroAll j y []     = []
      zeroAll j y (x:xs) =
        let xs' = zeroAll j y xs in
          if x @. j
          then (y + x):xs'
          else x:xs'

      toUpper j xs sx
        | j >= n    =
          let mat'@(F2Mat _ _ vals') = resizeMat m (n+1) mat
              vec  = shift (bitVec (n+1) 1) j
          in
            mat' { vals = vals' ++ [vec] }
        | otherwise = case break (isOne j) xs of
            (_, [])      ->
              if any (isOne j) sx
              then toUpper (j+1) xs sx
              else 
                let vec = shift (bitVec n 1) j in
                  mat { vals = vals ++ [vec] }
            ([], x:xs)   -> toUpper (j+1) (zeroAll j x xs) (x:sx)
            (x:xs, y:ys) -> toUpper (j+1) (zeroAll j y (xs ++ x:ys)) (y:sx)
  in
    toUpper 0 vals []

fillColumnRank :: F2Mat -> F2Mat
fillColumnRank mat@(F2Mat m n vals) = 
  let isOne j v = v @. j

      zeroAll j y []     = []
      zeroAll j y (x:xs) =
        let xs' = zeroAll j y xs in
          if x @. j
          then (y + x):xs'
          else x:xs'

      toUpper j xs vecs
        | j >= n    = mat { vals = vals ++ reverse vecs }
        | otherwise = case break (isOne j) xs of
            (_, [])      -> toUpper (j+1) xs $ (shift (bitVec n 1) j):vecs
            ([], x:xs)   -> toUpper (j+1) (zeroAll j x xs) vecs
            (x:xs, y:ys) -> toUpper (j+1) (zeroAll j y (xs ++ x:ys)) vecs
  in
    toUpper 0 vals []

-- Fills the first matrix with as many linearly independent rows of the second as possible
fillFrom :: F2Mat -> F2Mat -> F2Mat
fillFrom mat@(F2Mat m n vals) fill = 
  let (F2Mat _ _ fillVals) = fst . runWriter . toEchelon $ fill
      isOne j v = v @. j

      findVec j j' xs
        | j < j'    = Nothing
        | otherwise = case break (isOne j') xs of
            (_, [])    -> findVec j (j'+1) xs
            ([], x:xs) -> if j == j' then Just x else findVec j (j'+1) xs
            _          -> error "Fill matrix wasn't in echelon form"

      zeroAll j y []     = []
      zeroAll j y (x:xs) =
        let xs' = zeroAll j y xs in
          if x @. j
          then (y + x):xs'
          else x:xs'

      toUpper j xs vecs
        | j >= n    = mat { vals = vals ++ reverse vecs }
        | otherwise = case break (isOne j) xs of
            (_, [])      -> case findVec j 0 fillVals of
              Nothing -> toUpper (j+1) xs vecs
              Just v  -> toUpper (j+1) xs $ v:vecs
            ([], x:xs)   -> toUpper (j+1) (zeroAll j x xs) vecs
            (x:xs, y:ys) -> toUpper (j+1) (zeroAll j y (xs ++ x:ys)) vecs
  in
    toUpper 0 vals []

{- Transformation matrices -}

-- General form, but seems to fail sometimes when b is linearly dependent
transformMat :: F2Mat -> F2Mat -> F2Mat
transformMat a b = mult b $ pseudoinverse a 

-- Works when a and b span the same space
transformMatStrict :: F2Mat -> F2Mat -> F2Mat
transformMatStrict a b =
  let (_, aops) = runWriter $ toReducedEchelon a
      (_, bops) = runWriter $ toReducedEchelon b
  in
    applyROps (identity $ m a) $ aops ++ reverse bops

{- Solving linear systems -}

-- Note: Solvers are optimized for partial evaluation
solver, solverT, solverReduced :: F2Mat -> F2Mat
solver         = pseudoinverse
solverT        = pseudoinverseT
solverReduced  = removeZeroRows . pseudoinverse
solverTReduced = removeZeroRows . pseudoinverseT

allSolutions :: F2Mat -> F2Vec -> Set F2Vec
allSolutions a =
  let !ag = pseudoinverse a in \b ->
    let x        = multVec ag b
        ker      = add (identity $ n a) (mult ag a)
        genSol w = x + (multVec ker w)
    in
      if b == multVec a x
        then foldr (\w -> Set.insert $ genSol w) Set.empty $ allVecs $ n a
        else Set.empty
      
existsSolutions :: F2Mat -> F2Vec -> Bool
existsSolutions a =
  let !aag = mult a $ pseudoinverse a in \b ->
    b == (multVec aag b)

oneSolution :: F2Mat -> F2Vec -> Maybe F2Vec
oneSolution a =
  let !ag = pseudoinverse a in \b ->
    let x = multVec ag b in 
      if b == multVec a x then Just x else Nothing

minSolution :: F2Mat -> F2Vec -> Maybe F2Vec
minSolution a =
  let !ag = pseudoinverse a in \b ->
    let x        = multVec ag b
        ker      = add (identity $ n a) (mult ag a)
        genSol w = x + (multVec ker w)
    in
      if b == multVec a x
        then foldM (\min w -> Just $ minWt min $ genSol w) x $ allVecs $ n a
        else Nothing

{- Some shortcuts for sets of vectors -}
inLinearSpan :: [F2Vec] -> F2Vec -> Bool
inLinearSpan a =
  let !aT   = fromList a
      !agT  = pseudoinverse aT
      !aagT = mult agT aT
  in
    \b -> b == multRow b aagT

findDependent :: [F2Vec] -> Maybe Int
findDependent a =
  let (mat, rops) = runWriter . toEchelon . fromList $ a
      f (i, row)  = if bitVec 0 (n mat) == row
                       then Just $ permute i (reverse rops)
                       else Nothing
  in
    msum $ map f (zip [0..] (vals mat))

addIndependent :: [F2Vec] -> (Int, [F2Vec])
addIndependent a =
  let (F2Mat m n vals) = increaseRankInd $ fromList a in
    (n, vals)

sameSpace :: [F2Vec] -> [F2Vec] -> Bool
sameSpace a b =
  let solveA = inLinearSpan a
      solveB = inLinearSpan b
  in
    all solveA b && all solveB a

{- Testing -}
rowRange = (10, 100)
colRange = (10, 100)

instance Arbitrary F2Mat where
  arbitrary = do
    m <- choose rowRange
    n <- choose colRange
    let genRow = (vector n) >>= return . fromBits
    vals <- sequence $ replicate m genRow
    return $ F2Mat m n vals

arbitraryFixedN, arbitraryFixedM :: Int -> Gen F2Mat
arbitraryFixedN n = do
  m <- choose rowRange
  let genRow = (vector n) >>= return . fromBits
  vals <- sequence $ replicate m genRow
  return $ F2Mat m n vals
arbitraryFixedM m = do
  n <- choose colRange
  let genRow = (vector n) >>= return . fromBits
  vals <- sequence $ replicate m genRow
  return $ F2Mat m n vals

arbitraryFixed :: Int -> Int -> Gen F2Mat
arbitraryFixed m n = do
  let genRow = (vector n) >>= return . fromBits
  vals <- sequence $ replicate m genRow
  return $ F2Mat m n vals

-- Generate a matrix whose rowspace is a subspace of it's argument's
arbitrarySubspace :: F2Mat -> Gen F2Mat
arbitrarySubspace a =
  liftM (multT a) $ arbitraryFixed (m a) (m a)

{- Properties of unary operators -}
invol, idemp :: Eq a => (a -> a) -> (a -> Bool)

invol f = \a -> a == (f $ f a)
idemp f = \a -> (f a) == (f $ f a)

{- Properties of binary operators -}
lid, rid   :: Eq a => (a -> a -> a) -> a -> (a -> Bool)
linv, rinv :: Eq a => (a -> a -> a) -> a -> (a -> a) -> (a -> Bool)
assoc      :: Eq a => (a -> a -> a) -> (a -> a -> a -> Bool)
commut     :: Eq a => (a -> a -> a) -> (a -> a -> Bool)

lid    f i = \a -> f i a == a
rid    f i = \a -> f a i == a
linv   f i inv = \a -> f (inv a) a == i
rinv   f i inv = \a -> f a (inv a) == i
assoc  f = \a b c -> f a (f b c) == f (f a b) c
commut f = \a b   -> f a b == f b a

{- Matrix properties -}
isSquare, isInvertible :: F2Mat -> Bool

isSquare mat = m mat == n mat
isInvertible mat = isSquare mat && rank mat == m mat

prop_TransposeInvolutive = invol transpose
prop_ToEchelonIdempotent = idemp (fst . runWriter . toEchelon)
prop_ToReducedEchelonIdempotent = idemp (fst . runWriter . toReducedEchelon)
prop_MultAssociative = do
  a <- arbitrary
  b <- arbitraryFixedM $ n a
  c <- arbitraryFixedM $ n b
  return $ assoc mult a b c
prop_PseudoinverseCorrect = \m -> m == mult (mult m $ pseudoinverse m) m
prop_TransformMatCorrect = do
  a <- arbitrary
  b <- arbitrarySubspace a
  return $ mult (transformMat a b) a == b

prop_MatroidPartition = do
  a <- arbitrary
  let vecs = filter (\bv -> popCount bv /= 0) $ vals a
  return $ (Set.fromList vecs) == (foldr Set.union Set.empty $ partitionAll vecs)
prop_MatroidCorrect = do
  a <- arbitrary
  let vecs = filter (\bv -> popCount bv /= 0) $ vals a
  return $ all independent $ partitionAll vecs

{-Toumas helpers-}
projectParities :: [F2Vec] -> F2Vec -> [F2Vec]
projectParities parities mask = map (* mask) parities

rewriteParities :: [F2Vec] -> F2Vec -> F2Vec -> ([(F2Vec, F2Vec)], F2Mat)
rewriteParities s localMask remoteMask =
  let localParts              = projectParities s localMask
      projMat                 = fromList (projectParities s remoteMask)
      (cMat, fMat)            = rankFactorization projMat
      basisCombinations       =  if m cMat == 0
                                then replicate (length s ) (fromBits [])
                                else toList cMat

  in  if length localParts /= length basisCombinations
      then error "rewriteParities: s and cMat row count mismatch"
      else (zip localParts basisCombinations, fMat)

importedBasis :: [F2Vec] -> F2Vec -> F2Vec -> [F2Vec]
importedBasis s localMask remoteMask
  | null s    = []
  | otherwise = toList (snd (rewriteParities s localMask remoteMask))

rankFactorization :: F2Mat -> (F2Mat, F2Mat)
rankFactorization a
  | m a > n a = let (f, c) = rankFactorization (transpose a)
                in  (transpose c, transpose f)
  | otherwise =
      -- MUST use toReducedEchelon so that A = C * F mathematically holds.
      let ref       = fst . runWriter . toReducedEchelon $ a
          pivots    = findPivots ref
          aT        = transpose a
          cT        = fromList [ row aT p | p <- pivots ] -- pivot COLUMNS of original
          f         = fromList [ row ref i | i <- [0 .. length pivots - 1] ]
      in  (transpose cT, f)   -- C is m×r, F is r×n

-- Find the column index of each pivot in row echelon form
findPivots :: F2Mat -> [Int]
findPivots mat = go 0 0
  where
    go i j | i >= m mat || j >= n mat = []
           | row mat i @. j            = j : go (i+1) (j+1)
           | otherwise                 = go i (j+1)

blockLduFact :: F2Mat -> Int -> (F2Mat, F2Mat, F2Mat)
blockLduFact mat n =
  let sz   = m mat
      m'   = sz - n
      a    = subMat mat (0, n)  (0, n)   -- top-left     n×n
      b    = subMat mat (0, n)  (n, sz)  -- top-right    n×m'
      c    = subMat mat (n, sz) (0, n)   -- bottom-left  m'×n
      d    = subMat mat (n, sz) (n, sz)  -- bottom-right m'×m'
      ainv = pseudoinverse a             -- n×n (true inverse since a is invertible)
      -- Schur complement of a in mat:
      schur = add d (mult (mult c ainv) b)  -- m'×m'  (subtraction = addition in GF(2))
      -- Block-assemble L, D, U:
      idn  = identity n
      idm  = identity m'
      zero_nm = F2Mat n  m' (replicate n  (bitVec m' 0))
      zero_mn = F2Mat m' n  (replicate m' (bitVec n  0))
      l    = stackMat (    idn `hcat` zero_nm   )
                      (mult c ainv `hcat` idm   )
      d'   = stackMat (    a       `hcat` zero_nm)
                      (   zero_mn  `hcat` schur  )
      u    = stackMat (    idn     `hcat` mult ainv b)
                      (   zero_mn  `hcat` idm        )
  in  (l, d', u)

-- Horizontal concatenation helper (same number of rows)
hcat :: F2Mat -> F2Mat -> F2Mat
hcat a b = transpose $ stackMat (transpose a) (transpose b)

makeUlInv :: F2Mat -> Int -> (F2Mat, F2Mat)
makeUlInv a n
  | rank (subMat a (0, n) (0, n)) == n = (identity (m a), a)
  | otherwise =
      let sz    = m a
          -- Column echelon of the left half: rows are [0..sz), cols are [0..n)
          -- Transposing gives us a matrix whose row echelon reveals pivot *rows* of A
          leftHalf = subMat a (0, sz) (0, n)
          ref      = fst . runWriter . toEchelon . transpose $ leftHalf
          -- pivots are column indices of ref = row indices of leftHalf = row indices of A
          pivots   = findPivots ref
          -- which of those pivot rows are in the upper block vs lower block
          upperPivots  = filter (<  n) pivots
          lowerPivots  = filter (>= n) pivots
          -- upper rows that are NOT pivots (need to be fixed)
          upperNonPivs = filter (`notElem` upperPivots) [0..n-1]
          -- pair each deficient upper row with a lower pivot row to borrow from
          pairs        = zip upperNonPivs lowerPivots
          applyPair (u, r) (i, j) = (addRow j i u, addRow j i r)
          (u, r)       = foldl' applyPair (identity sz, a) pairs
      in  (u, r)

blockUlduFact :: F2Mat -> Int -> (F2Mat, F2Mat, F2Mat, F2Mat)
blockUlduFact a n =
  let (u, r)    = makeUlInv a n
      (l, d, u2) = blockLduFact r n
  in  (u, l, d, u2)

-- Two linear matroids over the same bit strings: one over the low half
-- of each vector, one over the high half.
r1, r2 :: Int -> Set F2Vec -> Int
r1 n s = rank . fromList . map (@@ (n-1, 0))     $ Set.toList s
r2 n s = rank . fromList . map (@@ (2*n-1, n))   $ Set.toList s

indep1, indep2 :: Int -> Set F2Vec -> Bool
indep1 n s = Set.size s == r1 n s
indep2 n s = Set.size s == r2 n s

prop_MatroidIntersectionValid = do
  a <- arbitraryFixedN 8
  let vecs   = filter (\bv -> popCount bv /= 0) $ vals a
      ground = Set.fromList vecs
      (y, _, _) = matroidIntersection ground (indep1 4) (indep2 4)
  return $ indep1 4 y && indep2 4 y

-- The A/B certificate should exactly account for |Y| (the min-max theorem)
-- prop_MatroidIntersectionMaximal = do
--   a <- arbitraryFixedN 8
--   let vecs   = filter (\bv -> popCount bv /= 0) $ vals a
--       ground = Set.fromList vecs
--       (y, sa, sb) = matroidIntersection ground (indep1 4) (indep2 4)
--   return $ Set.size y == r1 4 sa + r2 4 sb
--          && Set.union sa sb == ground
--          && Set.null (Set.intersection sa sb)

prop_MatroidIntersectionMaximal = do
  a <- arbitraryFixedN 8
  let vecs   = filter (\bv -> popCount bv /= 0) $ vals a
      ground = Set.fromList vecs
      (y, sa, sb) = matroidIntersection ground (indep1 4) (indep2 4)
  return $ Set.size y == r1 4 sb + r2 4 sa
         && Set.union sa sb == ground
         && Set.null (Set.intersection sa sb)
         
-- Self-intersection sanity check: M intersected with itself is just M
prop_MatroidIntersectionSelf = do
  a <- arbitrary
  let vecs   = filter (\bv -> popCount bv /= 0) $ vals a
      ground = Set.fromList vecs
      (y, _, _) = matroidIntersection ground independent independent
  return $ Set.size y == rank (fromList vecs)

-- | Index of the lowest set bit, if any.
lowestSetBit :: F2Vec -> Maybe Int
lowestSetBit v = find (v @.) [0 .. width v - 1]

-- | A fully reduced basis with combination tags. Each entry (p, v, t) has
--   bit p set in v, every other entry's vector is 0 at bit p, and v is the
--   sum of the input vectors selected by the tag t.
type TaggedBasis = [(Int, F2Vec, F2Vec)]

-- | Reduce (v, tag) against a tagged basis. Order-independent because the
--   basis is fully reduced.
reduceTagged :: TaggedBasis -> (F2Vec, F2Vec) -> (F2Vec, F2Vec)
reduceTagged basis vt = foldl' step vt basis
  where step (u, c) (p, b, s) = if u @. p then (u + b, c + s) else (u, c)

-- | Builds a tagged, fully reduced basis of the span of the given vectors
--   (dependent vectors are dropped).
taggedBasis :: [F2Vec] -> TaggedBasis
taggedBasis vs = foldl' insert [] (zip vs [bitI k i | i <- [0 .. k - 1]])
  where
    k = length vs
    insert acc vt =
      let (v', t') = reduceTagged acc vt in
        case lowestSetBit v' of
          Nothing -> acc
          Just p  -> (p, v', t') : [ if b @. p then (q, b + v', s + t') else (q, b, s)
                                   | (q, b, s) <- acc ]

-- | Rank of a list of vectors.
spanRank :: [F2Vec] -> Int
spanRank = length . taggedBasis

-- | A reduced basis of the span, ordered by pivot.
spanBasis :: [F2Vec] -> [F2Vec]
spanBasis = map snd . sortOn fst . map (\(p, v, _) -> (p, v)) . taggedBasis

-- | Coefficients of a vector in terms of the given vectors:
--   @spanCoordinates vs v == Just c@ iff @sum [vs!!i | c@.i] == v@.
--   Partially apply it to reuse the elimination.
spanCoordinates :: [F2Vec] -> F2Vec -> Maybe F2Vec
spanCoordinates vs = \v ->
  let (r, c) = reduceTagged basis (v, bitVec k 0) in
    if popCount r == 0 then Just c else Nothing
  where k     = length vs
        basis = taggedBasis vs

-- | Canonical representative of v in the quotient space F2^n / span(ws).
--   The contraction of the linear matroid by ws is the linear matroid of
--   these representatives. Partially apply it to reuse the elimination.
quotientBy :: [F2Vec] -> F2Vec -> F2Vec
quotientBy ws = \v -> fst (reduceTagged basis (v, bitVec 0 0))
  where basis = [ (p, b, bitVec 0 0) | (p, b, _) <- taggedBasis ws ]

-- | Masks of the two QPUs when the first n0 of n wires are on QPU0.
qpuMasks :: Int -> Int -> (F2Vec, F2Vec)
qpuMasks n n0 = ( fromBits (reverse [ i <  n0 | i <- [0 .. n - 1] ])
                , fromBits (reverse [ i >= n0 | i <- [0 .. n - 1] ]) )

-- | Rows of a matrix belonging to QPU0 / QPU1 (row i belongs to wire i).
splitRowsByMask :: F2Vec -> F2Mat -> ([F2Vec], [F2Vec])
splitRowsByMask mask0 a = ( [ r | (i, r) <- rs, mask0 @. i ]
                          , [ r | (i, r) <- rs, not (mask0 @. i) ] )
  where rs = zip [0 :: Int ..] (toList a)

-- | The plan for one chunk under a fixed qubit split.
data GeneralizedSplit = GeneralizedSplit
  { gsOnQpu0  :: [Bool]     -- ^ per input parity: implemented on QPU0?
  , gsImport0 :: [F2Vec]    -- ^ basis shared QPU1 -> QPU0 (supported on QPU1 wires)
  , gsImport1 :: [F2Vec]    -- ^ basis shared QPU0 -> QPU1 (supported on QPU0 wires)
  , gsLinear  :: (Int, Int) -- ^ (rank A12, rank A21): the cost of A alone
  , gsCommon  :: Int        -- ^ |Y| = min tau0(E) + tau1(S - E): the extra cost of the phases
  } deriving (Show)

-- | Ebits of the plan: one cat-entangler per imported basis vector.
--   Equals rank A12 + rank A21 + gsCommon.
gsCost :: GeneralizedSplit -> Int
gsCost g = length (gsImport0 g) + length (gsImport1 g)

-- | Optimal split of the phase parities given the rows of A on each QPU
--   (rows0 = [A11 A12], rows1 = [A21 A22]), using matroid intersection on
--   the contracted matroids M[pi_1]/A12 (cost on QPU0) and M[pi_0]/A21
--   (cost on QPU1).
generalizedRankSplit :: F2Vec -> F2Vec -> [F2Vec] -> [F2Vec] -> [F2Vec] -> GeneralizedSplit
generalizedRankSplit mask0 mask1 rows0 rows1 parities =
  GeneralizedSplit { gsOnQpu0  = onQpu0
                   , gsImport0 = imp0
                   , gsImport1 = imp1
                   , gsLinear  = (spanRank a12, spanRank a21)
                   , gsCommon  = Set.size common }
  where
    a12 = map (* mask1) rows0
    a21 = map (* mask0) rows1
    q0  = quotientBy a12
    q1  = quotientBy a21

    -- Work over indices so equal projections stay distinct (parallel) elements.
    idx = zip [0 :: Int ..] parities
    m0  = Map.fromList [ (i, q0 (p * mask1)) | (i, p) <- idx ]  -- M[pi_1]/A12
    m1  = Map.fromList [ (i, q1 (p * mask0)) | (i, p) <- idx ]  -- M[pi_0]/A21
    indepIn m s = let vs = map (m Map.!) (Set.toList s) in spanRank vs == length vs

    (common, side0, _) = minSumPartition (Map.keysSet m0) (indepIn m0) (indepIn m1)

    onQpu0 = [ Set.member i side0 | (i, _) <- idx ]
    imp0   = spanBasis (a12 ++ [ p * mask1 | (p, True)  <- zip parities onQpu0 ])
    imp1   = spanBasis (a21 ++ [ p * mask0 | (p, False) <- zip parities onQpu0 ])

-- | 'generalizedRankSplit' with the rows taken from the chunk's matrix.
generalizedRankSplitMat :: F2Vec -> F2Vec -> F2Mat -> [F2Vec] -> GeneralizedSplit
generalizedRankSplitMat mask0 mask1 a = generalizedRankSplit mask0 mask1 rows0 rows1
  where (rows0, rows1) = splitRowsByMask mask0 a

-- | Ebits needed for the linear part alone: rank A12 + rank A21 (optimal).
generalizedLinearCost :: F2Vec -> F2Vec -> F2Mat -> Int
generalizedLinearCost mask0 mask1 a =
  let (rows0, rows1) = splitRowsByMask mask0 a in
    spanRank (map (* mask1) rows0) + spanRank (map (* mask0) rows1)

-- | Given linearly independent rows of width w, returns unit vectors that
--   complete them to an invertible w x w matrix: e_j for every column j that
--   is not a pivot of the reduced basis. Pivots are taken at the lowest set
--   bit, so low columns (the data wires in a local register) are used as
--   pivots first and high columns (ancillas) tend to keep e_j.
completeToInvertible :: Int -> [F2Vec] -> [F2Vec]
completeToInvertible w rows
  | length tb /= length rows = error "completeToInvertible: rows are linearly dependent"
  | otherwise                = [ bitI w j | j <- [0 .. w - 1], Set.notMember j pivots ]
  where tb     = taggedBasis rows
        pivots = Set.fromList [ p | (p, _, _) <- tb ]

{- Properties for generalized rank synthesis -}

-- Small random vectors / matrices of a fixed width
arbitraryVecs :: Int -> Int -> Gen [F2Vec]
arbitraryVecs k w = replicateM k (fromBits <$> vector w)

arbitraryInvertible :: Int -> Gen F2Mat
arbitraryInvertible n = arbitraryFixed n n `suchThat` isInvertible

prop_SpanCoordinatesCorrect = do
  w  <- choose (1, 12)
  k  <- choose (0, 10)
  vs <- arbitraryVecs k w
  cs <- vector k
  let v = foldl' (+) (bitVec w 0) [ x | (x, True) <- zip vs cs ]
  return $ case spanCoordinates vs v of
    Nothing -> False
    Just c  -> foldl' (+) (bitVec w 0) [ x | (i, x) <- zip [0 ..] vs, c @. (i :: Int) ] == v

prop_SpanRankAgrees = do
  w  <- choose (1, 12)
  k  <- choose (1, 12)
  vs <- arbitraryVecs k w
  return $ spanRank vs == rank (fromList vs)

prop_QuotientIsContraction = do
  -- r_{M/T}(E) = r(E u T) - r(T) equals the rank of the quotient images
  w  <- choose (1, 10)
  ts <- choose (0, 5) >>= \k -> arbitraryVecs k w
  es <- choose (0, 6) >>= \k -> arbitraryVecs k w
  let q = quotientBy ts
  return $ spanRank (map q es) == spanRank (es ++ ts) - spanRank ts

-- The split's cost is exact (= rank A12 + rank A21 + |Y|) and optimal over
-- every assignment of phases to QPUs (brute force).
prop_GeneralizedSplitOptimal = do
  n  <- choose (2, 8)
  n0 <- choose (1, n - 1)
  a  <- arbitraryInvertible n
  k  <- choose (0, 7)
  ps <- arbitraryVecs k n
  let (mask0, mask1)  = qpuMasks n n0
      (rows0, rows1)  = splitRowsByMask mask0 a
      g               = generalizedRankSplit mask0 mask1 rows0 rows1 ps
      costOf asg      = spanRank (map (* mask1) (rows0 ++ [ p | (p, True)  <- zip ps asg ]))
                      + spanRank (map (* mask0) (rows1 ++ [ p | (p, False) <- zip ps asg ]))
      best            = minimum [ costOf asg | asg <- replicateM k [False, True] ]
      (l12, l21)      = gsLinear g
  return $ gsCost g == costOf (gsOnQpu0 g)
        && gsCost g == l12 + l21 + gsCommon g
        && gsCost g == best

prop_CompletionInvertible = do
  w    <- choose (1, 10)
  a    <- arbitraryInvertible w
  r    <- choose (0, w)
  let rows = take r (toList a)
  return $ isInvertible (fromList (rows ++ completeToInvertible w rows))

tests :: () -> IO ()
tests _ = do
  quickCheck $ prop_TransposeInvolutive
  quickCheck $ prop_ToEchelonIdempotent
  quickCheck $ prop_ToReducedEchelonIdempotent
  quickCheck $ prop_MultAssociative
  quickCheck $ prop_PseudoinverseCorrect
  quickCheck $ prop_TransformMatCorrect
  quickCheck $ prop_MatroidCorrect
  quickCheck $ prop_MatroidIntersectionValid
  quickCheck $ prop_MatroidIntersectionMaximal
  quickCheck $ prop_MatroidIntersectionSelf
  quickCheck $ prop_SpanCoordinatesCorrect
  quickCheck $ prop_SpanRankAgrees
  quickCheck $ prop_QuotientIsContraction
  quickCheck $ prop_GeneralizedSplitOptimal
  quickCheck $ prop_CompletionInvertible