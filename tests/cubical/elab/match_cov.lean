prelude
import Cubical.Prelude

/-! Course-of-values structural recursion in cubical mode: recursive calls on any structural
subterm of the recursive argument. Primitive recursion still compiles straight to `T.rec`; otherwise
the recursor computes pairs of the value and a memo table (`brecOn` built from `T.rec` with `Prod`
and `PUnit`, without `Prop`). -/

open Cubical

universe u

def fib : Nat → Nat
  | .zero => .zero
  | .succ .zero => .succ .zero
  | .succ (.succ n) => Nat.add (fib (.succ n)) (fib n)

#reduce fib 10

-- two levels down
def half : Nat → Nat
  | .zero => .zero
  | .succ .zero => .zero
  | .succ (.succ n) => .succ (half n)

#reduce half 9
#print half

-- primitive recursion is unchanged (no memo table)
def double : Nat → Nat
  | .zero => .zero
  | .succ n => .succ (.succ (double n))

#print double

-- the recursive argument is the second one, the first varies
def addHalf : Nat → Nat → Nat
  | a, .zero => a
  | a, .succ .zero => .succ a
  | a, .succ (.succ n) => addHalf (.succ a) n

#reduce addHalf 1 7

inductive Tree (A : Type u) : Type u where
  | leaf : Tree A
  | node (l : Tree A) (a : A) (r : Tree A) : Tree A

-- recursion on grandchildren
def Tree.skip {A : Type u} : Tree A → Nat
  | .leaf => .zero
  | .node .leaf _ r => .succ (Tree.skip r)
  | .node (.node ll _ _) _ r => Nat.add (Tree.skip ll) (Tree.skip r)

#reduce Tree.skip (Tree.node (Tree.node Tree.leaf Bool.true Tree.leaf) Bool.false
  (Tree.node Tree.leaf Bool.true Tree.leaf))

inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

-- pairs of elements
def Vec.pairs {A : Type u} {n : Nat} : Vec A n → List (Prod A A)
  | .nil => .nil
  | .cons _ .nil => .nil
  | .cons a (.cons b v) => .cons (a, b) (Vec.pairs v)

#reduce Vec.pairs (Vec.cons Nat.zero (Vec.cons (Nat.succ Nat.zero) (Vec.cons (Nat.succ (Nat.succ Nat.zero)) Vec.nil)))

/-! Negative tests -/

-- not structural
def bad : Nat → Nat
  | .zero => .zero
  | .succ n => bad (.succ (.succ n))

-- Ackermann is not structural on one argument (it needs a lexicographic order)
def ack : Nat → Nat → Nat
  | .zero, n => .succ n
  | .succ m, .zero => ack m (.succ .zero)
  | .succ m, .succ n => ack m (ack (.succ m) n)

-- higher inductive types: only primitive recursion
inductive S1 : Type where
  | base : S1
  | loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]

inductive Tr : Type where
  | pt : Tr
  | wrap (t : Tr) : Tr
  | sq (i : I) : Tr [ i = 0 ↦ pt, i = 1 ↦ pt ]

def Tr.unwrap2 : Tr → Nat
  | .pt => .zero
  | .wrap .pt => .zero
  | .wrap (.wrap t) => .succ (Tr.unwrap2 t)
  | .wrap (.sq _) => .zero
  | .sq _ => .zero

-- primitive recursion on the same type is fine
def Tr.depth : Tr → Nat
  | .pt => .zero
  | .wrap t => .succ (Tr.depth t)
  | .sq _ => .zero
