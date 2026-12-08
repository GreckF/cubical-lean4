prelude
import Cubical.Prelude

/-! Negative tests for cubical pattern matching: boundary mismatches (naming the clause and the
face), missing and redundant cases, unsupported recursion and index unification. -/

open Cubical

universe u

inductive S1 : Type where
  | base : S1
  | loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

-- the clause for `loop i` does not agree with the clause for `base` at `i = 0`
def bad1 : S1 → Bool
  | .base => .true
  | .loop i => .false

-- the mismatch is found inside a nested split of the `merid` case
def bad2 : Susp Bool → Susp Bool
  | .north => .north
  | .south => .south
  | .merid .true i => .merid .false i
  | .merid .false _ => .north

def bad3 : Susp Bool → Bool
  | .north => .true
  | .south => .false
  | .merid .true _ => .true
  | .merid .false _ => .false

-- missing case
def missing : S1 → Bool
  | .base => .true

-- redundant case
def redundant : Bool → Bool
  | .true => .true
  | _ => .false
  | .false => .true

-- not structurally recursive
def notStructural : Nat → Nat
  | .zero => .zero
  | .succ (.succ k) => notStructural k
  | .succ .zero => .zero

-- the recursive `match` must be the body of the definition
def notBody (n : Nat) : Nat := Nat.succ (match n with
  | .zero => .zero
  | .succ k => notBody k)

inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

-- indices that are not constructor patterns over distinct variables
def badIndex {A : Type u} (n : Nat) (v : Vec A (Nat.add n n)) : Bool := match v with
  | .nil => .true
  | .cons _ _ => .false

-- missing case of an inductive family (the `cons` case is not impossible)
def missingCons {A : Type u} : Vec A n → Bool
  | .nil => .true

-- a constructor of a different type
def wrongCtor : Bool → Bool
  | .zero => .true
  | _ => .false

-- results in `SSet` are not supported
def toI : Bool → I
  | .true => i0
  | .false => i1
