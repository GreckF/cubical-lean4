prelude
import Cubical.Prelude

/-! Pattern matching on an inductive family whose index is a constructor pattern (`Fin (succ n)`,
`Vec A (succ n)`) with a goal that depends on the scrutinee: the index case analysis of the motive
is generalised over the scrutinee, so that it has the refined type in each case. -/

open Cubical

universe u

inductive Fin : Nat → Type where
  | zero {n : Nat} : Fin (.succ n)
  | succ {n : Nat} (i : Fin n) : Fin (.succ n)

def Fin.toOption {n : Nat} : Fin (.succ n) → Option (Fin n)
  | .zero => .none
  | .succ i => .some i

def Fin.fromOption {n : Nat} : Option (Fin n) → Fin (.succ n)
  | .none => .zero
  | .some i => .succ i

def Fin.fromOption_toOption {n : Nat} : (i : Fin (.succ n)) → fromOption (toOption i) ≡ i
  | .zero => refl _
  | .succ _ => refl _

-- the index variable `n` and the scrutinee are both refined
def Fin.decEqBool : {n : Nat} → Fin n → Fin n → Bool
  | _, .zero, .zero => .true
  | _, .succ i, .succ j => decEqBool i j
  | _, _, _ => .false

inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

def Vec.head {A : Type u} {n : Nat} : Vec A (.succ n) → A
  | .cons a _ => a

def Vec.tail {A : Type u} {n : Nat} : Vec A (.succ n) → Vec A n
  | .cons _ v => v

-- eta for non-empty vectors
def Vec.eta {A : Type u} {n : Nat} : (v : Vec A (.succ n)) → Vec.cons (head v) (tail v) ≡ v
  | .cons _ _ => refl _

#reduce Fin.fromOption_toOption (Fin.succ (Fin.zero (n := 2)))
#reduce Vec.eta (Vec.cons Nat.zero Vec.nil)
