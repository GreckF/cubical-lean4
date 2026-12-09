prelude
import Cubical.Prelude

/-! Pattern matching on inductive families whose indices are not constructor patterns over
distinct variables: the remaining index equations are paths, solved by the unifier (deletion,
solution by transport, injectivity and conflict by `noConfusion`). -/

open Cubical

universe u

inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

namespace Vec
variable {A : Type u}

-- `n.add m` is stuck: both cases are possible, the equations stay unused hypotheses
def isNil {n m : Nat} : Vec A (Nat.add n m) → Bool
  | .nil => .true
  | .cons _ _ => .false

#reduce isNil (n := Nat.succ Nat.zero) (m := Nat.zero) (cons Bool.true nil)

-- solution `k := n.add m` for the length of the tail: not needed by `head`, which computes on
-- constructors without transport
def head {n m : Nat} : Vec A (Nat.succ (Nat.add n m)) → A
  | .cons a _ => a

#print head
#reduce fun (a : A) (v : Vec A (Nat.add Nat.zero Nat.zero)) => head (n := Nat.zero) (m := Nat.zero) (cons a v)
#reduce fun (r s : I) (p : I → Nat) (v : Vec A (Nat.succ (p r))) =>
  head (n := p s) (m := 0) (transpX (fun i => Nat.succ (p i)) r s v)

-- `tail` needs the solution: the tail is transported along the equation
def tail {n m : Nat} : Vec A (Nat.succ (Nat.add n m)) → Vec A (Nat.add n m)
  | .cons _ v => v

-- without regularity, the transport does not vanish on reflexivity
#reduce tail (n := Nat.succ Nat.zero) (m := Nat.zero) (cons Bool.true (cons Bool.false nil))

end Vec

-- non-linear index patterns: the second occurrence of `a` is an equation (deleted)
inductive Diag : Nat → Nat → Type where
  | mk (n : Nat) : Diag (Nat.succ n) (Nat.succ n)

def Diag.pred {a : Nat} : Diag a a → Nat
  | .mk n => n

#reduce Diag.pred (Diag.mk Nat.zero)

inductive Id {A : Type u} (a : A) : A → Type u where
  | refl : Id a a

-- the index `f y` is not a pattern: solution `x := f y` for the variable `x`
def Id.flip {A B : Type u} (f : A → B) (x : B) (y : A) : Id x (f y) → f y ≡ x
  | .refl => Cubical.refl x

#reduce fun {A B : Type} (f : A → B) (y : A) => Id.flip f (f y) y Id.refl

-- indices in an inductive family (`Vec Bool 1`): injectivity (`Vec.noConfusion`), then solution
def Id.consInj {a b : Bool} : Id (Vec.cons a Vec.nil) (Vec.cons b Vec.nil) → a ≡ b
  | .refl => Cubical.refl a

inductive Fin : Nat → Type where
  | zero {n : Nat} : Fin (.succ n)
  | succ {n : Nat} (i : Fin n) : Fin (.succ n)

-- `Fin 2` is an inductive family, so its elements are unified by `Fin.noConfusion`
def Fin.zero_ne_one : Id (Fin.zero (n := 1)) (Fin.succ Fin.zero) → Empty := fun h => nomatch h

def Fin.idInj {n : Nat} {i j : Fin n} : Id (Fin.succ i) (Fin.succ j) → Bool
  | .refl => .true

/-! Higher inductive index types: no `noConfusion` -/

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

inductive OverSusp : Susp Bool → Type where
  | atNorth : OverSusp .north

-- deletion needs no `noConfusion`
def OverSusp.get : OverSusp .north → Bool
  | .atNorth => .true

-- `north ≡ south` holds (`merid`), so `OverSusp south` is not known to be empty
def OverSusp.southEmpty : OverSusp .south → Empty := fun x => nomatch x
