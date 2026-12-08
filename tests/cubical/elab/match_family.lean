prelude
import Cubical.Prelude

/-! Pattern matching on inductive families in cubical mode: indices are unified in the motive
(constructor patterns over distinct variables: injectivity, conflicts and solutions are definitional),
so the functions compute on constructors; on `T.transpX` and `T.hcom` they compute by the recursor. -/

open Cubical

universe u v

inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

namespace Vec
variable {A : Type u} {B : Type v}

-- the `nil` case is impossible (index conflict) and needs no clause
def head : Vec A (.succ n) → A
  | .cons a _ => a

#print head
#reduce fun (a : A) (v : Vec A 3) => head (cons a v)

def tail : Vec A (.succ n) → Vec A n
  | .cons _ v => v

#reduce fun (a b : A) => tail (cons a (cons b nil))

def map (f : A → B) : Vec A n → Vec B n
  | .nil => .nil
  | .cons a v => .cons (f a) (map f v)

#print map
#reduce map Bool.not (cons Bool.true (cons Bool.false nil))

def append : Vec A n → Vec A m → Vec A (Nat.add m n)
  | .nil, w => w
  | .cons a v, w => .cons a (append v w)

#reduce append (cons Bool.true nil) (cons Bool.false nil)

-- the second vector is refined by the first split (its index becomes `zero` / `succ n`)
def zip : Vec A n → Vec B n → Vec (Prod A B) n
  | .nil, .nil => .nil
  | .cons a v, .cons b w => .cons (a, b) (zip v w)

#reduce zip (cons Bool.true nil) (cons Nat.zero nil)

-- computation on the formal operations, by the recursor
#reduce fun {A : Type} (p : I → Nat) (r s : I) (v : Vec A (Nat.succ (p r))) =>
  head (transpX (fun i => Nat.succ (p i)) r s v)
#reduce fun {A : Type} (n : Nat) (r s : I) (u : I → Partial (F.eq r i0) (Vec A (Nat.succ n)))
    (cap : Sub (Vec A (Nat.succ n)) (F.eq r i0) (u r)) => head (Vec.hcom r s u cap)

end Vec

inductive Fin : Nat → Type where
  | zero {n : Nat} : Fin (.succ n)
  | succ {n : Nat} (i : Fin n) : Fin (.succ n)

def Fin.toNat : Fin n → Nat
  | .zero => .zero
  | .succ i => .succ (Fin.toNat i)

#reduce Fin.toNat (Fin.succ (Fin.succ (Fin.zero (n := 4))))

-- `Fin 0` is empty
def Fin.elim0 {A : Type u} : Fin 0 → A := fun x => nomatch x

-- the `nil` case is eliminated because `Fin zero` is empty
def Vec.get {A : Type u} : Vec A n → Fin n → A
  | .cons a _, .zero => a
  | .cons _ v, .succ i => Vec.get v i

#reduce Vec.get (Vec.cons Nat.zero (Vec.cons (Nat.succ Nat.zero) Vec.nil)) (Fin.succ Fin.zero)

-- an identity-type-like family
inductive Id {A : Type u} (a : A) : A → Type u where
  | refl : Id a a

def Id.sym {A : Type u} {a b : A} : Id a b → Id b a
  | .refl => .refl

def Id.trans {A : Type u} {a b c : A} : Id a b → Id b c → Id a c
  | .refl, q => q

def Id.toPath {A : Type u} {a b : A} : Id a b → a ≡ b
  | .refl => Cubical.refl a

def Id.subst {A : Type u} (P : A → Type v) {a b : A} : Id a b → P a → P b
  | .refl, x => x

#reduce fun {A : Type} (a : A) => Id.sym (Id.refl (a := a))
#reduce fun {A : Type} (P : A → Type) (a : A) (x : P a) => Id.subst P Id.refl x
