/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Sum
import Cubical.Data.Unit

/-!
# Optional values (agda/cubical: `Maybe`)

`Option` is defined in the prelude. Here: functoriality, disjointness and injectivity, the
characterisation of paths (encode–decode), `Option A ≃ Unit ⊎ A`, sets and discreteness.
-/

open Cubical

universe u v

namespace Option
variable {A : Type u} {B : Type v}

def map (f : A → B) : Option A → Option B
  | .none => .none
  | .some a => .some (f a)

def bind : Option A → (A → Option B) → Option B
  | .none, _ => .none
  | .some a, f => f a

def getD : Option A → A → A
  | .none, d => d
  | .some a, _ => a

def isSome : Option A → Bool
  | .none => .false
  | .some _ => .true

/-- Eliminator into a non-dependent type. -/
def elim {C : Type v} (n : C) (s : A → C) : Option A → C
  | .none => n
  | .some a => s a

def map_id : (x : Option A) → map (fun a => a) x ≡ x
  | .none => refl _
  | .some _ => refl _

def map_comp {C : Type v} (f : A → B) (g : B → C) : (x : Option A) → map g (map f x) ≡ map (fun a => g (f a)) x
  | .none => refl _
  | .some _ => refl _

def some_inj {a b : A} (h : Option.some a ≡ Option.some b) : a ≡ b := Option.some.inj h

def none_ne_some {a : A} (h : Option.none ≡ Option.some a) : Empty := Option.noConfusion h PUnit.unit

def some_ne_none {a : A} (h : Option.some a ≡ Option.none) : Empty := Option.noConfusion h PUnit.unit

/-! ## Paths -/

/-- The code of paths in `Option A`. -/
def Cover : Option A → Option A → Type u
  | .none, .none => PUnit
  | .none, .some _ => ULift Empty
  | .some _, .none => ULift Empty
  | .some a, .some b => a ≡ b

def coverRefl : (x : Option A) → Cover x x
  | .none => PUnit.unit
  | .some a => refl a

def encode (x y : Option A) (p : x ≡ y) : Cover x y := subst (Cover x) p (coverRefl x)

def decode : (x y : Option A) → Cover x y → x ≡ y
  | .none, .none, _ => refl _
  | .none, .some _, c => Empty.elim c.down
  | .some _, .none, c => Empty.elim c.down
  | .some _, .some _, c => ap Option.some c

def decodeRefl : (x : Option A) → decode x x (coverRefl x) ≡ refl x
  | .none => refl _
  | .some _ => refl _

def decodeEncode (x y : Option A) (p : x ≡ y) : decode x y (encode x y p) ≡ p :=
  J (fun y p => decode x y (encode x y p) ≡ p)
    (trans (ap (decode x x) (substRefl (Cover x) (coverRefl x))) (decodeRefl x)) p

def encodeDecode : (x y : Option A) → (c : Cover x y) → encode x y (decode x y c) ≡ c
  | .none, .none, _ => substRefl (Cover (A := A) .none) (coverRefl .none)
  | .none, .some _, c => Empty.elim c.down
  | .some _, .none, c => Empty.elim c.down
  | .some a, .some _, c =>
    J (fun _ q => encode (.some a) (.some _) (ap Option.some q) ≡ q)
      (substRefl (Cover (.some a)) (coverRefl (.some a))) c

/-- Paths in `Option A` are given by the code. -/
def pathIso (x y : Option A) : Iso (x ≡ y) (Cover x y) :=
  Iso.mk (encode x y) (decode x y) (encodeDecode x y) (decodeEncode x y)

/-- `Option A ≃ Unit ⊎ A`. -/
def sumIso : Iso (Option A) (Sum Unit A) :=
  Iso.mk (elim (.inl PUnit.unit) Sum.inr) (Sum.elim (fun _ => .none) Option.some)
    (fun
      | .inl _ => refl _
      | .inr _ => refl _)
    (fun
      | .none => refl _
      | .some _ => refl _)

end Option

namespace Cubical

/-- `Option` of a set is a set. -/
def isSetOption {A : Type u} (h : isSet A) : isSet (Option A) := fun x y =>
  isPropRetract (Option.encode x y) (Option.decode x y) (Option.decodeEncode x y) (coverIsProp x y)
where
  coverIsProp : (x y : Option A) → isProp (Option.Cover x y)
    | .none, .none, _, _ => refl _
    | .none, .some _, c, _ => Empty.elim c.down
    | .some _, .none, c, _ => Empty.elim c.down
    | .some a, .some b, c, d => h a b c d

/-- Decidable equality of `Option A`. -/
def discreteOption {A : Type u} (d : Discrete A) : Discrete (Option A)
  | .none, .none => .yes (refl _)
  | .none, .some _ => .no Option.none_ne_some
  | .some _, .none => .no Option.some_ne_none
  | .some a, .some b => Dec.map (ap Option.some) Option.some_inj (d a b)

end Cubical
