/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.SetTruncation

/-!
# Set quotients

`SetQuot A R`, written `A / R` in agda/cubical (`Cubical.HITs.SetQuotients`): the quotient of `A` by
a relation `R`, truncated to a set. Maps out of it are maps out of `A` respecting `R`, into a set;
properties are proved by elimination into propositions.
-/

universe u v w

namespace Cubical

inductive SetQuot (A : Type u) (R : A → A → Type v) : Type (max u v) where
  | mk (a : A) : SetQuot A R
  | eq (a b : A) (r : R a b) : mk a ≡ mk b
  | squash (x y : SetQuot A R) (p q : x ≡ y) : p ≡ q

namespace SetQuot

variable {A : Type u} {R : A → A → Type v}

/-- The set quotient is a set. -/
def isSetSetQuot : (x y : SetQuot A R) → (p q : x ≡ y) → p ≡ q :=
  fun x y p q => fun i => fun j => squash x y p q i j

/-- Related elements are identified. -/
def eqP {a b : A} (r : R a b) : (mk a : SetQuot A R) ≡ mk b := fun i => eq a b r i

/-- The universal property: lift a map that respects the relation to a set. -/
def rec' {B : Type w} (hB : (x y : B) → (p q : x ≡ y) → p ≡ q) (f : A → B)
    (hf : (a b : A) → R a b → f a ≡ f b) : SetQuot A R → B
  | .mk a => f a
  | .eq a b r i => hf a b r i
  | .squash x y p q i j =>
    hB (rec' hB f hf x) (rec' hB f hf y) (fun k => rec' hB f hf (p k)) (fun k => rec' hB f hf (q k)) i j

/-- Elimination into a family of propositions. -/
def elimProp {P : SetQuot A R → Type w} (hP : (x : SetQuot A R) → (a b : P x) → a ≡ b)
    (f : (a : A) → P (mk a)) : (x : SetQuot A R) → P x
  | .mk a => f a
  | .eq a b r i => propPathP (B := fun j => P (eq a b r j)) (fun j => hP (eq a b r j)) (f a) (f b) i
  | .squash x y p q i j =>
    propSquareP (B := fun i j => P (squash x y p q i j)) (fun i j => hP (squash x y p q i j))
      (r := fun _ => elimProp hP f x) (s := fun _ => elimProp hP f y)
      (fun k => elimProp hP f (p k)) (fun k => elimProp hP f (q k)) i j

/-- Every element of the quotient merely has a representative. -/
def surjMk : (x : SetQuot A R) → PropTrunc (Sigma (fun (a : A) => mk a ≡ x)) :=
  elimProp (fun _ => PropTrunc.isPropPropTrunc) (fun a => .inc (Sigma.mk a (refl (mk a))))

end SetQuot

end Cubical
