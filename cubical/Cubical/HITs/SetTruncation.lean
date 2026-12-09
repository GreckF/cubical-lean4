/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.PropositionalTruncation

/-!
# Set truncation

`SetTrunc A`, written `∥A∥₂` in agda/cubical (`Cubical.HITs.SetTruncation`): the free set on `A`,
with the two-dimensional recursive constructor `squash₂ : (x y : SetTrunc A) (p q : x ≡ y) → p ≡ q`.
-/

universe u v

namespace Cubical

/-- A square in a family of propositions with any given boundary (agda/cubical `isProp→SquareP`;
the base point is transported from the corner, Cartesian style, without connections). -/
def propSquareP {B : I → I → Type v} (hB : (i j : I) → (x y : B i j) → x ≡ y)
    {a : B i0 i0} {b : B i0 i1} {c : B i1 i0} {d : B i1 i1}
    (r : PathP (fun i => B i i0) a c) (s : PathP (fun i => B i i1) b d)
    (t : PathP (fun j => B i0 j) a b) (w : PathP (fun j => B i1 j) c d) :
    PathP (fun i => PathP (fun j => B i j) (r i) (s i)) t w :=
  fun i => fun j =>
    hcom (A := B i j) i0 i1
      (fun k => [i = 0 ↦ hB i j (corner i j) (coe (fun j' => B i j') j j (t j)) k,
                 i = 1 ↦ hB i j (corner i j) (coe (fun j' => B i j') j j (w j)) k,
                 j = 0 ↦ hB i j (corner i j) (coe (fun i' => B i' j) i i (r i)) k,
                 j = 1 ↦ hB i j (corner i j) (coe (fun i' => B i' j) i i (s i)) k])
      (inS (corner i j))
where
  /-- `a`, transported to `B i j`. -/
  corner (i j : I) : B i j := coe (fun j' => B i j') i0 j (coe (fun i' => B i' i0) i0 i a)

inductive SetTrunc (A : Type u) : Type u where
  | inc (a : A) : SetTrunc A
  | squash₂ (x y : SetTrunc A) (p q : x ≡ y) : p ≡ q

namespace SetTrunc

variable {A : Type u}

/-- The set truncation is a set. -/
def isSetSetTrunc : (x y : SetTrunc A) → (p q : x ≡ y) → p ≡ q :=
  fun x y p q => fun i => fun j => squash₂ x y p q i j

/-- Recursion into a set. -/
def rec' {B : Type v} (hB : (x y : B) → (p q : x ≡ y) → p ≡ q) (f : A → B) : SetTrunc A → B
  | .inc a => f a
  | .squash₂ x y p q i j =>
    hB (rec' hB f x) (rec' hB f y) (fun k => rec' hB f (p k)) (fun k => rec' hB f (q k)) i j

/-- Elimination into a family of propositions. -/
def elimProp {P : SetTrunc A → Type v} (hP : (x : SetTrunc A) → (a b : P x) → a ≡ b)
    (f : (a : A) → P (inc a)) : (x : SetTrunc A) → P x
  | .inc a => f a
  | .squash₂ x y p q i j =>
    propSquareP (B := fun i j => P (squash₂ x y p q i j)) (fun i j => hP (squash₂ x y p q i j))
      (r := fun _ => elimProp hP f x) (s := fun _ => elimProp hP f y)
      (fun k => elimProp hP f (p k)) (fun k => elimProp hP f (q k)) i j

/-- Functoriality. -/
def map {B : Type v} (f : A → B) : SetTrunc A → SetTrunc B
  | .inc a => .inc (f a)
  | .squash₂ x y p q i j =>
    .squash₂ (map f x) (map f y) (fun k => map f (p k)) (fun k => map f (q k)) i j

/-- The set truncation maps onto the propositional truncation. -/
def toPropTrunc : SetTrunc A → PropTrunc A :=
  rec' (fun x y p q => fun i => fun j =>
      propSquareP (B := fun _ _ => PropTrunc A) (fun _ _ => PropTrunc.isPropPropTrunc)
        (r := refl x) (s := refl y) p q i j)
    PropTrunc.inc

end SetTrunc

end Cubical
