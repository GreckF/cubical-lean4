/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Glue

/-!
# Propositional truncation

`PropTrunc A` (agda/cubical `Cubical.HITs.PropositionalTruncation`): the free proposition on `A`, with
`squash : (x y : PropTrunc A) → x ≡ y` as a recursive path constructor. Maps into propositions are
defined by pattern matching, with recursive calls on the endpoints of `squash`.
-/

universe u v

namespace Cubical

inductive PropTrunc (A : Type u) : Type u where
  | inc (a : A) : PropTrunc A
  | squash (x y : PropTrunc A) : x ≡ y

/-- A path over a line of propositions between any two points. -/
def propPathP {B : I → Type v} (hB : (i : I) → (x y : B i) → x ≡ y) (b0 : B i0) (b1 : B i1) :
    PathP B b0 b1 :=
  fun i => hcom (A := B i) i0 i1 (fun k => [i = 0 ↦ coe B i0 i b0, i = 1 ↦ hB i (coe B i0 i b0) (coe B i1 i b1) k])
    (inS (coe B i0 i b0))

namespace PropTrunc

variable {A : Type u}

/-- The truncation is a proposition. -/
def isPropPropTrunc : (x y : PropTrunc A) → x ≡ y := fun x y => fun i => squash x y i

/-- Recursion into a proposition. -/
def rec' {B : Type v} (hB : (x y : B) → x ≡ y) (f : A → B) : PropTrunc A → B
  | .inc a => f a
  | .squash x y i => hB (rec' hB f x) (rec' hB f y) i

/-- Elimination into a family of propositions. -/
def elim {P : PropTrunc A → Type v} (hP : (x : PropTrunc A) → (a b : P x) → a ≡ b) (f : (a : A) → P (inc a)) :
    (x : PropTrunc A) → P x
  | .inc a => f a
  | .squash x y i =>
    Cubical.propPathP (B := fun j => P (squash x y j)) (fun j => hP (squash x y j)) (elim hP f x) (elim hP f y) i

/-- Functoriality. -/
def map {B : Type v} (f : A → B) : PropTrunc A → PropTrunc B
  | .inc a => .inc (f a)
  | .squash x y i => .squash (map f x) (map f y) i

/-- Recursion with two truncated arguments. -/
def rec2 {B : Type v} {C : Type v} (hC : (x y : C) → x ≡ y) (f : A → B → C) : PropTrunc A → PropTrunc B → C :=
  rec' (B := PropTrunc B → C) (fun g h => funExt fun y => hC (g y) (h y)) (fun a => rec' hC (f a))

/-- Truncating a proposition does nothing: `PropTrunc A → A` for a proposition `A`. -/
def propTruncIdempotent (hA : (x y : A) → x ≡ y) : PropTrunc A → A := rec' hA (fun a => a)

end PropTrunc

end Cubical
