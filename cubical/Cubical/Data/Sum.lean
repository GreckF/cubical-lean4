/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Empty
import Cubical.Data.Dec
import Cubical.Data.ULift
import Cubical.Foundations.Transport

/-!
# Binary sums

`Sum` is defined in the prelude. Here: the eliminator, functoriality, disjointness of the
injections, the characterisation of paths (`Sum.pathIso`: paths between `inl a` and `inl a'` are
paths `a ≡ a'`, etc., by encode–decode), sets and discreteness are preserved.
-/

open Cubical

universe u v w u' v'

namespace Sum
variable {A : Type u} {B : Type v}

/-- Case analysis. -/
def elim {C : Type w} (f : A → C) (g : B → C) : Sum A B → C
  | .inl a => f a
  | .inr b => g b

/-- Functoriality. -/
def map {A' : Type u'} {B' : Type v'} (f : A → A') (g : B → B') : Sum A B → Sum A' B'
  | .inl a => .inl (f a)
  | .inr b => .inr (g b)

/-- The symmetry of sums. -/
def swap : Sum A B → Sum B A
  | .inl a => .inr a
  | .inr b => .inl b

def swap_swap : (x : Sum A B) → swap (swap x) ≡ x
  | .inl _ => refl _
  | .inr _ => refl _

/-- `Sum A B ≃ Sum B A`. -/
def swapIso : Iso (Sum A B) (Sum B A) := Iso.mk swap swap swap_swap swap_swap

def isLeft : Sum A B → Bool
  | .inl _ => .true
  | .inr _ => .false

/-! ## Disjointness and injectivity -/

def inl_ne_inr {a : A} {b : B} (h : (Sum.inl a : Sum A B) ≡ Sum.inr b) : Empty :=
  Sum.noConfusion h PUnit.unit

def inr_ne_inl {a : A} {b : B} (h : (Sum.inr b : Sum A B) ≡ Sum.inl a) : Empty :=
  Sum.noConfusion h PUnit.unit

def inl_inj {a a' : A} (h : (Sum.inl a : Sum A B) ≡ Sum.inl a') : a ≡ a' := Sum.inl.inj h

def inr_inj {b b' : B} (h : (Sum.inr b : Sum A B) ≡ Sum.inr b') : b ≡ b' := Sum.inr.inj h

/-! ## Paths in a sum -/

/-- The code of paths in `Sum A B`. -/
def Cover : Sum A B → Sum A B → Type (max u v)
  | .inl a, .inl a' => ULift.{v} (a ≡ a')
  | .inl _, .inr _ => ULift.{max u v} Empty
  | .inr _, .inl _ => ULift.{max u v} Empty
  | .inr b, .inr b' => ULift.{u} (b ≡ b')

def coverRefl : (x : Sum A B) → Cover x x
  | .inl a => ULift.up (refl a)
  | .inr b => ULift.up (refl b)

def encode (x y : Sum A B) (p : x ≡ y) : Cover x y := subst (Cover x) p (coverRefl x)

def decode : (x y : Sum A B) → Cover x y → x ≡ y
  | .inl _, .inl _, c => ap Sum.inl c.down
  | .inl _, .inr _, c => Empty.elim c.down
  | .inr _, .inl _, c => Empty.elim c.down
  | .inr _, .inr _, c => ap Sum.inr c.down

def decodeRefl : (x : Sum A B) → decode x x (coverRefl x) ≡ refl x
  | .inl _ => refl _
  | .inr _ => refl _

def decodeEncode (x y : Sum A B) (p : x ≡ y) : decode x y (encode x y p) ≡ p :=
  J (fun y p => decode x y (encode x y p) ≡ p)
    (trans (ap (decode x x) (substRefl (Cover x) (coverRefl x))) (decodeRefl x)) p

def encodeDecode : (x y : Sum A B) → (c : Cover x y) → encode x y (decode x y c) ≡ c
  | .inl a, .inl _, c =>
    J (fun _ q => encode (.inl a) (.inl _) (ap Sum.inl q) ≡ ULift.up q)
      (substRefl (Cover (B := B) (.inl a)) (coverRefl (.inl a))) c.down
  | .inl _, .inr _, c => Empty.elim c.down
  | .inr _, .inl _, c => Empty.elim c.down
  | .inr b, .inr _, c =>
    J (fun _ q => encode (.inr b) (.inr _) (ap Sum.inr q) ≡ ULift.up q)
      (substRefl (Cover (A := A) (.inr b)) (coverRefl (.inr b))) c.down

/-- Paths in a sum are given by the code. -/
def pathIso (x y : Sum A B) : Iso (x ≡ y) (Cover x y) :=
  Iso.mk (encode x y) (decode x y) (encodeDecode x y) (decodeEncode x y)

/-- `Sum` of sets is a set. -/
def _root_.Cubical.isSetSum (hA : isSet A) (hB : isSet B) : isSet (Sum A B) := fun x y =>
  isPropRetract (encode x y) (decode x y) (decodeEncode x y) (coverIsProp x y)
where
  coverIsProp : (x y : Sum A B) → isProp (Cover x y)
    | .inl a, .inl a', c, d => ap ULift.up (hA a a' c.down d.down)
    | .inl _, .inr _, c, _ => Empty.elim c.down
    | .inr _, .inl _, c, _ => Empty.elim c.down
    | .inr b, .inr b', c, d => ap ULift.up (hB b b' c.down d.down)

/-- Decidable equality of sums. -/
def _root_.Cubical.discreteSum (dA : Discrete A) (dB : Discrete B) : Discrete (Sum A B)
  | .inl a, .inl a' => Dec.map (ap Sum.inl) inl_inj (dA a a')
  | .inl _, .inr _ => .no inl_ne_inr
  | .inr _, .inl _ => .no inr_ne_inl
  | .inr b, .inr b' => Dec.map (ap Sum.inr) inr_inj (dB b b')

/-- `Sum Empty A ≃ A`. -/
def emptyLeftIso : Iso (Sum Empty A) A :=
  Iso.mk (elim Empty.elim id) Sum.inr (fun _ => refl _) (fun
    | .inl e => Empty.elim e
    | .inr _ => refl _)

end Sum
