/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Dec
import Cubical.Foundations.Isomorphism

/-!
# Booleans

`Bool`, `Bool.not`, `Bool.and`, `Bool.or` are defined in the prelude. Here: their laws as paths,
`true ≢ false`, decidable equality and (Hedberg) `isSet Bool`.
-/

open Cubical

universe u

namespace Bool

/-- Exclusive or. -/
def xor : Bool → Bool → Bool
  | .false, b => b
  | .true, b => not b

/-- If-then-else. -/
def ite {A : Type u} (b : Bool) (t e : A) : A := Bool.rec (motive := fun _ => A) e t b

/-- `not` is an involution. -/
def notnot : (b : Bool) → not (not b) ≡ b
  | .false => refl _
  | .true => refl _

/-- `true` is not `false`. -/
def true_ne_false (h : Bool.true ≡ Bool.false) : Empty := Bool.noConfusion h

/-- `false` is not `true`. -/
def false_ne_true (h : Bool.false ≡ Bool.true) : Empty := Bool.noConfusion h

/-- `not` has no fixed points. -/
def not_ne_self : (b : Bool) → Not (not b ≡ b)
  | .false => true_ne_false
  | .true => false_ne_true

/-- `not` is injective. -/
def not_inj {a b : Bool} (h : not a ≡ not b) : a ≡ b :=
  trans (sym (notnot a)) (trans (ap not h) (notnot b))

def and_comm : (a b : Bool) → and a b ≡ and b a
  | .false, .false => refl _
  | .false, .true => refl _
  | .true, .false => refl _
  | .true, .true => refl _

def or_comm : (a b : Bool) → or a b ≡ or b a
  | .false, .false => refl _
  | .false, .true => refl _
  | .true, .false => refl _
  | .true, .true => refl _

def and_assoc : (a b c : Bool) → and a (and b c) ≡ and (and a b) c
  | .false, _, _ => refl _
  | .true, _, _ => refl _

def or_assoc : (a b c : Bool) → or a (or b c) ≡ or (or a b) c
  | .false, _, _ => refl _
  | .true, _, _ => refl _

def and_idem : (a : Bool) → and a a ≡ a
  | .false => refl _
  | .true => refl _

def or_idem : (a : Bool) → or a a ≡ a
  | .false => refl _
  | .true => refl _

def true_and (a : Bool) : and .true a ≡ a := refl _
def false_and (a : Bool) : and .false a ≡ .false := refl _
def false_or (a : Bool) : or .false a ≡ a := refl _
def true_or (a : Bool) : or .true a ≡ .true := refl _

def and_true : (a : Bool) → and a .true ≡ a
  | .false => refl _
  | .true => refl _

def or_false : (a : Bool) → or a .false ≡ a
  | .false => refl _
  | .true => refl _

/-- De Morgan. -/
def not_and : (a b : Bool) → not (and a b) ≡ or (not a) (not b)
  | .false, _ => refl _
  | .true, _ => refl _

/-- De Morgan. -/
def not_or : (a b : Bool) → not (or a b) ≡ and (not a) (not b)
  | .false, _ => refl _
  | .true, _ => refl _

def and_or_distrib : (a b c : Bool) → and a (or b c) ≡ or (and a b) (and a c)
  | .false, _, _ => refl _
  | .true, _, _ => refl _

def xor_comm : (a b : Bool) → xor a b ≡ xor b a
  | .false, .false => refl _
  | .false, .true => refl _
  | .true, .false => refl _
  | .true, .true => refl _

def xor_self : (a : Bool) → xor a a ≡ .false
  | .false => refl _
  | .true => refl _

/-- Decidable equality of booleans. -/
def decEq : Discrete Bool
  | .false, .false => .yes (refl _)
  | .false, .true => .no false_ne_true
  | .true, .false => .no true_ne_false
  | .true, .true => .yes (refl _)

/-- Boolean equality. -/
def beq (a b : Bool) : Bool := (decEq a b).toBool

end Bool

namespace Cubical

/-- `Bool` is discrete. -/
def discreteBool : Discrete Bool := Bool.decEq

/-- `Bool` is a set (Hedberg). -/
def isSetBool : isSet Bool := discreteToIsSet discreteBool

/-- `not` is its own inverse. -/
def notIso : Iso Bool Bool := Iso.mk Bool.not Bool.not Bool.notnot Bool.notnot

/-- `not` as an equivalence `Bool ≃ Bool`. -/
def notEquiv : Equiv Bool Bool := isoToEquiv notIso

/-- The non-trivial path `Bool ≡ Bool`: transport along it is `not`. -/
def notPath : Bool ≡ Bool := ua notEquiv

/-- `notPath` is not reflexivity (transport along it moves `true`). -/
def notPath_ne_refl (h : notPath ≡ refl Bool) : Empty :=
  Bool.false_ne_true (fun i => transport (h i) Bool.true)

end Cubical
