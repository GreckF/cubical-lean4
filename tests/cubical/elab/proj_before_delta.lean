prelude
import Cubical

/-!
A projection of a constant is reduced before lazy delta reduction unfolds the other side.
Without this, `toFun (inc (trans p loopP)) =?= winding (trans p loopP)` unfolds `winding` first
and computes through `helix`, `ua` and `Glue` until the recursion limit.
-/

open Cubical S1

universe u

def π₁ {A : Type u} (a : A) : Type u := SetTrunc (a ≡ a)

def setTruncIdemIso {A : Type u} (hA : isSet A) : Iso (SetTrunc A) A :=
  Iso.mk (SetTrunc.rec' hA (fun a => a)) SetTrunc.inc
    (fun a => refl a)
    (SetTrunc.elimProp (fun x => SetTrunc.isSetSetTrunc _ x) (fun a => refl (SetTrunc.inc a)))

def π₁S1IsoInt : Iso (π₁ base) Int := Iso.comp (setTruncIdemIso isSetΩS1) ΩS1IsoInt

example (p : ΩS1) :
    π₁S1IsoInt.toFun (.inc (trans p loopP)) ≡ Int.sucInt (π₁S1IsoInt.toFun (.inc p)) :=
  windingLoop p

-- the other orientation
example (p : ΩS1) :
    winding (trans p loopP) ≡ Int.sucInt (winding p) →
    π₁S1IsoInt.toFun (.inc (trans p loopP)) ≡ Int.sucInt (π₁S1IsoInt.toFun (.inc p)) :=
  fun h => h
