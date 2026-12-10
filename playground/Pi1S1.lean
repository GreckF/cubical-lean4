prelude
import Cubical

/-!
# π₁(S¹) ≃ ℤ

The fundamental group of the circle is the integers. The real work is the encode–decode proof
in `Cubical.HITs.S1.Properties`: the universal cover `helix : S1 → Type` sends `loop` to the path
`sucPath : Int ≡ Int` given by univalence, and transporting along a loop in it counts the windings.
That gives `ΩS1IsoInt : Iso (base ≡ base) Int`.

`π₁` itself is the *set truncation* of the loop space: loops up to homotopy, not the loops
themselves. Since `ΩS¹` is already a set, truncating it changes nothing, and the two isomorphisms
compose.
-/

open Cubical S1

universe u

/-- The fundamental group of `A` at `a`, as a set: loops at `a` up to homotopy. -/
def π₁ {A : Type u} (a : A) : Type u := SetTrunc (a ≡ a)

/-- Set-truncating a set changes nothing. -/
def setTruncIdemIso {A : Type u} (hA : isSet A) : Iso (SetTrunc A) A :=
  Iso.mk (SetTrunc.rec' hA (fun a => a)) SetTrunc.inc
    (fun a => refl a)
    (SetTrunc.elimProp (fun x => SetTrunc.isSetSetTrunc _ x) (fun a => refl (SetTrunc.inc a)))

/-- π₁(S¹) ≃ ℤ, as an isomorphism. -/
def π₁S1IsoInt : Iso (π₁ base) Int :=
  Iso.comp (setTruncIdemIso isSetΩS1) ΩS1IsoInt

/-- π₁(S¹) ≡ ℤ, as a path in the universe (via univalence). -/
def π₁S1 : π₁ base ≡ Int := isoToPath π₁S1IsoInt

-- The isomorphism computes: going around twice is `2`, backwards once is `-1`.
example : π₁S1IsoInt.toFun (.inc (trans loopP loopP)) ≡ Int.pos 2 := refl _
example : π₁S1IsoInt.toFun (.inc (sym loopP)) ≡ Int.negsuc Nat.zero := refl _

-- …and back: `3` is the class of `loop ∙ loop ∙ loop` (up to the way `intLoop` composes).
#reduce π₁S1IsoInt.toFun (π₁S1IsoInt.inv (Int.pos 3))

/-- On a loop, the isomorphism is the winding number, by computation. -/
def π₁S1IsoInt_inc (p : ΩS1) : π₁S1IsoInt.toFun (.inc p) ≡ winding p := refl _

/-- Concatenating with `loop` adds one: the isomorphism respects the group structure. -/
def π₁S1IsoInt_loop (p : ΩS1) :
    π₁S1IsoInt.toFun (.inc (trans p loopP)) ≡ Int.sucInt (π₁S1IsoInt.toFun (.inc p)) :=
  trans (π₁S1IsoInt_inc (trans p loopP))
    (trans (windingLoop p) (cong Int.sucInt (sym (π₁S1IsoInt_inc p))))
