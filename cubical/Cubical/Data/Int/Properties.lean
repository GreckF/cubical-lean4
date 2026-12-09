/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Int.Base
import Cubical.Foundations.Isomorphism

/-!
# The successor equivalence of the integers

`sucInt` is an equivalence (with inverse `predInt`), so by univalence it gives a path
`sucPathInt : Int ≡ Int`; transport along it computes to `sucInt` (as `ua` does). This is the path
of the universal cover of the circle (`ΩS¹ ≃ ℤ`); `uaβ` (`Cubical.Foundations.Univalence`) gives
`transport sucPathInt z ≡ sucInt z`. Negation and addition of a fixed integer are
equivalences too.
-/

open Cubical

namespace Int

/-- `sucInt` and `predInt` are inverse. -/
def sucIso : Iso Int Int := Iso.mk sucInt predInt sucPred predSuc

/-- `sucInt` as an equivalence. -/
def sucEquiv : Equiv Int Int := isoToEquiv sucIso

/-- `predInt` as an equivalence. -/
def predEquiv : Equiv Int Int := isoToEquiv (invIso sucIso)

/-- Negation is an involution. -/
def negIso : Iso Int Int := Iso.mk neg neg negNeg negNeg

def negEquiv : Equiv Int Int := isoToEquiv negIso

/-- Adding `n` and adding `-n` are inverse. -/
def addIso (n : Int) : Iso Int Int :=
  Iso.mk (fun m => add m n) (fun m => add m (neg n))
    (fun m => trans (sym (add_assoc m (neg n) n)) (trans (ap (add m) (neg_add_self n)) (refl m)))
    (fun m => trans (sym (add_assoc m n (neg n))) (trans (ap (add m) (add_neg_self n)) (refl m)))

def addEquiv (n : Int) : Equiv Int Int := isoToEquiv (addIso n)

end Int

namespace Cubical

/-- The successor path of the integers. -/
def sucPathInt : Int ≡ Int := ua Int.sucEquiv

/-- The predecessor path of the integers. -/
def predPathInt : Int ≡ Int := ua Int.predEquiv

end Cubical
