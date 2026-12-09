/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Isomorphism

/-!
# Universe lifting

There is no cumulativity between universes, so codes landing in a fixed universe (e.g. the
path characterisation of `Sum`) lift smaller types with `ULift`. Lifting is an isomorphism with
definitional round trips (structure eta).
-/

universe r s

/-- `α` lifted to `Type (max s r)`. -/
structure ULift (α : Type s) : Type (max s r) where
  up ::
  down : α

namespace ULift

open Cubical

def upDown {α : Type s} (x : ULift.{r} α) : up (down x) ≡ x := refl x

def downUp {α : Type s} (a : α) : down (up.{r} a) ≡ a := refl a

/-- Lifting is an isomorphism. -/
def iso (α : Type s) : Iso (ULift.{r} α) α := Iso.mk down up downUp.{r} upDown

end ULift
