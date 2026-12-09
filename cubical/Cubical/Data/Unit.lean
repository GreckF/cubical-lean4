/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.HLevels

/-!
# The unit type

`PUnit` and `Unit` are defined in the prelude; `PUnit` has definitional eta.
-/

universe u

namespace PUnit

/-- Any two elements of `PUnit` are equal. -/
def eq (x y : PUnit.{u}) : x ≡ y := Cubical.refl x

/-- The unique map into `PUnit`. -/
def const {A : Type u} (_ : A) : PUnit.{u} := PUnit.unit

end PUnit

namespace Cubical

/-- `PUnit` is contractible. -/
def isContrUnit : isContr PUnit.{u} := Sigma.mk PUnit.unit (fun y => PUnit.eq PUnit.unit y)

/-- `PUnit` is a proposition. -/
def isPropUnit : isProp PUnit.{u} := PUnit.eq

/-- `PUnit` is a set. -/
def isSetUnit : isSet PUnit.{u} := isPropToIsSet isPropUnit

end Cubical
