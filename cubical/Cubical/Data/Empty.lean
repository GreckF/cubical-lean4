/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.HLevels

/-!
# The empty type and negation

`Empty` itself is defined in the prelude. Negation is `Type`-valued: `Not A := A → Empty`.
-/

universe u v

namespace Empty

/-- Ex falso. -/
def elim {A : Type u} (e : Empty) : A := nomatch e

/-- The dependent eliminator. -/
def elimP {A : Empty → Type u} (e : Empty) : A e := nomatch e

end Empty

/-- Negation: `A` implies the empty type. -/
def Not (A : Type u) : Type u := A → Empty

namespace Not

/-- Contraposition. -/
def contra {A : Type u} {B : Type v} (f : A → B) (nb : Not B) : Not A := fun a => nb (f a)

/-- Double negation introduction. -/
def intro {A : Type u} (a : A) : Not (Not A) := fun na => na a

/-- Triple negation reduces to single negation. -/
def tripleElim {A : Type u} (h : Not (Not (Not A))) : Not A := fun a => h (intro a)

end Not

namespace Cubical

/-- `Empty` is a proposition. -/
def isPropEmpty : isProp Empty := fun x _ => nomatch x

/-- Negations are propositions (by function extensionality). -/
def isPropNot {A : Type u} : isProp (Not A) := fun f _ => funExt fun a => Empty.elim (f a)

/-- A type with a map into `Empty` is a proposition. -/
def isPropOfNot {A : Type u} (h : Not A) : isProp A := fun x _ => Empty.elim (h x)

end Cubical
