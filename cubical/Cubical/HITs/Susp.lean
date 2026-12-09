/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.S1.Base

/-!
# Suspensions

`Susp A` has two poles and a meridian `merid a : north ≡ south` for every `a : A`
(agda/cubical `Cubical.HITs.Susp.Base`). Functoriality holds pointwise by `refl` on every
constructor.
-/

universe u v w

namespace Cubical

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

namespace Susp

/-- The meridian through `a`, as a path. -/
def meridP {A : Type u} (a : A) : (north : Susp A) ≡ south := fun i => merid a i

/-- The non-dependent eliminator. -/
def rec' {A : Type u} {B : Type v} (n s : B) (m : A → n ≡ s) : Susp A → B
  | .north => n
  | .south => s
  | .merid a i => m a i

/-- The dependent eliminator. -/
def elim {A : Type u} {B : Susp A → Type v} (n : B north) (s : B south)
    (m : (a : A) → PathP (fun i => B (merid a i)) n s) : (x : Susp A) → B x
  | .north => n
  | .south => s
  | .merid a i => m a i

/-- Functoriality. -/
def map {A : Type u} {B : Type v} (f : A → B) : Susp A → Susp B
  | .north => north
  | .south => south
  | .merid a i => merid (f a) i

def map_id {A : Type u} : (x : Susp A) → map (fun a => a) x ≡ x
  | .north => refl north
  | .south => refl south
  | .merid a i => refl (merid a i)

def map_comp {A : Type u} {B : Type v} {C : Type w} (g : B → C) (f : A → B) :
    (x : Susp A) → map (fun a => g (f a)) x ≡ map g (map f x)
  | .north => refl north
  | .south => refl south
  | .merid a i => refl (merid (g (f a)) i)

/-- `map_id` as a path of functions. -/
def mapIdPath {A : Type u} : map (fun (a : A) => a) ≡ (fun x => x) := funExt map_id

end Susp

/-! ## `Susp Bool` and the circle -/

/-- `merid false` goes around the loop, `merid true` is collapsed. -/
def suspBoolToS1 : Susp Bool → S1
  | .north => .base
  | .south => .base
  | .merid .false i => .loop i
  | .merid .true _ => .base

/-- The loop goes to `merid false ∙ (merid true)⁻¹`. -/
def s1ToSuspBool : S1 → Susp Bool
  | .base => .north
  | .loop i => trans (Susp.meridP .false) (sym (Susp.meridP .true)) i

end Cubical
