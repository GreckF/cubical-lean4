/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.Susp

/-!
# Spheres

`S2` is the higher inductive type with a point and a 2-cell whose boundary is constant
(agda/cubical `Cubical.HITs.S2`); `Sphere n` is the `n`-fold suspension of `Bool`
(agda/cubical `S₊`, `Cubical.HITs.Sn`), so `Sphere 1 = Susp Bool`, which is equivalent to `S1`.
-/

universe u

namespace Cubical

inductive S2 : Type where
  | base : S2
  | surf : PathP (fun _ => base ≡ base) (fun _ => base) (fun _ => base)

namespace S2

/-- The non-dependent eliminator. -/
def rec' {A : Type u} (a : A) (s : PathP (fun _ => a ≡ a) (refl a) (refl a)) : S2 → A
  | .base => a
  | .surf i j => s i j

/-- The dependent eliminator. -/
def elim {B : S2 → Type u} (b : B base)
    (s : PathP (fun i => PathP (fun j => B (surf i j)) b b) (fun _ => b) (fun _ => b)) :
    (x : S2) → B x
  | .base => b
  | .surf i j => s i j

end S2

/-- The `n`-sphere as an iterated suspension of `Bool` (the 0-sphere). -/
def Sphere : Nat → Type
  | .zero => Bool
  | .succ n => Susp (Sphere n)

/-- The north pole, the base point of every positive-dimensional sphere. -/
def Sphere.pt : (n : Nat) → Sphere n
  | .zero => Bool.true
  | .succ _ => Susp.north

/-- The suspension of the circle maps onto `S2`: the meridians through `loop` sweep out `surf`. -/
def suspS1ToS2 : Susp S1 → S2
  | .north => .base
  | .south => .base
  | .merid .base _ => .base
  | .merid (.loop i) j => .surf i j

end Cubical
