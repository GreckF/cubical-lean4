/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Glue

/-!
# The interval as a higher inductive type

`Interval` has two points and a path between them (agda/cubical `Cubical.HITs.Interval`). Unlike the
pretype `I`, it is a fibrant type; it is contractible, and it implies function extensionality.
-/

universe u v

namespace Cubical

inductive Interval : Type where
  | zero : Interval
  | one : Interval
  | seg : zero ≡ one

namespace Interval

/-- The recursor: a path gives a map out of the interval. -/
def rec' {A : Type u} {a b : A} (p : a ≡ b) : Interval → A
  | .zero => a
  | .one => b
  | .seg i => p i

/-- Dependent elimination. -/
def elim {B : Interval → Type u} (b0 : B .zero) (b1 : B .one)
    (s : PathP (fun i => B (.seg i)) b0 b1) : (x : Interval) → B x
  | .zero => b0
  | .one => b1
  | .seg i => s i

/-- The square `PathP (fun i => a ≡ p i) (refl a) p` (a connection), by path induction. -/
def connection {A : Type u} {a b : A} (p : a ≡ b) : PathP (fun i => a ≡ p i) (refl a) p :=
  J (fun _ q => PathP (fun i => a ≡ q i) (refl a) q) (refl (refl a)) p

/-- Every point is connected to `zero`. -/
def contraction : (x : Interval) → zero ≡ x
  | .zero => refl zero
  | .one => fun i => seg i
  | .seg i => connection (fun j => seg j) i

/-- The interval is contractible. -/
def isContrInterval : isContr Interval :=
  Sigma.mk zero contraction

/-- Function extensionality from the interval: a homotopy is a map `Interval → (x : A) → B x`. -/
def funExt' {A : Type u} {B : A → Type v} {f g : (x : A) → B x} (h : (x : A) → f x ≡ g x) :
    f ≡ g :=
  fun i => (fun t x => rec' (h x) t) (seg i)

end Interval

end Cubical
