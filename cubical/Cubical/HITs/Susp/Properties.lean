/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.Susp
import Cubical.Foundations.Path

/-!
# `Susp Bool` is the circle

The maps `suspBoolToS1` and `s1ToSuspBool` are inverse to each other up to homotopy
(agda/cubical `Cubical.HITs.Susp.Properties`, `SuspBool≃S¹`). The round trips are the identity
on points; on paths they are given by squares built from the groupoid laws.
-/

universe u

namespace Cubical

section
variable {A : Type u}

/-- The square `PathP (fun i => (p ∙ q⁻¹) i ≡ p i) refl q`. -/
def transSymSquare {a b c : A} (p : a ≡ b) (q : c ≡ b) :
    PathP (fun i => trans p (sym q) i ≡ p i) (refl a) q :=
  J' (fun _ q => PathP (fun i => trans p (sym q) i ≡ p i) (refl a) q)
    (fun i => fun j => (trans (cong (trans p) (symRefl b)) (sym (rUnit p))) j i) q

end

/-- On the loop, `suspBoolToS1 ∘ s1ToSuspBool` is the loop. -/
def suspBoolToS1_s1ToSuspBool_loop :
    cong (fun x => suspBoolToS1 (s1ToSuspBool x)) S1.loopP ≡ S1.loopP :=
  trans (congFunct suspBoolToS1 (Susp.meridP Bool.false) (sym (Susp.meridP Bool.true)))
    (trans (cong (trans S1.loopP) (congSym suspBoolToS1 (Susp.meridP Bool.true)))
      (trans (cong (trans S1.loopP) (symRefl S1.base)) (sym (rUnit S1.loopP))))

def suspBoolToS1_s1ToSuspBool : (x : S1) → suspBoolToS1 (s1ToSuspBool x) ≡ x
  | .base => refl _
  | .loop i => fun j => suspBoolToS1_s1ToSuspBool_loop j i

def s1ToSuspBool_suspBoolToS1 : (x : Susp Bool) → s1ToSuspBool (suspBoolToS1 x) ≡ x
  | .north => refl _
  | .south => Susp.meridP Bool.true
  | .merid .false i => transSymSquare (Susp.meridP Bool.false) (Susp.meridP Bool.true) i
  | .merid .true i => fun j => connAnd (fun k => Susp.merid (A := Bool) .true k) i j

end Cubical
