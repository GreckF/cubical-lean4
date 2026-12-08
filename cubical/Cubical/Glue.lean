/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Prelude

/-!
# Glue types and univalence

`init_cubical_glue` (`doc/cubical/DESIGN.md`, Sect. 5) checks the shapes of `Sigma`, `isContr`,
`fiber`, `isEquiv`, `Equiv` and the type of `coeIsEquiv`, and installs `Glue`, `glue`, `unglue`
(and `box`/`cap`, the elements of compositions `hcom {Type u}` in the universe).
-/

universe u v

namespace Cubical

/-- The identity is an equivalence: the fiber over `y` contracts onto `(y, refl y)`. -/
def idIsEquiv (A : Type u) : isEquiv (fun (a : A) => a) :=
  fun y => Sigma.mk (β := fun (c : fiber (fun (a : A) => a) y) => (z : fiber (fun (a : A) => a) y) → c ≡ z)
    (Sigma.mk (β := fun x => x ≡ y) y (refl y)) (fun z => PathP.lam fun k =>
      Sigma.mk (β := fun x => x ≡ y) (hcom i1 i0 (fun i => [k = 0 ↦ y, k = 1 ↦ z.snd i]) (inS y))
        (fun j => hcom i1 j (fun i => [k = 0 ↦ y, k = 1 ↦ z.snd i]) (inS y)))

/-- Coercion is an equivalence: transport the proof for the identity (`coe A s s = id`). -/
def coeIsEquiv (A : I → Type u) (r s : I) : isEquiv (fun (a : A r) => coe A r s a) :=
  coe (fun i => isEquiv (fun (a : A i) => coe A i s a)) s r (idIsEquiv (A s))

end Cubical

init_cubical_glue

namespace Cubical

/-- The identity equivalence. -/
def idEquiv (A : Type u) : Equiv A A := Equiv.mk (fun a => a) (idIsEquiv A)

/-- The equivalence given by coercion along a line of types. -/
def coeEquiv (A : I → Type u) (r s : I) : Equiv (A r) (A s) :=
  Equiv.mk (fun a => coe A r s a) (coeIsEquiv A r s)

/-- The types of `ua e i`: `A` at `i = 0`, `B` at `i = 1`. -/
abbrev uaTypes (A B : Type u) (i : I) : Partial (F.or (F.eq i i0) (F.eq i i1)) (Type u) :=
  [i = 0 ↦ A, i = 1 ↦ B]

/-- Univalence: an equivalence gives a path between types. -/
def ua {A B : Type u} (e : Equiv A B) : A ≡ B := fun i =>
  Glue B (uaTypes A B i)
    (sys (A := fun o => Equiv (uaTypes A B i o) B)
      (fun _ => e : IsOne (F.eq i i0) → Equiv A B) (fun _ => idEquiv B : IsOne (F.eq i i1) → Equiv B B))

end Cubical
