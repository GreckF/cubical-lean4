prelude
import Cubical.Prelude

/-! Cofibrations and systems. -/

open Cubical

universe u v

variable {A : Type u} (a b : A)

-- a system on `i = 0 ∨ i = 1`
#check fun (i : I) => ([i = 0 ↦ a, i = 1 ↦ b] : Partial (F.or (F.eq i i0) (F.eq i i1)) A)

-- cofibrations are compared up to equivalence
example (i : I) (u : Partial (F.or (F.eq i i0) (F.eq i i1)) A) :
    Partial (F.or (F.eq i i1) (F.eq i i0)) A := u
example (i j : I) (u : Partial (F.and (F.eq i j) (F.eq j i0)) A) :
    Partial (F.and (F.eq i i0) (F.eq j i0)) A := u
example (i : I) (u : Partial (F.forall fun j => F.or (F.eq i i0) (F.eq j i1)) A) :
    Partial (F.eq i i0) A := u
-- negative
example (i : I) (u : Partial (F.eq i i0) A) : Partial (F.eq i i1) A := u

-- overlapping branches must agree
example (i : I) : Partial (F.or (F.eq i i0) (F.eq i i0)) A := [i = 0 ↦ a, i = 0 ↦ a]
example (i : I) (p : a ≡ b) : Partial (F.or (F.eq i i0) (F.eq i i1)) A := [i = 0 ↦ p i, i = 1 ↦ b]
-- negative: `a` and `b` are not equal
example (i : I) : Partial (F.or (F.eq i i0) (F.eq i i0)) A := [i = 0 ↦ a, i = 0 ↦ b]
-- disjoint branches need not agree
example (i : I) : Partial (F.or (F.eq i i0) (F.eq i i1)) A := [i = 0 ↦ a, i = 1 ↦ b]

-- `Sub` types and `inS`/`outS`
example (i : I) : A [ i = 0 ↦ a ] := inS a
example (x : A [ F.top ↦ a ]) : outS x ≡ a := refl a
example (x : A) : outS (inS (φ := F.bot) x) ≡ x := refl x

-- `coe` and `hcom` with trivial direction or full system
example (x : A) : coe (fun _ => A) i0 i0 x ≡ x := refl x
example : hcom i0 i1 (fun _ => [F.top ↦ a]) (inS a) ≡ a := refl a
