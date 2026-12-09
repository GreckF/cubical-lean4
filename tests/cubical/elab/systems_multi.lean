prelude
import Cubical.Prelude

/-! Systems with three or more branches over several interval variables (the ambient restriction
by `IsOne` hypotheses used to loop on clauses that leave both sides unchanged). -/

open Cubical

universe u

example {A : Type u} (a : A) (i j : I) :
    Partial (F.or (F.eq i i0) (F.or (F.eq i i1) (F.eq j i0))) A :=
  [i = 0 ↦ a, i = 1 ↦ a, j = 0 ↦ a]

example {A : Type u} (f : I → A) (i j : I) : A :=
  hcom i0 i1 (fun k => [i = 0 ↦ f k, i = 1 ↦ f k, j = 0 ↦ f k, j = 1 ↦ f k]) (inS (f i0))

-- negative: the third branch disagrees with the first on `i = 0 ∧ j = 0`
example {A : Type u} (a b : A) (i j : I) :
    Partial (F.or (F.eq i i0) (F.or (F.eq i i1) (F.eq j i0))) A :=
  [i = 0 ↦ a, i = 1 ↦ a, j = 0 ↦ b]
