prelude
import Cubical.Glue

/-! Coercion along a family of types over a composition in a higher inductive type: the recursor
turns `motive (T.hcom …)` into a composition in the universe whose type argument is not in whnf
(`(fun x => Type) (T.hcom …)`); the kernel must still recognise it as a formal composition. -/

open Cubical

inductive S1 : Type where
  | base : S1
  | loop : base ≡ base

def lp : S1.base ≡ S1.base := fun i => S1.loop i

-- only the forward map of the equivalence is used by forward transport
def code (h : isEquiv Bool.not) : S1 → Type
  | .base => Bool
  | .loop i => ua (Equiv.mk Bool.not h) i

#reduce fun h => coe (fun i => code h (lp i)) i0 i1 Bool.true
#reduce fun h => coe (fun i => code h (trans lp lp i)) i0 i1 Bool.true
example (h : isEquiv Bool.not) : coe (fun i => code h (trans lp (trans lp lp) i)) i0 i1 Bool.true ≡ Bool.false :=
  refl _
-- negative: the composite of two loops is not `Bool.not`
example (h : isEquiv Bool.not) : coe (fun i => code h (trans lp lp i)) i0 i1 Bool.true ≡ Bool.false :=
  refl _
