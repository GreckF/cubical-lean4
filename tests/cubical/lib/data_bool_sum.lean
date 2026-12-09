prelude
import Cubical.Data

/-! Library tests for `Cubical.Data`: transport along `notPath = ua notEquiv`, sums (disjointness,
path characterisation), products and `Σ`-types. -/

open Cubical

-- transport along the univalence path of `not` computes
example : transport notPath Bool.true ≡ Bool.false := refl _
example : transport (trans notPath notPath) Bool.true ≡ Bool.true := refl _
#reduce transport notPath Bool.false
#reduce transport (sym notPath) Bool.true
example : Not (notPath ≡ refl Bool) := notPath_ne_refl

-- negative: `notPath` moves `true`
example : transport notPath Bool.true ≡ Bool.true := refl _

/-! Sums -/

example (a : Nat) (b : Bool) : Not ((Sum.inl a : Sum Nat Bool) ≡ Sum.inr b) := Sum.inl_ne_inr
example : isSet (Sum Nat Bool) := isSetSum isSetNat isSetBool
#reduce (discreteSum discreteNat discreteBool (Sum.inl 3) (Sum.inl 3)).toBool
#reduce (discreteSum discreteNat discreteBool (Sum.inl 3) (Sum.inr Bool.true)).toBool
-- the code of a path between `inl`s
#reduce (Sum.encode (B := Bool) (Sum.inl 2) (Sum.inl 2) (refl _)).down

/-! Products and `Σ`-types -/

#reduce (discreteProd discreteNat discreteBool (2, Bool.true) (2, Bool.false)).toBool
#reduce (discreteSigma (B := fun _ => Bool) discreteNat (fun _ => discreteBool)
  (Sigma.mk 1 Bool.true) (Sigma.mk 1 Bool.true)).toBool
#reduce (discreteSigma (B := fun _ => Bool) discreteNat (fun _ => discreteBool)
  (Sigma.mk 1 Bool.true) (Sigma.mk 2 Bool.true)).toBool
