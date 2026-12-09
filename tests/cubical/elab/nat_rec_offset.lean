prelude
import Cubical.Prelude

/-! Reducing a recursor on `Nat.succ (Nat.succ n)` in cubical mode keeps `Nat.succ` (there is no
`HAdd` without `Init`), so definitions by recursion unfold at offsets greater than one. -/

open Cubical

universe u

def P : Nat → Type u → Type u
  | .zero, _ => PUnit
  | .succ n, A => (x y : A) → P n (x ≡ y)

def lift : (n : Nat) → {A : Type u} → P n A → P (.succ n) A
  | .zero, _, _ => fun _ _ => PUnit.unit
  | .succ n, _, h => fun x y => lift n (h x y)
