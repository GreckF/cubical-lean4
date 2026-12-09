prelude
import Cubical.Prelude

/-! Offset unification of `Nat.succ` chains in cubical mode builds `Nat.succ` applications, not
`HAdd.hAdd` (which does not exist without `Init`). -/

open Cubical

def f {m n : Nat} (h : Nat.succ m ≡ n) : Nat.succ (Nat.succ m) ≡ Nat.succ n := ap Nat.succ h

example {m n : Nat} (h : Nat.succ (Nat.succ m) ≡ n) :
    Nat.succ (Nat.succ (Nat.succ m)) ≡ Nat.succ n := f h

example {m : Nat} : Nat.succ (Nat.succ (Nat.succ m)) ≡ Nat.succ (Nat.succ (Nat.succ m)) :=
  ap (fun k => Nat.succ (Nat.succ k)) (refl (Nat.succ m))
