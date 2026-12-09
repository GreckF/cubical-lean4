/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Bool

/-!
# Natural numbers

`Nat`, `Nat.add`, `Nat.mul` and `Nat.pred` are defined in the prelude (by recursion on the second
argument). Here: further operations, the arithmetic laws as paths, injectivity of `succ`, disjointness
of `zero` and `succ`, decidable equality and (Hedberg) `isSet Nat`.

There is no user-definable notation in cubical mode (syntax extensions need the compiled
`ParserDescr` machinery of `Init`), so `Nat.add n m` is written instead of `n + m`.
-/

open Cubical

universe u

namespace Nat

/-- Truncated subtraction. -/
def sub : Nat → Nat → Nat
  | n, .zero => n
  | n, .succ m => pred (sub n m)

/-- Minimum. -/
def min : Nat → Nat → Nat
  | .zero, _ => .zero
  | .succ _, .zero => .zero
  | .succ n, .succ m => .succ (min n m)

/-- Maximum. -/
def max : Nat → Nat → Nat
  | .zero, m => m
  | .succ n, .zero => .succ n
  | .succ n, .succ m => .succ (max n m)

/-- `n ^ m`. -/
def pow (n : Nat) : Nat → Nat
  | .zero => .succ .zero
  | .succ m => mul (pow n m) n

/-- Factorial. -/
def factorial : Nat → Nat
  | .zero => .succ .zero
  | .succ n => mul (factorial n) (.succ n)

def isZero : Nat → Bool
  | .zero => .true
  | .succ _ => .false

def isEven : Nat → Bool
  | .zero => .true
  | .succ n => Bool.not (isEven n)

/-- Iteration `f^[n] a`. -/
def iterate {A : Type u} (f : A → A) : Nat → A → A
  | .zero, a => a
  | .succ n, a => f (iterate f n a)

/-! ## `succ` and `zero` -/

def pred_succ (n : Nat) : pred (succ n) ≡ n := refl n

/-- `succ` is injective (agda/cubical: `injSuc`). -/
def succ_inj {n m : Nat} (h : succ n ≡ succ m) : n ≡ m := ap pred h

/-- `zero ≢ succ n` (agda/cubical: `znots`). -/
def zero_ne_succ {n : Nat} (h : zero ≡ succ n) : Empty := Nat.noConfusion h

/-- `succ n ≢ zero` (agda/cubical: `snotz`). -/
def succ_ne_zero {n : Nat} (h : succ n ≡ zero) : Empty := Nat.noConfusion h

/-- `n ≢ succ n`. -/
def ne_succ_self : (n : Nat) → Not (n ≡ succ n)
  | .zero => zero_ne_succ
  | .succ n => fun h => ne_succ_self n (succ_inj h)

/-! ## Addition -/

def add_zero (n : Nat) : add n zero ≡ n := refl n

def add_succ (n m : Nat) : add n (succ m) ≡ succ (add n m) := refl _

def zero_add : (n : Nat) → add zero n ≡ n
  | .zero => refl _
  | .succ n => ap succ (zero_add n)

def succ_add (n : Nat) : (m : Nat) → add (succ n) m ≡ succ (add n m)
  | .zero => refl _
  | .succ m => ap succ (succ_add n m)

def add_one (n : Nat) : add n 1 ≡ succ n := refl _

def add_comm (n : Nat) : (m : Nat) → add n m ≡ add m n
  | .zero => sym (zero_add n)
  | .succ m => trans (ap succ (add_comm n m)) (sym (succ_add m n))

def add_assoc (a b : Nat) : (c : Nat) → add a (add b c) ≡ add (add a b) c
  | .zero => refl _
  | .succ c => ap succ (add_assoc a b c)

/-- Cancellation on the right (agda/cubical: `inj-+m`). -/
def add_right_cancel {m n : Nat} : (k : Nat) → add m k ≡ add n k → m ≡ n
  | .zero, h => h
  | .succ k, h => add_right_cancel k (succ_inj h)

/-- Cancellation on the left (agda/cubical: `inj-m+`). -/
def add_left_cancel {m n : Nat} (k : Nat) (h : add k m ≡ add k n) : m ≡ n :=
  add_right_cancel k (trans (add_comm m k) (trans h (add_comm k n)))

/-- `n + m ≡ 0` implies `m ≡ 0`. -/
def add_eq_zero_right {n : Nat} : (m : Nat) → add n m ≡ zero → m ≡ zero
  | .zero, _ => refl _
  | .succ _, h => Empty.elim (succ_ne_zero h)

/-- `n + m ≡ 0` implies `n ≡ 0`. -/
def add_eq_zero_left {n m : Nat} (h : add n m ≡ zero) : n ≡ zero :=
  add_eq_zero_right n (trans (add_comm m n) h)

/-- `n + m ≡ m` implies `n ≡ 0`. -/
def add_eq_self {n : Nat} : (m : Nat) → add n m ≡ m → n ≡ zero
  | .zero, h => h
  | .succ m, h => add_eq_self m (succ_inj h)

/-! ## Multiplication -/

def mul_zero (n : Nat) : mul n zero ≡ zero := refl _

def mul_succ (n m : Nat) : mul n (succ m) ≡ add (mul n m) n := refl _

def zero_mul : (n : Nat) → mul zero n ≡ zero
  | .zero => refl _
  | .succ n => zero_mul n

def mul_one (n : Nat) : mul n 1 ≡ n := zero_add n

def one_mul : (n : Nat) → mul 1 n ≡ n
  | .zero => refl _
  | .succ n => ap succ (one_mul n)

def succ_mul (n : Nat) : (m : Nat) → mul (succ n) m ≡ add (mul n m) m
  | .zero => refl _
  | .succ m =>
    -- (n+1)m + (n+1) ≡ (nm + m) + (n+1) ≡ (nm + n) + (m+1)
    trans (ap (fun x => add x (succ n)) (succ_mul n m))
      (ap succ (trans (sym (add_assoc (mul n m) m n))
        (trans (ap (add (mul n m)) (add_comm m n)) (add_assoc (mul n m) n m))))

def mul_comm (n : Nat) : (m : Nat) → mul n m ≡ mul m n
  | .zero => sym (zero_mul n)
  | .succ m => trans (ap (fun x => add x n) (mul_comm n m)) (sym (succ_mul m n))

/-- Left distributivity. -/
def mul_add (n m : Nat) : (k : Nat) → mul n (add m k) ≡ add (mul n m) (mul n k)
  | .zero => refl _
  | .succ k =>
    trans (ap (fun x => add x n) (mul_add n m k)) (sym (add_assoc (mul n m) (mul n k) n))

/-- Right distributivity. -/
def add_mul (n m k : Nat) : mul (add n m) k ≡ add (mul n k) (mul m k) :=
  trans (mul_comm (add n m) k)
    (trans (mul_add k n m) (fun i => add (mul_comm k n i) (mul_comm k m i)))

def mul_assoc (a b : Nat) : (c : Nat) → mul a (mul b c) ≡ mul (mul a b) c
  | .zero => refl _
  | .succ c => trans (mul_add a (mul b c) b) (ap (fun x => add x (mul a b)) (mul_assoc a b c))

def two_mul (n : Nat) : mul 2 n ≡ add n n :=
  trans (succ_mul 1 n) (ap (fun x => add x n) (one_mul n))

/-! ## Decidable equality -/

/-- Decidable equality of natural numbers (agda/cubical: `discreteℕ`). -/
def decEq : Discrete Nat
  | .zero, .zero => .yes (refl _)
  | .zero, .succ _ => .no zero_ne_succ
  | .succ _, .zero => .no succ_ne_zero
  | .succ n, .succ m => Dec.map (ap succ) succ_inj (decEq n m)

/-- Boolean equality. -/
def beq (n m : Nat) : Bool := (decEq n m).toBool

end Nat

namespace Cubical

/-- `Nat` is discrete. -/
def discreteNat : Discrete Nat := Nat.decEq

/-- `Nat` is a set (Hedberg). -/
def isSetNat : isSet Nat := discreteToIsSet discreteNat

end Cubical
