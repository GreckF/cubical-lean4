/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Nat.Base
import Cubical.Foundations.SigmaPath

/-!
# Order on the natural numbers

As in agda/cubical, `m ≤ n` is the `Type`-valued relation `Σ k, k + m ≡ n` (written `Nat.le m n`),
and `m < n` is `succ m ≤ n`. The witness `k` is unique, so `le` is a proposition (`Nat.isProp_le`).
-/

open Cubical

namespace Nat

/-- `m ≤ n`: some `k` with `k + m ≡ n`. -/
def le (m n : Nat) : Type := Sigma (fun (k : Nat) => add k m ≡ n)

/-- `m < n`. -/
def lt (m n : Nat) : Type := le (succ m) n

/-- The witness of `m ≤ n` is unique: `le m n` is a proposition. -/
def isProp_le {m n : Nat} : isProp (le m n) := fun x y =>
  sigmaEqProp (fun k => isSetNat (add k m) n) (add_right_cancel m (trans x.snd (sym y.snd)))

def zero_le (n : Nat) : le zero n := Sigma.mk n (refl n)

def le_refl (n : Nat) : le n n := Sigma.mk zero (zero_add n)

def le_succ_self (n : Nat) : le n (succ n) := Sigma.mk 1 (trans (succ_add zero n) (ap succ (zero_add n)))

def lt_succ_self (n : Nat) : lt n (succ n) := le_refl (succ n)

def le_trans {m n k : Nat} : le m n → le n k → le m k
  | ⟨a, p⟩, ⟨b, q⟩ => Sigma.mk (add b a) (trans (sym (add_assoc b a m)) (trans (ap (add b) p) q))

def succ_le_succ {m n : Nat} : le m n → le (succ m) (succ n)
  | ⟨k, p⟩ => Sigma.mk k (ap succ p)

def le_of_succ_le_succ {m n : Nat} : le (succ m) (succ n) → le m n
  | ⟨k, p⟩ => Sigma.mk k (succ_inj p)

def le_succ_of_le {m n : Nat} (h : le m n) : le m (succ n) := le_trans h (le_succ_self n)

def le_of_lt {m n : Nat} (h : lt m n) : le m n := le_trans (le_succ_self m) h

def lt_of_lt_of_le {m n k : Nat} (h : lt m n) (h' : le n k) : lt m k := le_trans h h'

def lt_of_le_of_lt {m n k : Nat} (h : le m n) (h' : lt n k) : lt m k := le_trans (succ_le_succ h) h'

def le_add_left (m n : Nat) : le m (add n m) := Sigma.mk n (refl _)

def le_add_right (m n : Nat) : le m (add m n) := Sigma.mk n (add_comm n m)

def not_succ_le_zero (n : Nat) : Not (le (succ n) zero)
  | ⟨_, p⟩ => succ_ne_zero p

def not_lt_zero (n : Nat) : Not (lt n zero) := not_succ_le_zero n

/-- `<` is irreflexive (agda/cubical: `¬m<m`). -/
def lt_irrefl (n : Nat) : Not (lt n n)
  | ⟨k, p⟩ => succ_ne_zero (add_eq_self n (trans (succ_add k n) p))

def le_zero {n : Nat} : le n zero → n ≡ zero
  | ⟨_, p⟩ => add_eq_zero_right _ p

def le_antisymm {m n : Nat} : le m n → le n m → m ≡ n
  | ⟨a, p⟩, ⟨b, q⟩ =>
    let hba : add b a ≡ zero :=
      add_eq_self m (trans (sym (add_assoc b a m)) (trans (ap (add b) p) q))
    let ha : a ≡ zero := add_eq_zero_right a hba
    trans (sym (zero_add m)) (trans (ap (fun x => add x m) (sym ha)) p)

def not_lt_of_le {m n : Nat} (h : le m n) (h' : lt n m) : Empty :=
  lt_irrefl n (lt_of_lt_of_le h' h)

/-- Decidability of `≤`. -/
def decLe : (m n : Nat) → Dec (le m n)
  | .zero, n => .yes (zero_le n)
  | .succ m, .zero => .no (not_succ_le_zero m)
  | .succ m, .succ n => Dec.map succ_le_succ le_of_succ_le_succ (decLe m n)

/-- Decidability of `<`. -/
def decLt (m n : Nat) : Dec (lt m n) := decLe (succ m) n

/-- Boolean `≤`. -/
def ble (m n : Nat) : Bool := (decLe m n).toBool

/-- The trichotomy of two natural numbers. -/
inductive Trichotomy (m n : Nat) : Type where
  | lt (h : Nat.lt m n) : Trichotomy m n
  | eq (h : m ≡ n) : Trichotomy m n
  | gt (h : Nat.lt n m) : Trichotomy m n

def Trichotomy.succ {m n : Nat} : Trichotomy m n → Trichotomy (Nat.succ m) (Nat.succ n)
  | .lt h => .lt (succ_le_succ (m := Nat.succ m) (n := n) h)
  | .eq h => .eq (ap Nat.succ h)
  | .gt h => .gt (succ_le_succ (m := Nat.succ n) (n := m) h)

/-- Any two natural numbers are comparable (agda/cubical: `_≟_`). -/
def compare : (m n : Nat) → Trichotomy m n
  | .zero, .zero => .eq (refl _)
  | .zero, .succ n => .lt (succ_le_succ (zero_le n))
  | .succ m, .zero => .gt (succ_le_succ (zero_le m))
  | .succ m, .succ n => (compare m n).succ

end Nat
