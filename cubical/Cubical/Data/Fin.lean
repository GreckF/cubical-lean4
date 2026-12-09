/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Nat.Order
import Cubical.Data.Option

/-!
# Finite types

`Fin n` is the inductive family with `zero : Fin (n+1)` and `succ : Fin n → Fin (n+1)` (agda/cubical
uses `Σ k, k < n`; the inductive family computes better with pattern matching, whose index
unification is definitional here). `Fin (n+1) ≃ Option (Fin n)`, `Fin 0` is empty, `Fin n` is
discrete and a set, and `toNat` lands below `n`.
-/

open Cubical

universe u

/-- The type of `n` elements. -/
inductive Fin : Nat → Type where
  | zero {n : Nat} : Fin (.succ n)
  | succ {n : Nat} (i : Fin n) : Fin (.succ n)

namespace Fin

/-- The underlying natural number. -/
def toNat {n : Nat} : Fin n → Nat
  | .zero => .zero
  | .succ i => .succ (toNat i)

/-- `Fin 0` is empty. -/
def elim0 {A : Type u} : Fin 0 → A := fun i => nomatch i

/-- The largest element of `Fin (n+1)`. -/
def last : (n : Nat) → Fin (.succ n)
  | .zero => .zero
  | .succ n => .succ (last n)

/-- The inclusion `Fin n → Fin (n+1)` (same number). -/
def castSucc {n : Nat} : Fin n → Fin (.succ n)
  | .zero => .zero
  | .succ i => .succ (castSucc i)

/-- The element `k` of `Fin n`, given `k < n`. -/
def ofLt : (k n : Nat) → Nat.lt k n → Fin n
  | _, .zero, h => Empty.elim (Nat.not_lt_zero _ h)
  | .zero, .succ _, _ => .zero
  | .succ k, .succ n, h => .succ (ofLt k n (Nat.le_of_succ_le_succ h))

/-- `toNat i < n`. -/
def toNat_lt {n : Nat} : (i : Fin n) → Nat.lt (toNat i) n
  | .zero => Nat.succ_le_succ (Nat.zero_le _)
  | .succ i => Nat.succ_le_succ (toNat_lt i)

def toNat_castSucc {n : Nat} : (i : Fin n) → toNat (castSucc i) ≡ toNat i
  | .zero => refl _
  | .succ i => ap Nat.succ (toNat_castSucc i)

def toNat_last : (n : Nat) → toNat (last n) ≡ n
  | .zero => refl _
  | .succ n => ap Nat.succ (toNat_last n)

/-! ## Constructors -/

def zero_ne_succ {n : Nat} {i : Fin n} (h : Fin.zero ≡ Fin.succ i) : Empty := Fin.noConfusion h

def succ_ne_zero {n : Nat} {i : Fin n} (h : Fin.succ i ≡ Fin.zero) : Empty := Fin.noConfusion h

/-- `succ` is injective (the path between the indices is trivial since `Nat` is a set). -/
def succ_inj {n : Nat} {i j : Fin n} (h : Fin.succ i ≡ Fin.succ j) : i ≡ j :=
  subst (fun (t : n ≡ n) => PathP (fun k => Fin (t k)) i j)
    (isSetNat n n (Fin.succ.inj h).fst (refl n)) (Fin.succ.inj h).snd

/-- Decidable equality. -/
def decEq : {n : Nat} → Discrete (Fin n)
  | _, .zero, .zero => .yes (refl _)
  | _, .zero, .succ _ => .no zero_ne_succ
  | _, .succ _, .zero => .no succ_ne_zero
  | _, .succ i, .succ j => Dec.map (ap Fin.succ) succ_inj (decEq i j)

/-! ## `Fin (n+1) ≃ Option (Fin n)` -/

def toOption {n : Nat} : Fin (.succ n) → Option (Fin n)
  | .zero => .none
  | .succ i => .some i

def fromOption {n : Nat} : Option (Fin n) → Fin (.succ n)
  | .none => .zero
  | .some i => .succ i

def toOption_fromOption {n : Nat} : (x : Option (Fin n)) → toOption (fromOption x) ≡ x
  | .none => refl _
  | .some _ => refl _

def fromOption_toOption {n : Nat} : (i : Fin (.succ n)) → fromOption (toOption i) ≡ i
  | .zero => refl _
  | .succ _ => refl _

def optionIso {n : Nat} : Iso (Fin (.succ n)) (Option (Fin n)) :=
  Iso.mk toOption fromOption toOption_fromOption fromOption_toOption

/-- `Fin 0 ≃ Empty`. -/
def emptyIso : Iso (Fin 0) Empty := Iso.mk elim0 Empty.elim (fun e => Empty.elim e) (fun i => elim0 i)

end Fin

namespace Cubical

def discreteFin {n : Nat} : Discrete (Fin n) := Fin.decEq

def isSetFin {n : Nat} : isSet (Fin n) := discreteToIsSet discreteFin

end Cubical
