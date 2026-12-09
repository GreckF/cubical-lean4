/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Nat.Base

/-!
# Integers

As in agda/cubical's `Cubical.Data.Int`, the integers are the ordinary inductive type with
constructors `pos n` (for `n`) and `negsuc n` (for `-(n+1)`): every integer has exactly one
representation, so `Int` is discrete and a set without any quotient.

The successor and predecessor `sucInt`/`predInt` are mutually inverse (`Int.sucPred`,
`Int.predSuc`); the corresponding equivalence and the path `sucPathInt : Int ≡ Int` (used for the
universal cover of the circle) are in `Cubical.Data.Int.Properties`.
-/

open Cubical

/-- The integers: `pos n` is `n`, `negsuc n` is `-(n+1)`. -/
inductive Int : Type where
  | pos (n : Nat) : Int
  | negsuc (n : Nat) : Int

instance instOfNatInt (n : Nat) : OfNat Int n where
  ofNat := Int.pos n

namespace Int

/-- Successor. -/
def sucInt : Int → Int
  | pos n => pos (.succ n)
  | negsuc .zero => pos .zero
  | negsuc (.succ n) => negsuc n

/-- Predecessor. -/
def predInt : Int → Int
  | pos .zero => negsuc .zero
  | pos (.succ n) => pos n
  | negsuc n => negsuc (.succ n)

def sucPred : (z : Int) → sucInt (predInt z) ≡ z
  | pos .zero => refl _
  | pos (.succ _) => refl _
  | negsuc _ => refl _

def predSuc : (z : Int) → predInt (sucInt z) ≡ z
  | pos _ => refl _
  | negsuc .zero => refl _
  | negsuc (.succ _) => refl _

/-- Negation. -/
def neg : Int → Int
  | pos .zero => pos .zero
  | pos (.succ n) => negsuc n
  | negsuc n => pos (.succ n)

def negNeg : (z : Int) → neg (neg z) ≡ z
  | pos .zero => refl _
  | pos (.succ _) => refl _
  | negsuc _ => refl _

/-- `m + pos n`. -/
def addPos (m : Int) : Nat → Int
  | .zero => m
  | .succ n => sucInt (addPos m n)

/-- `m + negsuc n`. -/
def addNegsuc (m : Int) : Nat → Int
  | .zero => predInt m
  | .succ n => predInt (addNegsuc m n)

/-- Addition, by iterating `sucInt` or `predInt` on the first argument. -/
def add (m : Int) : Int → Int
  | pos n => addPos m n
  | negsuc n => addNegsuc m n

/-- Subtraction. -/
def sub (m n : Int) : Int := add m (neg n)

/-- `m * pos n`. -/
def mulPos (m : Int) : Nat → Int
  | .zero => pos .zero
  | .succ n => add (mulPos m n) m

/-- Multiplication: `m * pos n` by repeated addition, `m * negsuc n = -(m * pos (n+1))`. -/
def mul (m : Int) : Int → Int
  | pos n => mulPos m n
  | negsuc n => neg (mulPos m (.succ n))

/-- Absolute value. -/
def abs : Int → Nat
  | pos n => n
  | negsuc n => .succ n

/-- The sign: `true` for nonnegative integers. -/
def isNonNeg : Int → Bool
  | pos _ => .true
  | negsuc _ => .false

/-- `pos n - pos m` as an integer. -/
def natSub : Nat → Nat → Int
  | n, .zero => pos n
  | n, .succ m => predInt (natSub n m)

/-! ## Constructors -/

def pos_inj {n m : Nat} (h : pos n ≡ pos m) : n ≡ m := Int.pos.inj h

def negsuc_inj {n m : Nat} (h : negsuc n ≡ negsuc m) : n ≡ m := Int.negsuc.inj h

def pos_ne_negsuc {n m : Nat} (h : pos n ≡ negsuc m) : Empty := Int.noConfusion h

def negsuc_ne_pos {n m : Nat} (h : negsuc n ≡ pos m) : Empty := Int.noConfusion h

/-- Decidable equality of integers. -/
def decEq : Discrete Int
  | pos n, pos m => Dec.map (ap pos) pos_inj (Nat.decEq n m)
  | pos _, negsuc _ => .no pos_ne_negsuc
  | negsuc _, pos _ => .no negsuc_ne_pos
  | negsuc n, negsuc m => Dec.map (ap negsuc) negsuc_inj (Nat.decEq n m)

/-! ## Addition -/

def add_zero (z : Int) : add z 0 ≡ z := refl z

def add_one (z : Int) : add z 1 ≡ sucInt z := refl _

def add_negOne (z : Int) : add z (negsuc .zero) ≡ predInt z := refl _

def sucInt_addPos (m : Int) : (n : Nat) → sucInt (addPos m n) ≡ addPos (sucInt m) n
  | .zero => refl _
  | .succ n => ap sucInt (sucInt_addPos m n)

def predInt_addNegsuc (m : Int) : (n : Nat) → predInt (addNegsuc m n) ≡ addNegsuc (predInt m) n
  | .zero => refl _
  | .succ n => ap predInt (predInt_addNegsuc m n)

def predInt_addPos (m : Int) : (n : Nat) → predInt (addPos m n) ≡ addPos (predInt m) n
  | .zero => refl _
  | .succ n =>
    trans (predSuc (addPos m n))
      (trans (sym (sucPred (addPos m n))) (ap sucInt (predInt_addPos m n)))

def sucInt_addNegsuc (m : Int) : (n : Nat) → sucInt (addNegsuc m n) ≡ addNegsuc (sucInt m) n
  | .zero => trans (sucPred m) (sym (predSuc m))
  | .succ n =>
    trans (sucPred (addNegsuc m n))
      (trans (sym (predSuc (addNegsuc m n))) (ap predInt (sucInt_addNegsuc m n)))

/-- `sucInt` commutes with addition on the left. -/
def sucInt_add (m : Int) : (n : Int) → sucInt (add m n) ≡ add (sucInt m) n
  | pos n => sucInt_addPos m n
  | negsuc n => sucInt_addNegsuc m n

/-- `predInt` commutes with addition on the left. -/
def predInt_add (m : Int) : (n : Int) → predInt (add m n) ≡ add (predInt m) n
  | pos n => predInt_addPos m n
  | negsuc n => predInt_addNegsuc m n

/-- `sucInt` on the right. -/
def add_sucInt (m : Int) : (n : Int) → add m (sucInt n) ≡ sucInt (add m n)
  | pos _ => refl _
  | negsuc .zero => sym (sucPred m)
  | negsuc (.succ n) => sym (sucPred (addNegsuc m n))

/-- `predInt` on the right. -/
def add_predInt (m : Int) : (n : Int) → add m (predInt n) ≡ predInt (add m n)
  | pos .zero => refl _
  | pos (.succ n) => sym (predSuc (addPos m n))
  | negsuc _ => refl _

def zero_addPos : (n : Nat) → addPos 0 n ≡ pos n
  | .zero => refl _
  | .succ n => ap sucInt (zero_addPos n)

def zero_addNegsuc : (n : Nat) → addNegsuc 0 n ≡ negsuc n
  | .zero => refl _
  | .succ n => ap predInt (zero_addNegsuc n)

def zero_add : (z : Int) → add 0 z ≡ z
  | pos n => zero_addPos n
  | negsuc n => zero_addNegsuc n

def addPos_comm (m : Int) : (n : Nat) → addPos m n ≡ add (pos n) m
  | .zero => sym (zero_add m)
  | .succ n => trans (ap sucInt (addPos_comm m n)) (sucInt_add (pos n) m)

def addNegsuc_comm (m : Int) : (n : Nat) → addNegsuc m n ≡ add (negsuc n) m
  | .zero => trans (ap predInt (sym (zero_add m))) (predInt_add 0 m)
  | .succ n => trans (ap predInt (addNegsuc_comm m n)) (predInt_add (negsuc n) m)

/-- Commutativity of addition. -/
def add_comm (m : Int) : (n : Int) → add m n ≡ add n m
  | pos n => addPos_comm m n
  | negsuc n => addNegsuc_comm m n

def add_assocPos (a b : Int) : (n : Nat) → add a (addPos b n) ≡ addPos (add a b) n
  | .zero => refl _
  | .succ n => trans (add_sucInt a (addPos b n)) (ap sucInt (add_assocPos a b n))

def add_assocNegsuc (a b : Int) : (n : Nat) → add a (addNegsuc b n) ≡ addNegsuc (add a b) n
  | .zero => add_predInt a b
  | .succ n => trans (add_predInt a (addNegsuc b n)) (ap predInt (add_assocNegsuc a b n))

/-- Associativity of addition. -/
def add_assoc (a b : Int) : (c : Int) → add a (add b c) ≡ add (add a b) c
  | pos n => add_assocPos a b n
  | negsuc n => add_assocNegsuc a b n

private def posSucAddNegsuc : (n : Nat) → addNegsuc (pos (.succ n)) n ≡ 0
  | .zero => refl _
  | .succ n => trans (predInt_addNegsuc (pos (.succ (.succ n))) n) (posSucAddNegsuc n)

private def negsucAddPosSuc : (n : Nat) → addPos (negsuc n) (.succ n) ≡ 0
  | .zero => refl _
  | .succ n => trans (sucInt_addPos (negsuc (.succ n)) (.succ n)) (negsucAddPosSuc n)

/-- `z + (-z) ≡ 0`. -/
def add_neg_self : (z : Int) → add z (neg z) ≡ 0
  | pos .zero => refl _
  | pos (.succ n) => posSucAddNegsuc n
  | negsuc n => negsucAddPosSuc n

/-- `-z + z ≡ 0`. -/
def neg_add_self (z : Int) : add (neg z) z ≡ 0 := trans (add_comm (neg z) z) (add_neg_self z)

/-- `sucInt` is addition of one. -/
def sucInt_eq_add_one (z : Int) : sucInt z ≡ add z 1 := refl _

end Int

namespace Cubical

/-- `Int` is discrete. -/
def discreteInt : Discrete Int := Int.decEq

/-- `Int` is a set (Hedberg). -/
def isSetInt : isSet Int := discreteToIsSet discreteInt

end Cubical
