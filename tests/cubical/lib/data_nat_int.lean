prelude
import Cubical.Data

/-! Library tests for `Cubical.Data`: booleans, natural numbers and integers (arithmetic laws,
decidable equality, Hedberg, the successor path of the integers). -/

open Cubical

/-! Arithmetic computes -/

#reduce Nat.add 2 3
#reduce Nat.mul 3 4
#reduce Nat.factorial 5
#reduce Nat.sub 7 3
#reduce Nat.sub 3 7
#reduce Nat.pow 2 10
#reduce Nat.min 3 5
#reduce Nat.max 3 5
-- the laws are paths that compute on closed terms
#reduce Nat.add_comm 2 3
#reduce Nat.mul_comm 2 3

/-! Decisions compute to `yes`/`no` -/

#reduce Nat.decEq 3 3
#reduce Nat.beq 3 4
#reduce (Nat.decLe 2 5).toBool
#reduce (Nat.decLt 5 5).toBool
#reduce Nat.ble 5 2
#reduce Bool.decEq Bool.true Bool.false
#reduce (Int.decEq (Int.negsuc 1) (Int.negsuc 1)).toBool
#reduce (Int.decEq (Int.pos 0) (Int.negsuc 0)).toBool

-- the order: `2 ≤ 5` witnessed by `3`
#reduce (Nat.le_trans (Nat.le_succ_self 2) (Nat.le_add_left 3 2)).fst

/-! Booleans -/

example (b : Bool) : Bool.not (Bool.not b) ≡ b := Bool.notnot b
example : Not (Bool.true ≡ Bool.false) := Bool.true_ne_false
example : isSet Bool := isSetBool

/-! Natural numbers -/

example : isSet Nat := isSetNat
example (n : Nat) : Not (Nat.zero ≡ Nat.succ n) := Nat.zero_ne_succ
example (a b c : Nat) : Nat.mul a (Nat.add b c) ≡ Nat.add (Nat.mul a b) (Nat.mul a c) := Nat.mul_add a b c
example (a b c : Nat) : Nat.mul a (Nat.mul b c) ≡ Nat.mul (Nat.mul a b) c := Nat.mul_assoc a b c
example (n : Nat) : Not (Nat.lt n n) := Nat.lt_irrefl n

/-! Integers -/

#reduce Int.add (Int.negsuc 2) (Int.pos 7)
#reduce Int.add (Int.pos 2) (Int.negsuc 7)
#reduce Int.mul (Int.negsuc 2) (Int.negsuc 3)
#reduce Int.neg (Int.pos 3)
#reduce Int.sub 2 5

example (a b : Int) : Int.add a b ≡ Int.add b a := Int.add_comm a b
example (z : Int) : Int.add z (Int.neg z) ≡ 0 := Int.add_neg_self z
example : isSet Int := isSetInt

-- transport along `sucPathInt : Int ≡ Int` (univalence) computes to the successor
#reduce transport sucPathInt (Int.negsuc 2)
#reduce transport sucPathInt (Int.pos 2)
#reduce transport (sym sucPathInt) (Int.pos 0)
#reduce transport (trans sucPathInt (trans sucPathInt sucPathInt)) (Int.negsuc 1)

/-! Negative tests -/

-- `2 + 2` is not `5`
example : Nat.add 2 2 ≡ 5 := refl _
-- the successor path is not reflexivity
example : transport sucPathInt (Int.pos 0) ≡ Int.pos 0 := refl _
