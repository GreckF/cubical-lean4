prelude
import Cubical.Prelude

/-! Pattern matching in cubical mode on ordinary inductive types: `match`, equations, nested and
multiple patterns, literals, structural recursion compiled to the recursor. -/

open Cubical

universe u

def notb : Bool → Bool
  | .true => .false
  | .false => .true

#print notb
#reduce notb Bool.true

def pred' (n : Nat) : Nat := match n with
  | .zero => .zero
  | .succ k => k

#reduce pred' 5

-- nested patterns, literals and wildcards
def isTwo : Nat → Bool
  | 2 => .true
  | _ => .false

#reduce isTwo 2
#reduce isTwo 3

-- multiple scrutinees, anonymous constructors and tuples
def xor : Bool → Bool → Bool
  | .true, .false => .true
  | .false, .true => .true
  | _, _ => .false

#reduce xor Bool.true Bool.false
#reduce xor Bool.true Bool.true

def swap {A B : Type u} : Prod A B → Prod B A
  | ⟨a, b⟩ => (b, a)

#reduce fun (a b : Nat) => swap (Prod.mk a b)

def fstOpt {A : Type u} : Option (Prod A A) → Option A
  | .some (a, _) => .some a
  | .none => .none

-- structural recursion (the recursive call becomes an inductive hypothesis)
def add : Nat → Nat → Nat
  | n, .zero => n
  | n, .succ m => .succ (add n m)

#print add
#reduce add 2 3

-- recursion on the first argument, the second argument varies
def addAcc : Nat → Nat → Nat
  | .zero, m => m
  | .succ n, m => addAcc n (.succ m)

#reduce addAcc 2 3

def len {A : Type u} : List A → Nat
  | .nil => 0
  | .cons _ xs => .succ (len xs)

#reduce len (List.cons Bool.true (List.cons Bool.false List.nil))

def map {A B : Type u} (f : A → B) : List A → List B
  | .nil => .nil
  | .cons x xs => .cons (f x) (map f xs)

#reduce map notb (List.cons Bool.true (List.cons Bool.false List.nil))

-- recursion through a `match` that is the body of the definition
def double (n : Nat) : Nat := match n with
  | .zero => .zero
  | .succ k => .succ (.succ (double k))

#reduce double 3

-- `nomatch` on an empty type
def Empty.elim' {A : Type u} (e : Empty) : A := nomatch e

-- dependent result type
def P : Bool → Type
  | .true => Nat
  | .false => Bool

def dep : (b : Bool) → P b
  | .true => (3 : Nat)
  | .false => Bool.true

#reduce dep Bool.true

-- the result type is inferred when there is no expected type
#reduce (match Nat.succ Nat.zero with | .zero => Bool.true | .succ _ => Bool.false)
