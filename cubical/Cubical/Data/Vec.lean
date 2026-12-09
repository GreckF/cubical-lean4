/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Fin
import Cubical.Data.List

/-!
# Vectors

Lists of a given length, as an inductive family. Pattern matching unifies the length index
definitionally, so `head`, `tail`, `lookup`, `map` compute on constructors.
-/

open Cubical

universe u v w

/-- Lists of length `n`. -/
inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

namespace Vec
variable {A : Type u} {B : Type v}

def head {n : Nat} : Vec A (.succ n) → A
  | .cons a _ => a

def tail {n : Nat} : Vec A (.succ n) → Vec A n
  | .cons _ v => v

/-- Non-empty vectors are determined by their head and tail. -/
def eta {n : Nat} : (v : Vec A (.succ n)) → cons (head v) (tail v) ≡ v
  | .cons _ _ => refl _

def map {n : Nat} (f : A → B) : Vec A n → Vec B n
  | .nil => .nil
  | .cons a v => .cons (f a) (map f v)

def replicate (a : A) : (n : Nat) → Vec A n
  | .zero => .nil
  | .succ n => .cons a (replicate a n)

/-- The `i`-th element. -/
def lookup {n : Nat} : Vec A n → Fin n → A
  | .cons a _, .zero => a
  | .cons _ v, .succ i => lookup v i

def append {n m : Nat} : Vec A n → Vec A m → Vec A (Nat.add m n)
  | .nil, w => w
  | .cons a v, w => .cons a (append v w)

def zipWith {C : Type w} {n : Nat} (f : A → B → C) : Vec A n → Vec B n → Vec C n
  | .nil, .nil => .nil
  | .cons a v, .cons b w => .cons (f a b) (zipWith f v w)

def toList {n : Nat} : Vec A n → List A
  | .nil => .nil
  | .cons a v => .cons a (toList v)

def fromList : (l : List A) → Vec A (List.length l)
  | .nil => .nil
  | .cons a l => .cons a (fromList l)

/-- The vector of values of a function on `Fin n`. -/
def tabulate : {n : Nat} → (Fin n → A) → Vec A n
  | .zero, _ => .nil
  | .succ _, f => .cons (f .zero) (tabulate fun i => f (.succ i))

/-! ## Laws -/

def map_id {n : Nat} : (v : Vec A n) → map (fun a => a) v ≡ v
  | .nil => refl _
  | .cons a v => ap (cons a) (map_id v)

def map_comp {C : Type w} {n : Nat} (f : A → B) (g : B → C) :
    (v : Vec A n) → map g (map f v) ≡ map (fun a => g (f a)) v
  | .nil => refl _
  | .cons a v => ap (cons (g (f a))) (map_comp f g v)

def lookup_map {n : Nat} (f : A → B) : (v : Vec A n) → (i : Fin n) → lookup (map f v) i ≡ f (lookup v i)
  | .cons _ _, .zero => refl _
  | .cons _ v, .succ i => lookup_map f v i

def lookup_replicate (a : A) : {n : Nat} → (i : Fin n) → lookup (replicate a n) i ≡ a
  | _, .zero => refl _
  | _, .succ i => lookup_replicate a i

def lookup_tabulate : {n : Nat} → (f : Fin n → A) → (i : Fin n) → lookup (tabulate f) i ≡ f i
  | _, _, .zero => refl _
  | _, f, .succ i => lookup_tabulate (fun j => f (.succ j)) i

def tabulate_lookup {n : Nat} : (v : Vec A n) → tabulate (lookup v) ≡ v
  | .nil => refl _
  | .cons a v => ap (cons a) (tabulate_lookup v)

def length_toList {n : Nat} : (v : Vec A n) → List.length (toList v) ≡ n
  | .nil => refl _
  | .cons _ v => ap Nat.succ (length_toList v)

def toList_fromList : (l : List A) → toList (fromList l) ≡ l
  | .nil => refl _
  | .cons a l => ap (List.cons a) (toList_fromList l)

def toList_map {n : Nat} (f : A → B) : (v : Vec A n) → toList (map f v) ≡ List.map f (toList v)
  | .nil => refl _
  | .cons a v => ap (List.cons (f a)) (toList_map f v)

/-- Vectors of length `n` are functions on `Fin n`. -/
def finIso {n : Nat} : Iso (Vec A n) (Fin n → A) :=
  Iso.mk lookup tabulate (fun f => funExt (lookup_tabulate f)) tabulate_lookup

end Vec
