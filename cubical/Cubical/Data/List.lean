/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Nat.Base
import Cubical.Data.Option
import Cubical.Data.Prod

/-!
# Lists

`List`, `List.append`, `List.length` and `List.map` are defined in the prelude. Here: more
operations, their laws as paths, injectivity and disjointness of the constructors, the
characterisation of paths (encode–decode) with `isSetList`, and decidable equality.
-/

open Cubical

universe u v w

namespace List
variable {A : Type u} {B : Type v}

/-- A one-element list. -/
def singleton (a : A) : List A := .cons a .nil

/-- Right fold. -/
def foldr (f : A → B → B) (b : B) : List A → B
  | .nil => b
  | .cons a l => f a (foldr f b l)

/-- Left fold. -/
def foldl (f : B → A → B) : B → List A → B
  | b, .nil => b
  | b, .cons a l => foldl f (f b a) l

/-- Reverse. -/
def reverse : List A → List A
  | .nil => .nil
  | .cons a l => append (reverse l) (singleton a)

/-- Append an element at the end. -/
def concat (l : List A) (a : A) : List A := append l (singleton a)

/-- Join a list of lists. -/
def join : List (List A) → List A
  | .nil => .nil
  | .cons l ls => append l (join ls)

/-- The `n`-th element. -/
def get? : List A → Nat → Option A
  | .nil, _ => .none
  | .cons a _, .zero => .some a
  | .cons _ l, .succ n => get? l n

/-- `n` copies of `a`. -/
def replicate (n : Nat) (a : A) : List A := Nat.rec (motive := fun _ => List A) .nil (fun _ l => .cons a l) n

def head? : List A → Option A
  | .nil => .none
  | .cons a _ => .some a

def tail : List A → List A
  | .nil => .nil
  | .cons _ l => l

/-- Filter by a boolean predicate. -/
def filter (p : A → Bool) : List A → List A
  | .nil => .nil
  | .cons a l => Bool.ite (p a) (.cons a (filter p l)) (filter p l)

def zip : List A → List B → List (Prod A B)
  | .nil, _ => .nil
  | .cons _ _, .nil => .nil
  | .cons a l, .cons b k => .cons (a, b) (zip l k)

/-- The sum of a list of natural numbers. -/
def sum (l : List Nat) : Nat := foldr Nat.add 0 l

/-! ## Laws -/

def nil_append (l : List A) : append .nil l ≡ l := refl l

def cons_append (a : A) (l k : List A) : append (.cons a l) k ≡ .cons a (append l k) := refl _

def append_nil : (l : List A) → append l .nil ≡ l
  | .nil => refl _
  | .cons a l => ap (List.cons a) (append_nil l)

def append_assoc : (l k m : List A) → append (append l k) m ≡ append l (append k m)
  | .nil, _, _ => refl _
  | .cons a l, k, m => ap (List.cons a) (append_assoc l k m)

def length_append : (l k : List A) → length (append l k) ≡ Nat.add (length k) (length l)
  | .nil, _ => refl _
  | .cons _ l, k => ap Nat.succ (length_append l k)

def map_id : (l : List A) → map (fun a => a) l ≡ l
  | .nil => refl _
  | .cons a l => ap (List.cons a) (map_id l)

def map_comp {C : Type w} (f : A → B) (g : B → C) :
    (l : List A) → map g (map f l) ≡ map (fun a => g (f a)) l
  | .nil => refl _
  | .cons a l => ap (List.cons (g (f a))) (map_comp f g l)

def map_append (f : A → B) : (l k : List A) → map f (append l k) ≡ append (map f l) (map f k)
  | .nil, _ => refl _
  | .cons a l, k => ap (List.cons (f a)) (map_append f l k)

def length_map (f : A → B) : (l : List A) → length (map f l) ≡ length l
  | .nil => refl _
  | .cons _ l => ap Nat.succ (length_map f l)

def length_reverse : (l : List A) → length (reverse l) ≡ length l
  | .nil => refl _
  | .cons a l => trans (length_append (reverse l) (singleton a))
      (trans (Nat.succ_add 0 (length (reverse l)))
        (ap Nat.succ (trans (Nat.zero_add _) (length_reverse l))))

def reverse_append : (l k : List A) → reverse (append l k) ≡ append (reverse k) (reverse l)
  | .nil, k => sym (append_nil (reverse k))
  | .cons a l, k =>
    trans (ap (fun x => append x (singleton a)) (reverse_append l k))
      (append_assoc (reverse k) (reverse l) (singleton a))

def reverse_reverse : (l : List A) → reverse (reverse l) ≡ l
  | .nil => refl _
  | .cons a l => trans (reverse_append (reverse l) (singleton a))
      (ap (List.cons a) (reverse_reverse l))

def length_replicate (a : A) : (n : Nat) → length (replicate n a) ≡ n
  | .zero => refl _
  | .succ n => ap Nat.succ (length_replicate a n)

def foldr_append (f : A → B → B) (b : B) : (l k : List A) →
    foldr f b (append l k) ≡ foldr f (foldr f b k) l
  | .nil, _ => refl _
  | .cons a l, k => ap (f a) (foldr_append f b l k)

/-! ## Constructors -/

def cons_inj₁ {a b : A} {l k : List A} (h : List.cons a l ≡ List.cons b k) : a ≡ b :=
  (List.cons.inj h).fst

def cons_inj₂ {a b : A} {l k : List A} (h : List.cons a l ≡ List.cons b k) : l ≡ k :=
  (List.cons.inj h).snd

def nil_ne_cons {a : A} {l : List A} (h : List.nil ≡ List.cons a l) : Empty :=
  List.noConfusion h PUnit.unit

def cons_ne_nil {a : A} {l : List A} (h : List.cons a l ≡ List.nil) : Empty :=
  List.noConfusion h PUnit.unit

/-! ## Paths -/

/-- The code of paths in `List A`: pointwise paths. -/
def Cover : List A → List A → Type u
  | .nil, .nil => PUnit
  | .nil, .cons _ _ => ULift Empty
  | .cons _ _, .nil => ULift Empty
  | .cons a l, .cons b k => Prod (a ≡ b) (Cover l k)

def coverRefl : (l : List A) → Cover l l
  | .nil => PUnit.unit
  | .cons a l => (refl a, coverRefl l)

def encode (l k : List A) (p : l ≡ k) : Cover l k := subst (Cover l) p (coverRefl l)

def decode : (l k : List A) → Cover l k → l ≡ k
  | .nil, .nil, _ => refl _
  | .nil, .cons _ _, c => Empty.elim c.down
  | .cons _ _, .nil, c => Empty.elim c.down
  | .cons _ l, .cons _ k, c => fun i => List.cons (c.fst i) (decode l k c.snd i)

def decodeRefl : (l : List A) → decode l l (coverRefl l) ≡ refl l
  | .nil => refl _
  | .cons a l => fun j i => List.cons a (decodeRefl l j i)

def decodeEncode (l k : List A) (p : l ≡ k) : decode l k (encode l k p) ≡ p :=
  J (fun k p => decode l k (encode l k p) ≡ p)
    (trans (ap (decode l l) (substRefl (Cover l) (coverRefl l))) (decodeRefl l)) p

end List

namespace Cubical

/-- Lists over a set form a set. -/
def isSetList {A : Type u} (h : isSet A) : isSet (List A) := fun l k =>
  isPropRetract (List.encode l k) (List.decode l k) (List.decodeEncode l k) (coverIsProp l k)
where
  coverIsProp : (l k : List A) → isProp (List.Cover l k)
    | .nil, .nil, _, _ => refl _
    | .nil, .cons _ _, c, _ => Empty.elim c.down
    | .cons _ _, .nil, c, _ => Empty.elim c.down
    | .cons a l, .cons b k, c, d => isPropProd (h a b) (fun x y => coverIsProp l k x y) c d

/-- Decidable equality of lists. -/
def discreteList {A : Type u} (d : Discrete A) : Discrete (List A)
  | .nil, .nil => .yes (refl _)
  | .nil, .cons _ _ => .no List.nil_ne_cons
  | .cons _ _, .nil => .no List.cons_ne_nil
  | .cons a l, .cons b k =>
    Dec.map (fun (h : Prod (a ≡ b) (l ≡ k)) => fun i => List.cons (h.fst i) (h.snd i))
      (fun h => (List.cons_inj₁ h, List.cons_inj₂ h)) (Dec.prod (d a b) (discreteList d l k))

end Cubical
