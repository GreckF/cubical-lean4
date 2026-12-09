/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Transport

/-!
# Homotopy levels

`isContr` (Prelude), `isProp`, `isSet`, `isGroupoid` and `isOfHLevel n`, with
`isOfHLevel 0 = isContr`, `isOfHLevel 1 = isProp`, `isOfHLevel (n + 2) A = (x y : A) →
isOfHLevel (n + 1) (x ≡ y)` (definitionally). Closure under paths, `Π`, `Σ` (see
`Cubical.Foundations.SigmaPath` for `Σ`) and retracts.
-/

universe u v w

namespace Cubical

/-- Propositions: any two elements are equal. -/
def isProp (A : Type u) : Type u := (x y : A) → x ≡ y

/-- Sets: any two parallel paths are equal. -/
def isSet (A : Type u) : Type u := (x y : A) → isProp (x ≡ y)

/-- Groupoids. -/
def isGroupoid (A : Type u) : Type u := (x y : A) → isSet (x ≡ y)

/-- 2-groupoids. -/
def is2Groupoid (A : Type u) : Type u := (x y : A) → isGroupoid (x ≡ y)

/-- `isOfHLevelSucc n` is `isOfHLevel (n + 1)`: `isProp` at `0`. -/
def isOfHLevelSucc : Nat → Type u → Type u
  | .zero, A => isProp A
  | .succ n, A => (x y : A) → isOfHLevelSucc n (x ≡ y)

/-- `A` has homotopy level `n` (`0`: contractible, `1`: proposition, `2`: set, ...). -/
def isOfHLevel : Nat → Type u → Type u
  | .zero, A => isContr A
  | .succ n, A => isOfHLevelSucc n A

/-- Types of homotopy level `n`. -/
def HLevel (n : Nat) : Type (u + 1) := Sigma (fun (A : Type u) => isOfHLevel n A)

/-- Propositions as a type. -/
abbrev hProp : Type (u + 1) := HLevel.{u} 1

/-- Sets as a type. -/
abbrev hSet : Type (u + 1) := HLevel.{u} 2

section
variable {A : Type u}

example : isOfHLevel 1 A ≡ isProp A := refl _
example : isOfHLevel 2 A ≡ isSet A := refl _
example : isOfHLevel 3 A ≡ isGroupoid A := refl _

/-! ## Contractible types and propositions -/

/-- A contractible type is a proposition. -/
def isContrToIsProp (h : isContr A) : isProp A :=
  fun x y => trans (sym (h.snd x)) (h.snd y)

/-- An inhabited proposition is contractible. -/
def isPropToIsContr (h : isProp A) (a : A) : isContr A :=
  Sigma.mk a (fun y => h a y)

/-- A family of propositions over the interval gives dependent paths. -/
def isPropToPathP {B : I → Type v} (h : (i : I) → isProp (B i)) (b0 : B i0) (b1 : B i1) :
    PathP B b0 b1 :=
  fun i => h i (coe B i0 i b0) (coe B i1 i b1) i

/-- A proposition is a set. -/
def isPropToIsSet (h : isProp A) : isSet A :=
  fun a b p q => fun j i =>
    hcom i0 i1 (fun k => [i = 0 ↦ h a a k, i = 1 ↦ h a b k, j = 0 ↦ h a (p i) k,
      j = 1 ↦ h a (q i) k]) (inS a)

/-- Being a proposition is a proposition. -/
def isPropIsProp : isProp (isProp A) :=
  fun f g => fun i a b => isPropToIsSet f a b (f a b) (g a b) i

/-- Being contractible is a proposition. -/
def isPropIsContr : isProp (isContr A) :=
  fun c0 c1 => fun j =>
    Sigma.mk (c0.snd c1.fst j) (fun y => fun i =>
      hcom i0 i1 (fun k => [i = 0 ↦ c0.snd (c0.snd c1.fst j) k, i = 1 ↦ c0.snd y k,
        j = 0 ↦ c0.snd (c0.snd y i) k, j = 1 ↦ c0.snd (c1.snd y i) k]) (inS c0.fst))

/-- Being a set is a proposition. -/
def isPropIsSet : isProp (isSet A) :=
  fun f g => fun i a b => isPropIsProp (f a b) (g a b) i

/-- Paths in a contractible type are contractible. -/
def isContrPath (h : isContr A) (x y : A) : isContr (x ≡ y) :=
  Sigma.mk (isContrToIsProp h x y) (fun p => isPropToIsSet (isContrToIsProp h) x y _ p)

/-- A type is a proposition iff its path types are contractible. -/
def isPropToIsContrPath (h : isProp A) (x y : A) : isContr (x ≡ y) :=
  Sigma.mk (h x y) (fun p => isPropToIsSet h x y _ p)

/-- A type with contractible path types is a proposition. -/
def isContrPathToIsProp (h : (x y : A) → isContr (x ≡ y)) : isProp A :=
  fun x y => (h x y).fst

/-- A set is a groupoid. -/
def isSetToIsGroupoid (h : isSet A) : isGroupoid A :=
  fun x y => isPropToIsSet (h x y)

/-- Squares in a set. -/
def isSetToSquare (h : isSet A) {a₀₀ a₀₁ a₁₀ a₁₁ : A} (p : a₀₀ ≡ a₀₁) (q : a₁₀ ≡ a₁₁)
    (r : a₀₀ ≡ a₁₀) (s : a₀₁ ≡ a₁₁) : Square p q r s :=
  fun i => isPropToPathP (B := fun i => r i ≡ s i) (fun i => h (r i) (s i)) p q i

/-- In a set, dependent paths over any two paths agree (UIP-style). -/
def isSetUIP (h : isSet A) {a : A} (p : a ≡ a) : p ≡ refl a := h a a p (refl a)

end

/-! ## Cumulativity -/

section
variable {A : Type u}

/-- `isOfHLevelSucc n` is cumulative. -/
def isOfHLevelSuccSuc : (n : Nat) → {A : Type u} → isOfHLevelSucc n A → isOfHLevelSucc (.succ n) A
  | .zero, _, h => isPropToIsSet h
  | .succ n, _, h => fun x y => isOfHLevelSuccSuc n (h x y)

/-- Homotopy levels are cumulative. -/
def isOfHLevelSuc : (n : Nat) → isOfHLevel n A → isOfHLevel (.succ n) A
  | .zero, h => isContrToIsProp h
  | .succ n, h => isOfHLevelSuccSuc n h

/-- Path types of a type of level `n + 1` have level `n`. -/
def isOfHLevelSuccPath : (n : Nat) → {A : Type u} → isOfHLevelSucc n A → (x y : A) →
    isOfHLevel n (x ≡ y)
  | .zero, _, h, x, y => isPropToIsContrPath h x y
  | .succ _, _, h, x, y => h x y

/-- Path types of a type of level `n` have level `n`. -/
def isOfHLevelPath (n : Nat) (h : isOfHLevel n A) (x y : A) : isOfHLevel n (x ≡ y) :=
  isOfHLevelSuccPath n (isOfHLevelSuc n h) x y

/-- Being of level `n + 1` is a proposition. -/
def isPropIsOfHLevelSucc : (n : Nat) → {A : Type u} → isProp (isOfHLevelSucc n A)
  | .zero, _ => isPropIsProp
  | .succ n, _ => fun f g => fun i x y => isPropIsOfHLevelSucc n (f x y) (g x y) i

/-- Being of level `n` is a proposition. -/
def isPropIsOfHLevel : (n : Nat) → isProp (isOfHLevel n A)
  | .zero => isPropIsContr
  | .succ n => isPropIsOfHLevelSucc n

end

/-- Homotopy levels are upwards closed: level `n` implies level `n + m`. -/
def isOfHLevelPlus {A : Type u} (n : Nat) : (m : Nat) → isOfHLevel n A → isOfHLevel (Nat.add n m) A
  | .zero, h => h
  | .succ m, h => isOfHLevelSuc (Nat.add n m) (isOfHLevelPlus n m h)

/-- A proposition has every positive homotopy level. -/
def isPropToIsOfHLevelSucc {A : Type u} (h : isProp A) : (n : Nat) → isOfHLevelSucc n A
  | .zero => h
  | .succ n => isOfHLevelSuccSuc n (isPropToIsOfHLevelSucc h n)

/-! ## Retracts -/

section

/-- Retracts of `n + 1`-types are `n + 1`-types. -/
def isOfHLevelSuccRetract : (n : Nat) → {A : Type u} → {B : Type v} → (f : A → B) → (g : B → A) →
    ((x : A) → g (f x) ≡ x) → isOfHLevelSucc n B → isOfHLevelSucc n A
  | .zero, _, _, f, g, h, hB => fun x y => fun i =>
    hcom i0 i1 (fun j => [i = 0 ↦ h x j, i = 1 ↦ h y j]) (inS (g (hB (f x) (f y) i)))
  | .succ n, _, _, f, g, h, hB => fun x y =>
    isOfHLevelSuccRetract n (fun p => cong f p)
      (fun q => fun i => hcom i0 i1 (fun j => [i = 0 ↦ h x j, i = 1 ↦ h y j]) (inS (g (q i))))
      (fun p => fun k i => hcom i0 i1 (fun j => [i = 0 ↦ connOr (fun t => h x t) j k,
        i = 1 ↦ connOr (fun t => h y t) j k, k = 1 ↦ p i]) (inS (h (p i) k)))
      (hB (f x) (f y))

variable {A : Type u} {B : Type v}

/-- Retracts of `n`-types are `n`-types. -/
def isOfHLevelRetract : (n : Nat) → (f : A → B) → (g : B → A) → ((x : A) → g (f x) ≡ x) →
    isOfHLevel n B → isOfHLevel n A
  | .zero, f, g, h, c => Sigma.mk (g c.fst) (fun x => trans (cong g (c.snd (f x))) (h x))
  | .succ n, f, g, h, hB => isOfHLevelSuccRetract n f g h hB

/-- Retracts of propositions are propositions. -/
def isPropRetract (f : A → B) (g : B → A) (h : (x : A) → g (f x) ≡ x) (hB : isProp B) :
    isProp A :=
  isOfHLevelSuccRetract 0 f g h hB

/-- Retracts of sets are sets. -/
def isSetRetract (f : A → B) (g : B → A) (h : (x : A) → g (f x) ≡ x) (hB : isSet B) : isSet A :=
  isOfHLevelSuccRetract 1 f g h hB

end

/-! ## Dependent functions -/

section
variable {A : Type u}

/-- Products of contractible types are contractible. -/
def isContrPi {B : A → Type v} (h : (x : A) → isContr (B x)) : isContr ((x : A) → B x) :=
  Sigma.mk (fun x => (h x).fst) (fun f => funExt fun x => (h x).snd (f x))

/-- Products of propositions are propositions. -/
def isPropPi {B : A → Type v} (h : (x : A) → isProp (B x)) : isProp ((x : A) → B x) :=
  fun f g => funExt fun x => h x (f x) (g x)

/-- Binary version of `isPropPi`. -/
def isPropPi2 {B : A → Type v} {C : (x : A) → B x → Type w}
    (h : (x : A) → (y : B x) → isProp (C x y)) : isProp ((x : A) → (y : B x) → C x y) :=
  isPropPi fun x => isPropPi (h x)

/-- Paths between dependent functions are dependent functions into paths. -/
def happly {B : A → Type v} {f g : (x : A) → B x} (p : f ≡ g) (x : A) : f x ≡ g x :=
  fun i => p i x

/-- Products of `n + 1`-types. -/
def isOfHLevelSuccPi : (n : Nat) → {A : Type u} → {B : A → Type v} →
    ((x : A) → isOfHLevelSucc n (B x)) → isOfHLevelSucc n ((x : A) → B x)
  | .zero, _, _, h => isPropPi h
  | .succ n, _, _, h => fun f g =>
    isOfHLevelSuccRetract n (fun p => happly p) (fun q => funExt q) (fun p => refl p)
      (isOfHLevelSuccPi n (fun x => h x (f x) (g x)))

/-- Products of `n`-types. -/
def isOfHLevelPi {B : A → Type v} : (n : Nat) → ((x : A) → isOfHLevel n (B x)) →
    isOfHLevel n ((x : A) → B x)
  | .zero, h => isContrPi h
  | .succ n, h => isOfHLevelSuccPi n h

/-- Products of sets are sets. -/
def isSetPi {B : A → Type v} (h : (x : A) → isSet (B x)) : isSet ((x : A) → B x) :=
  isOfHLevelSuccPi 1 h

/-- Products of groupoids are groupoids. -/
def isGroupoidPi {B : A → Type v} (h : (x : A) → isGroupoid (B x)) :
    isGroupoid ((x : A) → B x) :=
  isOfHLevelSuccPi 2 h

end

end Cubical
