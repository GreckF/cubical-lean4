/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
init_cubical

/-!
# The cubical prelude

Root of every cubical development (`doc/cubical/DESIGN.md`). It does not import `Init`: there is no
`Prop`, no `Eq` and no code generation. The elaborator refers to some declarations of
`Init.Prelude` by name (`Nat`, `OfNat`, `PUnit`, `Unit`, `Bool`, `List`, `Prod`, `Sigma`, ...);
they are defined here with the same shapes, in `Type`.

The cubical primitives (`Cubical.I`, `Cubical.PathP`, `Cubical.coe`, `Cubical.hcom`, ...) are
installed by `init_cubical`.
-/

universe u v w

/-! ## Basic types -/

/-- The unit type, universe polymorphic. -/
inductive PUnit : Type u where
  | unit : PUnit

/-- The unit type. -/
abbrev Unit : Type := PUnit

/-- The canonical element of `Unit`. -/
abbrev Unit.unit : Unit := PUnit.unit

/-- The empty type. -/
inductive Empty : Type where

/-- The booleans. -/
inductive Bool : Type where
  | false : Bool
  | true : Bool

/-- The natural numbers. The kernel's literal and `GMP` support refers to these names. -/
inductive Nat : Type where
  | zero : Nat
  | succ (n : Nat) : Nat

/-- Numeric literals: `(n : α)` elaborates to `OfNat.ofNat n`. -/
class OfNat (α : Type u) (_ : Nat) where
  ofNat : α

@[default_instance 100]
instance instOfNatNat (n : Nat) : OfNat Nat n where
  ofNat := n

/-- Dependent pairs (before the other types with several fields: their `c.inj` uses `Sigma`). -/
structure Sigma {α : Type u} (β : α → Type v) where
  fst : α
  snd : β fst

/-- Pairs. -/
structure Prod (α : Type u) (β : Type v) where
  fst : α
  snd : β

/-- Lists. -/
inductive List (α : Type u) : Type u where
  | nil : List α
  | cons (head : α) (tail : List α) : List α

/-- Optional values. -/
inductive Option (α : Type u) : Type u where
  | none : Option α
  | some (val : α) : Option α

/-- Binary sums. -/
inductive Sum (α : Type u) (β : Type v) : Type (max u v) where
  | inl (val : α) : Sum α β
  | inr (val : β) : Sum α β

/-! ## Paths, contractibility and equivalences

These definitions come first: `init_cubical_glue` checks their exact shapes
(`doc/cubical/DESIGN.md`, Sect. 5). -/

namespace Cubical

/-- Non-dependent paths; `a ≡ b` is notation for `Path _ a b`. -/
abbrev Path (A : Type u) (a b : A) : Type u := PathP (fun _ => A) a b

/-- A type is contractible if it has a center to which every element is connected. -/
def isContr (A : Type u) : Type u :=
  Sigma (fun (x : A) => (y : A) → x ≡ y)

/-- The fiber of `f` over `y`. -/
def fiber {A : Type u} {B : Type v} (f : A → B) (y : B) : Type (max u v) :=
  Sigma (fun (x : A) => f x ≡ y)

/-- `f` is an equivalence if all its fibers are contractible. -/
def isEquiv {A : Type u} {B : Type v} (f : A → B) : Type (max u v) :=
  (y : B) → isContr (fiber f y)

/-- Equivalences: a function together with a proof that it is an equivalence. -/
structure Equiv (A : Type u) (B : Type v) where
  toFun : A → B
  isEquivToFun : isEquiv toFun

end Cubical

/-! ## Functions -/

/-- The identity function. -/
abbrev id {α : Type u} (a : α) : α := a

/-- Function composition. -/
abbrev Function.comp {α : Type u} {β : Type v} {γ : Type w} (f : β → γ) (g : α → β) : α → γ :=
  fun x => f (g x)

/-- The constant function. -/
abbrev Function.const {α : Type u} (β : Type v) (a : α) : β → α := fun _ => a

/-! ## Natural numbers and booleans -/

namespace Nat

/-- Addition (recursion on the second argument, as the kernel's `Nat.add` extension expects). -/
def add (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) n (fun _ ih => Nat.succ ih) m

/-- Multiplication. -/
def mul (n m : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun _ ih => Nat.add ih n) m

/-- Predecessor. -/
def pred (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) Nat.zero (fun k _ => k) n

end Nat

namespace Bool

/-- Negation. -/
def not (b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) true false b

/-- Conjunction. -/
def and (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a

/-- Disjunction. -/
def or (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

end Bool

namespace List

/-- Concatenation. -/
def append {α : Type u} (xs ys : List α) : List α :=
  List.rec (motive := fun _ => List α) ys (fun x _ ih => List.cons x ih) xs

/-- Length. -/
def length {α : Type u} (xs : List α) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun _ _ ih => Nat.succ ih) xs

/-- Map. -/
def map {α : Type u} {β : Type v} (f : α → β) (xs : List α) : List β :=
  List.rec (motive := fun _ => List β) List.nil (fun x _ ih => List.cons (f x) ih) xs

end List

/-! ## Paths -/

namespace Cubical

/-- The constant path. -/
def refl {A : Type u} (a : A) : a ≡ a := fun _ => a

/-- Paths are symmetric (Cartesian: by composition, there is no interval reversal). -/
def sym {A : Type u} {a b : A} (p : a ≡ b) : b ≡ a :=
  fun i => hcom i0 i1 (fun j => [i = 0 ↦ p j, i = 1 ↦ a]) (inS a)

/-- Composition of paths. -/
def trans {A : Type u} {a b c : A} (p : a ≡ b) (q : b ≡ c) : a ≡ c :=
  fun i => hcom i0 i1 (fun j => [i = 0 ↦ a, i = 1 ↦ q j]) (inS (p i))

/-- Functions preserve paths. -/
def ap {A : Type u} {B : Type v} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b :=
  fun i => f (p i)

/-- Dependent functions preserve paths. -/
def apd {A : Type u} {B : A → Type v} (f : (x : A) → B x) {a b : A} (p : a ≡ b) :
    PathP (fun i => B (p i)) (f a) (f b) :=
  fun i => f (p i)

/-- Function extensionality. -/
def funExt {A : Type u} {B : A → Type v} {f g : (x : A) → B x} (h : (x : A) → f x ≡ g x) :
    f ≡ g :=
  fun i x => h x i

/-- Heterogeneous composition. -/
def com (A : I → Type u) (r s : I) {φ : F} (u : (i : I) → Partial φ (A i))
    (cap : Sub (A r) φ (u r)) : A s :=
  hcom r s (fun i o => coe A i s (u i o)) (inS (coe A r s (outS cap)))

/-- The filler of `com`: `fill A r u cap r ≡ outS cap` and `fill A r u cap i ≡ u i` on `φ`. -/
def fill (A : I → Type u) (r : I) {φ : F} (u : (i : I) → Partial φ (A i))
    (cap : Sub (A r) φ (u r)) (i : I) : A i :=
  com A r i u cap

/-- Transport along a path of types. -/
def transport {A B : Type u} (p : A ≡ B) (a : A) : B :=
  coe (fun i => p i) i0 i1 a

/-- Path induction. The computation rule holds up to a path (there is no regularity). -/
def J {A : Type u} {a : A} (P : (x : A) → a ≡ x → Type v) (d : P a (refl a)) {b : A}
    (p : a ≡ b) : P b p :=
  coe (fun i => P (hcom i0 i1 (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS a))
                  (fun j => hcom i0 j (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS a)))
    i0 i1 d

end Cubical
