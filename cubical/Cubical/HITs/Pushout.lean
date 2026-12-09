/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.Susp

/-!
# Pushouts

The homotopy pushout of a span `B ← A → C` (agda/cubical `Cubical.HITs.Pushout`), and its special
cases: the suspension (both legs to `Unit`), the wedge of two pointed types (the span through
`Unit`), and the join (the span of the projections of `A × B`).
-/

universe u v w x

namespace Cubical

inductive Pushout {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : A → C) :
    Type (max u v w) where
  | inl (b : B) : Pushout f g
  | inr (c : C) : Pushout f g
  | push (a : A) : inl (f a) ≡ inr (g a)

namespace Pushout

variable {A : Type u} {B : Type v} {C : Type w} {f : A → B} {g : A → C}

/-- The non-dependent eliminator (the universal property, as a function). -/
def rec' {D : Type x} (l : B → D) (r : C → D) (h : (a : A) → l (f a) ≡ r (g a)) :
    Pushout f g → D
  | .inl b => l b
  | .inr c => r c
  | .push a i => h a i

/-- The dependent eliminator. -/
def elim {D : Pushout f g → Type x} (l : (b : B) → D (inl b)) (r : (c : C) → D (inr c))
    (h : (a : A) → PathP (fun i => D (push a i)) (l (f a)) (r (g a))) : (x : Pushout f g) → D x
  | .inl b => l b
  | .inr c => r c
  | .push a i => h a i

/-- A map out of a pushout is determined by its legs and its values on the paths. -/
def rec'_eta {D : Type x} (k : Pushout f g → D) :
    (x : Pushout f g) → rec' (fun b => k (inl b)) (fun c => k (inr c)) (fun a => ap k (fun i => push a i)) x ≡ k x
  | .inl b => refl (k (inl b))
  | .inr c => refl (k (inr c))
  | .push a i => refl (k (push a i))

end Pushout

/-! ## The suspension as a pushout -/

/-- The span `Unit ← A → Unit`. -/
abbrev SuspPushout (A : Type u) : Type u :=
  Pushout (fun (_ : A) => (PUnit.unit : PUnit.{u})) (fun (_ : A) => (PUnit.unit : PUnit.{u}))

def suspToPushout {A : Type u} : Susp A → SuspPushout A
  | .north => .inl PUnit.unit
  | .south => .inr PUnit.unit
  | .merid a i => .push a i

def pushoutToSusp {A : Type u} : SuspPushout A → Susp A
  | .inl _ => .north
  | .inr _ => .south
  | .push a i => .merid a i

def pushoutToSusp_suspToPushout {A : Type u} : (x : Susp A) → pushoutToSusp (suspToPushout x) ≡ x
  | .north => refl _
  | .south => refl _
  | .merid _ _ => refl _

def suspToPushout_pushoutToSusp {A : Type u} :
    (x : SuspPushout A) → suspToPushout (pushoutToSusp x) ≡ x
  | .inl .unit => refl _
  | .inr .unit => refl _
  | .push _ _ => refl _

/-! ## Wedges -/

/-- The wedge sum of two pointed types: the pushout of their base points. -/
abbrev Wedge {A : Type u} {B : Type u} (a : A) (b : B) : Type u :=
  Pushout (fun (_ : PUnit.{u}) => a) (fun (_ : PUnit.{u}) => b)

namespace Wedge

variable {A : Type u} {B : Type u} {a : A} {b : B}

/-- The base point of the wedge (on the left). -/
def pt : Wedge a b := .inl a

/-- The path identifying the two base points. -/
def glueP : (Pushout.inl a : Wedge a b) ≡ Pushout.inr b := fun i => Pushout.push PUnit.unit i

/-- The inclusion of the wedge into the product. -/
def toProd : Wedge a b → Prod A B
  | .inl x => (x, b)
  | .inr y => (a, y)
  | .push _ _ => (a, b)

/-- Folding a wedge of a type with itself. -/
def fold {A : Type u} {a : A} : Wedge a a → A
  | .inl x => x
  | .inr y => y
  | .push _ _ => a

end Wedge

/-! ## Joins -/

/-- The join of two types: the pushout of the projections of the product. -/
abbrev Join (A : Type u) (B : Type u) : Type u := Pushout (fun (p : Prod A B) => p.fst) (fun p => p.snd)

namespace Join

/-- The join is symmetric. -/
def swap {A B : Type u} : Join A B → Join B A
  | .inl a => .inr a
  | .inr b => .inl b
  | .push p i => sym (fun j => Pushout.push (f := fun (q : Prod B A) => q.fst) (g := fun q => q.snd)
      (Prod.mk p.snd p.fst) j) i

end Join

end Cubical
