/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Equiv

/-!
# Functions and homotopies

`id`, `Function.comp` and `Function.const` are defined in the prelude. The category laws hold
definitionally. A homotopy is a family of paths; homotopies and paths of functions correspond
definitionally (`funExtIso`).
-/

universe u v w x

namespace Cubical

section
variable {A : Type u} {B : Type v} {C : Type w} {D : Type x}

/-- Composition is associative (definitionally). -/
def compAssoc (f : C → D) (g : B → C) (h : A → B) :
    Function.comp (Function.comp f g) h ≡ Function.comp f (Function.comp g h) := refl _

/-- The identity is a left unit (definitionally). -/
def compIdLeft (f : A → B) : Function.comp id f ≡ f := refl f

/-- The identity is a right unit (definitionally). -/
def compIdRight (f : A → B) : Function.comp f id ≡ f := refl f

/-- Homotopies between dependent functions. -/
def Homotopy {B : A → Type v} (f g : (a : A) → B a) : Type (max u v) := (a : A) → f a ≡ g a

/-- The reflexive homotopy. -/
def Homotopy.refl' {B : A → Type v} (f : (a : A) → B a) : Homotopy f f := fun a => refl (f a)

/-- Homotopies compose. -/
def Homotopy.trans' {B : A → Type v} {f g h : (a : A) → B a} (H : Homotopy f g)
    (K : Homotopy g h) : Homotopy f h :=
  fun a => trans (H a) (K a)

/-- Homotopies are symmetric. -/
def Homotopy.symm {B : A → Type v} {f g : (a : A) → B a} (H : Homotopy f g) : Homotopy g f :=
  fun a => sym (H a)

/-- Paths between functions and homotopies correspond definitionally. -/
def funExtIso {B : A → Type v} {f g : (a : A) → B a} : Iso (Homotopy f g) (f ≡ g) :=
  Iso.mk funExt happly (fun p => refl p) (fun h => refl h)

/-- Function extensionality as an equivalence. -/
def funExtEquiv {B : A → Type v} {f g : (a : A) → B a} : Equiv (Homotopy f g) (f ≡ g) :=
  isoToEquiv funExtIso

/-- Dependent function extensionality: pointwise dependent paths give a dependent path. -/
def funExtP {A : I → Type u} {B : (i : I) → A i → Type v} {f : (a : A i0) → B i0 a}
    {g : (a : A i1) → B i1 a}
    (h : (x : A i0) → (y : A i1) → (p : PathP A x y) → PathP (fun i => B i (p i)) (f x) (g y)) :
    PathP (fun i => (a : A i) → B i a) f g :=
  fun i a => h (coe A i i0 a) (coe A i i1 a) (fun j => coe A i j a) i

/-- Precomposition with an equivalence is an equivalence. -/
def preCompEquiv (e : Equiv A B) : Equiv (B → C) (A → C) :=
  isoToEquiv (Iso.mk (fun h a => h (e.toFun a)) (fun h b => h (invEq e b))
    (fun h => funExt fun a => cong h (retEq e a))
    (fun h => funExt fun b => cong h (secEq e b)))

/-- Postcomposition with an equivalence is an equivalence. -/
def postCompEquiv (e : Equiv B C) : Equiv (A → B) (A → C) :=
  isoToEquiv (Iso.mk (fun h a => e.toFun (h a)) (fun h a => invEq e (h a))
    (fun h => funExt fun a => secEq e (h a))
    (fun h => funExt fun a => retEq e (h a)))

end

end Cubical
