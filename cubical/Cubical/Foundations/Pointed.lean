/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Univalence

/-!
# Pointed types and loop spaces

`Pointed` types are pairs of a type and a point; `Ω A` is the type of loops at the point, pointed
by `refl`. `ΩIter n A` is the `n`-fold loop space. Loop composition is `trans`; its groupoid laws
are the ones of `Cubical.Foundations.Path`.
-/

universe u v

namespace Cubical

/-- Pointed types. -/
def Pointed : Type (u + 1) := Sigma (fun (A : Type u) => A)

namespace Pointed

/-- The underlying type. -/
abbrev typ (A : Pointed.{u}) : Type u := A.fst

/-- The base point. -/
abbrev pt (A : Pointed.{u}) : A.typ := A.snd

/-- A type with a chosen point. -/
abbrev of (A : Type u) (a : A) : Pointed.{u} := Sigma.mk A a

end Pointed

/-- Pointed maps. -/
def PointedMap (A : Pointed.{u}) (B : Pointed.{v}) : Type (max u v) :=
  Sigma (fun (f : A.typ → B.typ) => f A.pt ≡ B.pt)

/-- The identity pointed map. -/
def PointedMap.id (A : Pointed.{u}) : PointedMap A A := Sigma.mk (fun a => a) (refl A.pt)

/-- Composition of pointed maps. -/
def PointedMap.comp {A : Pointed.{u}} {B : Pointed.{v}} {C : Pointed.{v}} (g : PointedMap B C)
    (f : PointedMap A B) : PointedMap A C :=
  Sigma.mk (fun a => g.fst (f.fst a)) (trans (cong g.fst f.snd) g.snd)

/-- The loop space of a pointed type. -/
def Ω (A : Pointed.{u}) : Pointed.{u} := Sigma.mk (A.pt ≡ A.pt) (refl A.pt)

/-- The `n`-fold loop space. -/
def ΩIter : Nat → Pointed.{u} → Pointed.{u}
  | .zero, A => A
  | .succ n, A => Ω (ΩIter n A)

/-- Pointed maps induce maps of loop spaces (conjugating with the path at the base point). -/
def Ω.map {A : Pointed.{u}} {B : Pointed.{v}} (f : PointedMap A B) : PointedMap (Ω A) (Ω B) :=
  Sigma.mk (fun p => trans (sym f.snd) (trans (cong f.fst p) f.snd))
    (trans (cong (fun q => trans (sym f.snd) q) (sym (lUnit f.snd))) (lCancel f.snd))

/-- Loop composition. -/
abbrev loopComp {A : Pointed.{u}} (p q : (Ω A).typ) : (Ω A).typ := trans p q

/-- Loop inverse. -/
abbrev loopInv {A : Pointed.{u}} (p : (Ω A).typ) : (Ω A).typ := sym p

/-- Pointed types equal by an equivalence preserving the point. -/
def pointedPath {A B : Pointed.{u}} (e : Equiv A.typ B.typ) (p : e.toFun A.pt ≡ B.pt) : A ≡ B :=
  sigmaPathP' (ua e) (uaGlue e p)
where
  sigmaPathP' (q : A.typ ≡ B.typ) (r : PathP (fun i => q i) A.pt B.pt) : A ≡ B :=
    fun i => Sigma.mk (q i) (r i)

end Cubical
