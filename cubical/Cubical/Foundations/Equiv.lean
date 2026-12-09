/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.HLevels
import Cubical.Foundations.Isomorphism

/-!
# Equivalences

`Equiv A B` (Prelude) is a map with contractible fibers. Inverses, the section and retraction
paths, `isPropIsEquiv` and `equivEq` (equivalences are equal when their maps are), the inverse and
composite equivalences, and the correspondence with isomorphisms.
-/

universe u v w

namespace Cubical

section
variable {A : Type u} {B : Type v}

/-- The underlying function of an equivalence. -/
abbrev equivFun (e : Equiv A B) : A → B := e.toFun

/-- The center of the fiber of an equivalence over `y`. -/
def equivCtr (e : Equiv A B) (y : B) : fiber e.toFun y := (e.isEquivToFun y).fst

/-- Every element of the fiber is connected to the center. -/
def equivCtrPath (e : Equiv A B) (y : B) (v : fiber e.toFun y) : equivCtr e y ≡ v :=
  (e.isEquivToFun y).snd v

/-- The inverse map of an equivalence. -/
def invEq (e : Equiv A B) (y : B) : A := (equivCtr e y).fst

/-- `invEq e` is a section of `e`. -/
def secEq (e : Equiv A B) (y : B) : e.toFun (invEq e y) ≡ y := (equivCtr e y).snd

/-- `invEq e` is a retraction of `e`. -/
def retEq (e : Equiv A B) (x : A) : invEq e (e.toFun x) ≡ x :=
  fun i => (equivCtrPath e (e.toFun x) (Sigma.mk x (refl (e.toFun x))) i).fst

/-- The isomorphism of an equivalence. -/
def equivToIso (e : Equiv A B) : Iso A B :=
  Iso.mk e.toFun (invEq e) (secEq e) (retEq e)

/-- Being an equivalence is a proposition. -/
def isPropIsEquiv (f : A → B) : isProp (isEquiv f) :=
  isPropPi fun _ => isPropIsContr

/-- Equivalences are equal when their underlying maps are. -/
def equivEq {e f : Equiv A B} (h : e.toFun ≡ f.toFun) : e ≡ f :=
  fun i => Equiv.mk (h i)
    (isPropToPathP (B := fun i => isEquiv (h i)) (fun i => isPropIsEquiv (h i))
      e.isEquivToFun f.isEquivToFun i)

/-- The map of an equivalence equal to `e` is the map of `e`. -/
def equivFunPath {e f : Equiv A B} (p : e ≡ f) : e.toFun ≡ f.toFun := fun i => (p i).toFun

/-- `e` is the equivalence built from its own isomorphism. -/
def isoToEquivEquivToIso (e : Equiv A B) : isoToEquiv (equivToIso e) ≡ e := equivEq (refl _)

/-- The inverse equivalence. -/
def invEquiv (e : Equiv A B) : Equiv B A := isoToEquiv (invIso (equivToIso e))

/-- Composition of equivalences. -/
def compEquiv {C : Type w} (e : Equiv A B) (f : Equiv B C) : Equiv A C :=
  isoToEquiv (compIso (equivToIso e) (equivToIso f))

/-- `invEq` of an isomorphism's equivalence is its inverse, up to a path. -/
def invEqIsoToEquiv (i : Iso A B) (y : B) : invEq (isoToEquiv i) y ≡ i.inv y := refl _

/-- An equivalence has contractible fibers, so it is injective on paths. -/
def equivInj (e : Equiv A B) {x y : A} (p : e.toFun x ≡ e.toFun y) : x ≡ y :=
  trans (sym (retEq e x)) (trans (cong (invEq e) p) (retEq e y))

/-- Equivalences preserve contractibility. -/
def isContrEquiv (e : Equiv A B) (h : isContr A) : isContr B :=
  isOfHLevelRetract 0 (invEq e) e.toFun (secEq e) h

/-- Equivalences preserve homotopy levels. -/
def isOfHLevelRespectEquiv (n : Nat) (e : Equiv A B) (h : isOfHLevel n A) : isOfHLevel n B :=
  isOfHLevelRetract n (invEq e) e.toFun (secEq e) h

/-- Equivalent types are propositions together. -/
def isPropEquiv (e : Equiv A B) (h : isProp A) : isProp B :=
  isOfHLevelRetract 1 (invEq e) e.toFun (secEq e) h

end

/-- The underlying map of the identity equivalence. -/
example (A : Type u) (a : A) : (idEquiv A).toFun a ≡ a := refl a

end Cubical
