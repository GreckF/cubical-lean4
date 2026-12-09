/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Path

/-!
# Isomorphisms

An isomorphism (quasi-inverse) gives an equivalence (`isoToIsEquiv`). The proof is the one of
agda/cubical (`Cubical.Foundations.Isomorphism`), with the reversed interval variables of the
De Morgan version replaced by compositions running from `1` to `0`.
-/

universe u v w

namespace Cubical

/-- Isomorphisms: maps with a two-sided inverse up to paths. -/
structure Iso (A : Type u) (B : Type v) where
  toFun : A → B
  inv : B → A
  rightInv : (b : B) → toFun (inv b) ≡ b
  leftInv : (a : A) → inv (toFun a) ≡ a

namespace Iso

variable {A : Type u} {B : Type v} {C : Type w}

/-- The identity isomorphism. -/
def refl' (A : Type u) : Iso A A :=
  Iso.mk (fun a => a) (fun a => a) (fun b => refl b) (fun a => refl a)

/-- The inverse isomorphism. -/
def symm (i : Iso A B) : Iso B A :=
  Iso.mk i.inv i.toFun i.leftInv i.rightInv

/-- Composition of isomorphisms. -/
def comp (i : Iso A B) (j : Iso B C) : Iso A C :=
  Iso.mk (fun a => j.toFun (i.toFun a)) (fun c => i.inv (j.inv c))
    (fun c => trans (cong j.toFun (i.rightInv (j.inv c))) (j.rightInv c))
    (fun a => trans (cong i.inv (j.leftInv (i.toFun a))) (i.leftInv a))

end Iso

section
variable {A : Type u} {B : Type v}

/-- The identity isomorphism. -/
abbrev idIso (A : Type u) : Iso A A := Iso.refl' A

/-- The inverse isomorphism. -/
abbrev invIso (i : Iso A B) : Iso B A := i.symm

/-- Composition of isomorphisms. -/
abbrev compIso {C : Type w} (i : Iso A B) (j : Iso B C) : Iso A C := i.comp j

namespace IsoFiber
variable (i : Iso A B) (y : B)

/-- `F x p a k`: from `g (p a)` at `k = 0`, along `leftInv x` at `a = 0`, `g y` at `a = 1`. -/
def F (x : A) (p : i.toFun x ≡ y) (a k : I) : A :=
  hcom i0 k (fun m => [a = 0 ↦ i.leftInv x m, a = 1 ↦ i.inv y]) (inS (i.inv (p a)))

variable (x0 x1 : A) (p0 : i.toFun x0 ≡ y) (p1 : i.toFun x1 ≡ y)

/-- `G j k`: `g y` at `k = 1`; `G j 0` is a path `x0 ≡ x1`. -/
def G (j k : I) : A :=
  hcom i1 k (fun m => [j = 0 ↦ F i y x0 p0 m i1, j = 1 ↦ F i y x1 p1 m i1]) (inS (i.inv y))

/-- `S j b`: `g (f (G j 0))` at `b = 0`, `g y` at `b = 1`, `g (p0 b)`, `g (p1 b)` at `j = 0`, `1`. -/
def S (j b : I) : A :=
  hcom i1 i0 (fun k => [j = 0 ↦ F i y x0 p0 b k, j = 1 ↦ F i y x1 p1 b k,
    b = 0 ↦ i.leftInv (G i y x0 x1 p0 p1 j i0) k, b = 1 ↦ i.inv y])
    (inS (G i y x0 x1 p0 p1 j b))

end IsoFiber

open IsoFiber in
/-- Any two points in the fiber of an isomorphism's forward map are connected. -/
def isoFiberPath (i : Iso A B) (y : B) (x0 x1 : A) (p0 : i.toFun x0 ≡ y)
    (p1 : i.toFun x1 ≡ y) :
    (Sigma.mk x0 p0 : fiber i.toFun y) ≡ (Sigma.mk x1 p1 : fiber i.toFun y) :=
  fun j => Sigma.mk (G i y x0 x1 p0 p1 j i0) (fun b =>
    hcom i0 i1 (fun k => [j = 0 ↦ i.rightInv (p0 b) k, j = 1 ↦ i.rightInv (p1 b) k,
      b = 0 ↦ i.rightInv (i.toFun (G i y x0 x1 p0 p1 j i0)) k, b = 1 ↦ i.rightInv y k])
      (inS (i.toFun (S i y x0 x1 p0 p1 j b))))

/-- An isomorphism is an equivalence. -/
def isoToIsEquiv (i : Iso A B) : isEquiv i.toFun := fun y =>
  Sigma.mk (Sigma.mk (i.inv y) (i.rightInv y))
    (fun z => isoFiberPath i y (i.inv y) z.fst (i.rightInv y) z.snd)

/-- The equivalence of an isomorphism. -/
def isoToEquiv (i : Iso A B) : Equiv A B := Equiv.mk i.toFun (isoToIsEquiv i)

end

end Cubical
