/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Empty
import Cubical.Foundations.HLevels

/-!
# Decidability, discreteness and Hedberg's theorem

`Dec A` is `Type`-valued (there is no `Prop`): a decision carries either an element of `A` or a
refutation. A type is `Discrete` if its path types are decidable, and by Hedberg's theorem a
discrete type is a set: any two parallel paths are connected by a square (`Discrete.isSet`).

Following agda/cubical's `Relation.Nullary`: `Stable A` (double negation elimination) is implied by
decidability, and stability of all path types already gives a set (`stableToIsSet`).
-/

open Cubical

universe u v

/-- Decisions: `yes a` or `no na`. -/
inductive Dec (A : Type u) : Type u where
  | yes (a : A) : Dec A
  | no (na : Not A) : Dec A

namespace Dec
variable {A : Type u} {B : Type v}

/-- Forget the evidence (the analogue of `decide`). -/
def toBool : Dec A → Bool
  | .yes _ => .true
  | .no _ => .false

/-- `yes` is not `no`. -/
def yes_ne_no {a : A} {na : Not A} (h : Dec.yes a ≡ Dec.no na) : Empty := Dec.noConfusion h PUnit.unit

/-- Transfer a decision along a logical equivalence. -/
def map (f : A → B) (g : B → A) : Dec A → Dec B
  | .yes a => .yes (f a)
  | .no na => .no (fun b => na (g b))

/-- Decisions of negations. -/
def not : Dec A → Dec (Not A)
  | .yes a => .no (fun na => na a)
  | .no na => .yes na

/-- Decisions of products. -/
def prod : Dec A → Dec B → Dec (Prod A B)
  | .yes a, .yes b => .yes (a, b)
  | .yes _, .no nb => .no (fun p => nb p.snd)
  | .no na, _ => .no (fun p => na p.fst)

/-- Decisions of sums. -/
def sum : Dec A → Dec B → Dec (Sum A B)
  | .yes a, _ => .yes (.inl a)
  | .no _, .yes b => .yes (.inr b)
  | .no na, .no nb => .no (fun
    | .inl a => na a
    | .inr b => nb b)

/-- Decisions of function types. -/
def arrow : Dec A → Dec B → Dec (A → B)
  | _, .yes b => .yes (fun _ => b)
  | .yes a, .no nb => .no (fun f => nb (f a))
  | .no na, .no _ => .yes (fun a => Empty.elim (na a))

/-- Elimination of a decision into a non-dependent type. -/
def rec' {C : Type v} (ifYes : A → C) (ifNo : Not A → C) : Dec A → C
  | .yes a => ifYes a
  | .no na => ifNo na

end Dec

/-- Double negation elimination for `A`. -/
def Stable (A : Type u) : Type u := Not (Not A) → A

/-- Decidable types are stable. -/
def Dec.stable {A : Type u} : Dec A → Stable A
  | .yes a => fun _ => a
  | .no na => fun nna => Empty.elim (nna na)

/-- Negations are stable. -/
def Not.stable {A : Type u} : Stable (Not A) := Not.tripleElim

/-- A type with decidable paths. -/
def Discrete (A : Type u) : Type u := (x y : A) → Dec (x ≡ y)

namespace Cubical

section Hedberg
variable {A : Type u} (st : (a b : A) → Stable (a ≡ b)) (a : A)

/-- A constant endofunction of `a ≡ x` (constant since its result only depends on a negation). -/
private def collapse (x : A) (p : a ≡ x) : a ≡ x := st a x (fun h => h p)

private def collapseConst (x : A) (p q : a ≡ x) : collapse st a x p ≡ collapse st a x q :=
  fun i => st a x (isPropNot (A := Not (a ≡ x)) (fun h => h p) (fun h => h q) i)

private def collapseOver {b : A} (p : a ≡ b) :
    PathP (fun i => a ≡ p i) (collapse st a a (refl a)) (collapse st a b p) :=
  fun j => collapse st a (p j) (fun i => connAnd (fun t => p t) i j)

private def stableToIsSet' (b : A) (p q : a ≡ b) : p ≡ q :=
  fun j i => hcom i0 i1 (fun k => [i = 0 ↦ collapse st a a (refl a) k,
    i = 1 ↦ collapseConst st a b p q j k, j = 0 ↦ collapseOver st a p i k,
    j = 1 ↦ collapseOver st a q i k]) (inS a)

end Hedberg

/-- If all path types of `A` are stable, `A` is a set. -/
def stableToIsSet {A : Type u} (st : (a b : A) → Stable (a ≡ b)) : isSet A :=
  stableToIsSet' st

/-- Hedberg's theorem: a discrete type is a set. -/
def discreteToIsSet {A : Type u} (d : Discrete A) : isSet A :=
  stableToIsSet (fun x y => Dec.stable (d x y))

/-- Decisions of a proposition form a proposition. -/
def isPropDec {A : Type u} (h : isProp A) : isProp (Dec A)
  | .yes a, .yes b => ap Dec.yes (h a b)
  | .yes a, .no nb => Empty.elim (nb a)
  | .no na, .yes b => Empty.elim (na b)
  | .no na, .no nb => ap Dec.no (isPropNot na nb)

/-- Being discrete is a proposition. -/
def isPropDiscrete {A : Type u} : isProp (Discrete A) := fun d e =>
  funExt fun x => funExt fun y => isPropDec (discreteToIsSet d x y) (d x y) (e x y)

end Cubical
