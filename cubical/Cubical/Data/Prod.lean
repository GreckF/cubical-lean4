/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Dec
import Cubical.Foundations.SigmaPath

/-!
# Binary products

`Prod` is a structure in the prelude, with definitional eta. Paths in a product are pairs of paths,
definitionally in both directions (`Prod.pathIso`). `isPropProd` and `isSetProd` are in
`Cubical.Foundations.SigmaPath`.
-/

open Cubical

universe u v w u' v'

namespace Prod
variable {A : Type u} {B : Type v} {C : Type w}

/-- Functoriality. -/
def map {A' : Type u'} {B' : Type v'} (f : A → A') (g : B → B') (x : Prod A B) : Prod A' B' :=
  (f x.fst, g x.snd)

def swap (x : Prod A B) : Prod B A := (x.snd, x.fst)

/-- `Prod A B ≃ Prod B A`; both round trips are reflexivity. -/
def swapIso : Iso (Prod A B) (Prod B A) := Iso.mk swap swap (fun _ => refl _) (fun _ => refl _)

def assocIso : Iso (Prod (Prod A B) C) (Prod A (Prod B C)) :=
  Iso.mk (fun x => (x.fst.fst, (x.fst.snd, x.snd))) (fun x => ((x.fst, x.snd.fst), x.snd.snd))
    (fun _ => refl _) (fun _ => refl _)

/-- Currying. -/
def curryIso : Iso (Prod A B → C) (A → B → C) :=
  Iso.mk (fun f a b => f (a, b)) (fun f x => f x.fst x.snd) (fun _ => refl _) (fun _ => refl _)

def unitRightIso : Iso (Prod A PUnit.{v}) A :=
  Iso.mk (fun x => x.fst) (fun a => (a, PUnit.unit)) (fun _ => refl _) (fun _ => refl _)

/-! ## Paths -/

/-- A pair of paths is a path of pairs. -/
def pathMk {x y : Prod A B} (p : x.fst ≡ y.fst) (q : x.snd ≡ y.snd) : x ≡ y :=
  fun i => (p i, q i)

def pathFst {x y : Prod A B} (p : x ≡ y) : x.fst ≡ y.fst := fun i => (p i).fst

def pathSnd {x y : Prod A B} (p : x ≡ y) : x.snd ≡ y.snd := fun i => (p i).snd

/-- Paths in a product are pairs of paths. -/
def pathIso (x y : Prod A B) : Iso (x ≡ y) (Prod (x.fst ≡ y.fst) (x.snd ≡ y.snd)) :=
  Iso.mk (fun p => (pathFst p, pathSnd p)) (fun q => pathMk q.fst q.snd)
    (fun _ => refl _) (fun _ => refl _)

end Prod

namespace Cubical
variable {A : Type u} {B : Type v}

def isContrProd (hA : isContr A) (hB : isContr B) : isContr (Prod A B) :=
  Sigma.mk (hA.fst, hB.fst) (fun y => Prod.pathMk (hA.snd y.fst) (hB.snd y.snd))

def discreteProd (dA : Discrete A) (dB : Discrete B) : Discrete (Prod A B) := fun x y =>
  Dec.map (fun h => Prod.pathMk h.fst h.snd) (fun p => (Prod.pathFst p, Prod.pathSnd p))
    (Dec.prod (dA x.fst y.fst) (dB x.snd y.snd))

end Cubical
