/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Equiv

/-!
# Paths in `Σ`-types and homotopy levels of `Σ`-types

A path in `Sigma B` is a path of first components and a dependent path of second components; both
directions are definitional (`sigmaPathIso`), by `Σ`- and path-eta.
-/

universe u v

namespace Cubical

section
variable {A : Type u} {B : A → Type v}

/-- A path of first components and a dependent path of second components give a path of pairs. -/
def sigmaPathP {x y : Sigma B} (p : x.fst ≡ y.fst) (q : PathP (fun i => B (p i)) x.snd y.snd) :
    x ≡ y :=
  fun i => Sigma.mk (p i) (q i)

/-- The first component of a path of pairs. -/
def sigmaPathFst {x y : Sigma B} (p : x ≡ y) : x.fst ≡ y.fst := fun i => (p i).fst

/-- The second component of a path of pairs. -/
def sigmaPathSnd {x y : Sigma B} (p : x ≡ y) :
    PathP (fun i => B (sigmaPathFst p i)) x.snd y.snd :=
  fun i => (p i).snd

/-- Paths in a `Σ`-type are pairs of paths. -/
def sigmaPathIso (x y : Sigma B) :
    Iso (Sigma (fun (p : x.fst ≡ y.fst) => PathP (fun i => B (p i)) x.snd y.snd)) (x ≡ y) :=
  Iso.mk (fun w => sigmaPathP w.fst w.snd)
    (fun p => Sigma.mk (sigmaPathFst p) (sigmaPathSnd p)) (fun p => refl p) (fun w => refl w)

/-- Paths in a `Σ`-type are pairs of paths, as an equivalence. -/
def sigmaPathEquiv (x y : Sigma B) :
    Equiv (Sigma (fun (p : x.fst ≡ y.fst) => PathP (fun i => B (p i)) x.snd y.snd)) (x ≡ y) :=
  isoToEquiv (sigmaPathIso x y)

/-- In a family of propositions, pairs are equal when their first components are. -/
def sigmaEqProp (h : (a : A) → isProp (B a)) {x y : Sigma B} (p : x.fst ≡ y.fst) : x ≡ y :=
  sigmaPathP p (isPropToPathP (B := fun i => B (p i)) (fun i => h (p i)) x.snd y.snd)

/-- `Σ`-types of propositions are propositions. -/
def isPropSigma (hA : isProp A) (hB : (a : A) → isProp (B a)) : isProp (Sigma B) :=
  fun x y => sigmaEqProp hB (hA x.fst y.fst)

/-- `Σ`-types of contractible types are contractible. -/
def isContrSigma (hA : isContr A) (hB : (a : A) → isContr (B a)) : isContr (Sigma B) :=
  isPropToIsContr (isPropSigma (isContrToIsProp hA) (fun a => isContrToIsProp (hB a)))
    (Sigma.mk hA.fst (hB hA.fst).fst)

end

/-- Dependent paths in a family of `n + 1`-types over a path have level `n`. -/
def isOfHLevelPathP' {A : Type u} {B : A → Type v} (n : Nat)
    (hB : (x : A) → isOfHLevelSucc n (B x)) {a a' : A} (p : a ≡ a') (b : B a) (b' : B a') :
    isOfHLevel n (PathP (fun i => B (p i)) b b') :=
  J (fun a' p => (b' : B a') → isOfHLevel n (PathP (fun i => B (p i)) b b'))
    (fun b' => isOfHLevelSuccPath n (hB a) b b') p b'

/-- `Σ`-types of `n + 1`-types are `n + 1`-types. -/
def isOfHLevelSuccSigma : (n : Nat) → {A : Type u} → {B : A → Type v} →
    isOfHLevelSucc n A → ((a : A) → isOfHLevelSucc n (B a)) → isOfHLevelSucc n (Sigma B)
  | .zero, _, _, hA, hB => isPropSigma hA hB
  | .succ m, _, B, hA, hB => fun x y =>
    isOfHLevelSuccRetract m
      (fun p => Sigma.mk (β := fun (q : x.fst ≡ y.fst) => PathP (fun i => B (q i)) x.snd y.snd)
        (sigmaPathFst p) (sigmaPathSnd p))
      (fun w => sigmaPathP w.fst w.snd) (fun p => refl p)
      (isOfHLevelSuccSigma m (hA x.fst y.fst)
        (fun p => isOfHLevelPathP' (B := B) (.succ m) hB p x.snd y.snd))

/-- `Σ`-types of `n`-types are `n`-types. -/
def isOfHLevelSigma {A : Type u} {B : A → Type v} : (n : Nat) → isOfHLevel n A →
    ((a : A) → isOfHLevel n (B a)) → isOfHLevel n (Sigma B)
  | .zero, hA, hB => isContrSigma hA hB
  | .succ n, hA, hB => isOfHLevelSuccSigma n hA hB

/-- `Σ`-types of sets are sets. -/
def isSetSigma {A : Type u} {B : A → Type v} (hA : isSet A) (hB : (a : A) → isSet (B a)) :
    isSet (Sigma B) :=
  isOfHLevelSuccSigma 1 hA hB

/-- Products of sets are sets. -/
def isSetProd {A : Type u} {B : Type v} (hA : isSet A) (hB : isSet B) : isSet (Prod A B) :=
  isSetRetract (fun x => (Sigma.mk x.fst x.snd : Sigma (fun (_ : A) => B)))
    (fun w => Prod.mk w.fst w.snd) (fun x => refl x) (isSetSigma hA (fun _ => hB))

/-- Products of propositions are propositions. -/
def isPropProd {A : Type u} {B : Type v} (hA : isProp A) (hB : isProp B) : isProp (Prod A B) :=
  fun x y => fun i => Prod.mk (hA x.fst y.fst i) (hB x.snd y.snd i)

/-- The fibers of a map between sets are sets. -/
def isSetFiber {A : Type u} {B : Type v} (hA : isSet A) (hB : isSet B) (f : A → B) (y : B) :
    isSet (fiber f y) :=
  isSetSigma hA (fun x => isPropToIsSet (hB (f x) y))

/-- The type of equivalences between `n + 1`-types is an `n + 1`-type. -/
def isOfHLevelSuccEquiv {A : Type u} {B : Type v} (n : Nat) (hB : isOfHLevelSucc n B) :
    isOfHLevelSucc n (Equiv A B) :=
  isOfHLevelSuccRetract n (fun e => (Sigma.mk e.toFun e.isEquivToFun : Sigma (fun (f : A → B) => isEquiv f)))
    (fun w => Equiv.mk w.fst w.snd) (fun e => refl e)
    (isOfHLevelSuccSigma n (isOfHLevelSuccPi n (fun _ => hB))
      (fun f => isPropToIsOfHLevelSucc (isPropIsEquiv f) n))

/-- Equivalences into a proposition form a proposition. -/
def isPropEquivProp {A : Type u} {B : Type v} (hB : isProp B) : isProp (Equiv A B) :=
  isOfHLevelSuccEquiv 0 hB

/-- Equivalences into a set form a set. -/
def isSetEquiv {A : Type u} {B : Type v} (hB : isSet B) : isSet (Equiv A B) :=
  isOfHLevelSuccEquiv 1 hB

end Cubical
