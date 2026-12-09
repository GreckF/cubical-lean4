/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Data.Prod
import Cubical.Foundations.SigmaPath

/-!
# Dependent pairs

`Sigma` is a structure in the prelude, with definitional eta. The characterisation of its paths and
its homotopy levels are in `Cubical.Foundations.SigmaPath`; here: functoriality, currying,
associativity, and the comparison with `Prod`.
-/

open Cubical

universe u v w

namespace Sigma
variable {A : Type u} {B : A → Type v}

/-- Functoriality in the second component. -/
def map {C : A → Type w} (f : (a : A) → B a → C a) (x : Sigma B) : Sigma C :=
  Sigma.mk x.fst (f x.fst x.snd)

/-- Currying. -/
def curryIso {C : Type w} : Iso (Sigma B → C) ((a : A) → B a → C) :=
  Iso.mk (fun f a b => f (Sigma.mk a b)) (fun f x => f x.fst x.snd) (fun _ => refl _) (fun _ => refl _)

/-- Dependent currying. -/
def curryIsoP {C : Sigma B → Type w} :
    Iso ((x : Sigma B) → C x) ((a : A) → (b : B a) → C (Sigma.mk a b)) :=
  Iso.mk (fun f a b => f (Sigma.mk a b)) (fun f x => f x.fst x.snd) (fun _ => refl _) (fun _ => refl _)

/-- Associativity. -/
def assocIso {C : Sigma B → Type w} :
    Iso (Sigma C) (Sigma (fun (a : A) => Sigma (fun (b : B a) => C (Sigma.mk a b)))) :=
  Iso.mk (fun x => Sigma.mk x.fst.fst (Sigma.mk x.fst.snd x.snd))
    (fun x => Sigma.mk (Sigma.mk x.fst x.snd.fst) x.snd.snd) (fun _ => refl _) (fun _ => refl _)

/-- A non-dependent `Σ`-type is a product. -/
def prodIso {B : Type v} : Iso (Sigma (fun (_ : A) => B)) (Prod A B) :=
  Iso.mk (fun x => (x.fst, x.snd)) (fun x => Sigma.mk x.fst x.snd) (fun _ => refl _) (fun _ => refl _)

/-- Swapping the components of a non-dependent `Σ`-type. -/
def swapIso {B : Type v} : Iso (Sigma (fun (_ : A) => B)) (Sigma (fun (_ : B) => A)) :=
  Iso.mk (fun x => Sigma.mk x.snd x.fst) (fun x => Sigma.mk x.snd x.fst) (fun _ => refl _) (fun _ => refl _)

/-- The type-theoretic axiom of choice. -/
def choiceIso {C : (a : A) → B a → Type w} :
    Iso ((a : A) → Sigma (C a)) (Sigma (fun (f : (a : A) → B a) => (a : A) → C a (f a))) :=
  Iso.mk (fun f => Sigma.mk (fun a => (f a).fst) (fun a => (f a).snd))
    (fun g a => Sigma.mk (g.fst a) (g.snd a)) (fun _ => refl _) (fun _ => refl _)

/-- Over a contractible base, the `Σ`-type is the fiber over the center. -/
def contrBaseFiber (h : isContr A) (x : Sigma B) : B h.fst :=
  subst B (sym (h.snd x.fst)) x.snd

end Sigma

namespace Cubical

section
variable {A : Type u} {B : A → Type v}

private def discreteSigmaSnd (dA : Discrete A) {a a' : A} {b : B a} {b' : B a'} (p : a ≡ a') :
    Dec (subst B p b ≡ b') → Dec (Sigma.mk (β := B) a b ≡ Sigma.mk a' b')
  | .yes q => .yes (sigmaPathP p (toPathP q))
  | .no nq => .no (fun r =>
    nq (fromPathP (A := fun i => B (p i))
      (subst (fun (t : a ≡ a') => PathP (fun i => B (t i)) b b')
        (sym (discreteToIsSet dA a a' p (sigmaPathFst r))) (sigmaPathSnd r))))

private def discreteSigmaFst (dA : Discrete A) (dB : (a : A) → Discrete (B a)) {a a' : A}
    (b : B a) (b' : B a') : Dec (a ≡ a') → Dec (Sigma.mk (β := B) a b ≡ Sigma.mk a' b')
  | .yes p => discreteSigmaSnd dA p (dB a' (subst B p b) b')
  | .no np => .no (fun r => np (sigmaPathFst r))

/-- Decidable equality of `Σ`-types over a discrete base with discrete fibers (the base is a set by
Hedberg, so the comparison of the second components does not depend on the path of the first). -/
def discreteSigma (dA : Discrete A) (dB : (a : A) → Discrete (B a)) : Discrete (Sigma B) :=
  fun x y => discreteSigmaFst dA dB x.snd y.snd (dA x.fst y.fst)

end

end Cubical
