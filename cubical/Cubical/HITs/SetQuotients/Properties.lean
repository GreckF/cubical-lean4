/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.HITs.SetQuotients
import Cubical.Foundations.Univalence
import Cubical.Foundations.SigmaPath

/-!
# Effectivity of set quotients

For a proposition-valued equivalence relation `R`, `mk a ≡ mk b` is equivalent to `R a b`
(agda/cubical `Cubical.HITs.SetQuotients.Properties`, `effective`). The proof defines, for each
`a`, the family `fun x => "R a x"` of propositions over the quotient, by recursion into the set of
propositions `hProp`, which is a set by univalence.
-/

universe u v w

namespace Cubical

namespace SetQuot

section
variable {A : Type u} {B : A → Type v}

/-- Paths in a `Σ`-type of propositions are equal when their first components are. -/
def sigmaPropPathEq (h : (a : A) → isProp (B a)) {x y : Sigma B} {p q : x ≡ y}
    (e : sigmaPathFst p ≡ sigmaPathFst q) : p ≡ q :=
  fun i => fun j => Sigma.mk (e i j)
    (isPropToSquareP (B := fun i j => B (e i j)) (fun i j => h (e i j))
      (r := fun _ => x.snd) (s := fun _ => y.snd) (fun j => (p j).snd) (fun j => (q j).snd) i j)

end

/-- The type of propositions is a set. -/
def isSetHProp : isSet hProp.{v} := fun P Q =>
  isPropRetract (fun p => pathToEquiv (sigmaPathFst p))
    (fun e => sigmaEqProp (fun _ => isPropIsOfHLevel 1) (ua e))
    (fun p => sigmaPropPathEq (fun _ => isPropIsOfHLevel 1) (uaPathToEquiv (sigmaPathFst p)))
    (isPropEquivProp Q.snd)

variable {A : Type u} {R : A → A → Type v} (hR : (a b : A) → isProp (R a b))
  (rRefl : (a : A) → R a a) (rSym : {a b : A} → R a b → R b a)
  (rTrans : {a b c : A} → R a b → R b c → R a c)

/-- `fun x => R a x` as a family of propositions over the quotient. -/
def relProp (a : A) : SetQuot A R → hProp.{v} :=
  rec' isSetHProp (fun b => Sigma.mk (R a b) (hR a b))
    (fun b b' r => sigmaEqProp (fun _ => isPropIsOfHLevel 1)
      (propExt (hR a b) (hR a b') (fun x => rTrans x r) (fun x => rTrans x (rSym r))))

/-- Set quotients by equivalence relations are effective. -/
def effective {a b : A} (p : (mk a : SetQuot A R) ≡ mk b) : R a b :=
  transport (fun i => (relProp hR rSym rTrans a (p i)).fst) (rRefl a)

/-- `mk a ≡ mk b` is equivalent to `R a b`. -/
def effectiveIso (a b : A) : Iso ((mk a : SetQuot A R) ≡ mk b) (R a b) :=
  Iso.mk (effective hR rRefl rSym rTrans) eqP
    (fun r => hR a b _ r) (fun p => isSetSetQuot _ _ _ p)

def effectiveEquiv (a b : A) : Equiv ((mk a : SetQuot A R) ≡ mk b) (R a b) :=
  isoToEquiv (effectiveIso hR rRefl rSym rTrans a b)

end SetQuot

end Cubical
