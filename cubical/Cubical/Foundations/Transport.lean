/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Path

/-!
# Transport and substitution

`transport p` is `coe` along `p` from `0` to `1` (Prelude). Without regularity, transport along
`refl` is the identity only up to a path (`transportRefl`). In the Cartesian setting the inverse
transport is simply `coe` from `1` to `0`, and the round trips are filled by `coe` from a varying
start point.
-/

universe u v w

namespace Cubical

section
variable {A B : Type u}

/-- Transport backwards along a path of types (`coe` from `1` to `0`). -/
def transportInv (p : A ≡ B) (b : B) : A := coe (fun i => p i) i1 i0 b

/-- Transport along `refl` is the identity, up to a path. -/
def transportRefl (a : A) : transport (refl A) a ≡ a := fun i => coe (fun _ => A) i i1 a

/-- Transporting back and forth is the identity. -/
def transportTransportInv (p : A ≡ B) (b : B) : transport p (transportInv p b) ≡ b :=
  fun k => coe (fun i => p i) k i1 (coe (fun i => p i) i1 k b)

/-- Transporting forth and back is the identity. -/
def transportInvTransport (p : A ≡ B) (a : A) : transportInv p (transport p a) ≡ a :=
  sym (fun k => coe (fun i => p i) k i0 (coe (fun i => p i) i0 k a))

/-- Inverse transport along `refl` is the identity, up to a path. -/
def transportInvRefl (a : A) : transportInv (refl A) a ≡ a :=
  sym (fun i => coe (fun _ => A) i i0 a)

/-- `transport p a` lies over `a` along `p`. -/
def transportFiller (p : A ≡ B) (a : A) : PathP (fun i => p i) a (transport p a) :=
  fun i => coe (fun j => p j) i0 i a

/-- `transportInv p b` lies over `b` along `p`. -/
def transportInvFiller (p : A ≡ B) (b : B) : PathP (fun i => p i) (transportInv p b) b :=
  fun i => coe (fun j => p j) i1 i b

/-- Transport along `sym p` is inverse transport, up to a path. -/
def transportSym (p : A ≡ B) (b : B) : transport (sym p) b ≡ transportInv p b :=
  J (fun _ p => (b : _) → transport (sym p) b ≡ transportInv p b)
    (fun b => trans (cong (fun q => transport q b) (symRefl A))
      (trans (transportRefl b) (sym (transportInvRefl b)))) p b

/-- Transport along a composite is the composite of the transports. -/
def transportComposite {C : Type u} (p : A ≡ B) (q : B ≡ C) (a : A) :
    transport (trans p q) a ≡ transport q (transport p a) :=
  J (fun _ q => transport (trans p q) a ≡ transport q (transport p a))
    (trans (cong (fun r => transport r a) (sym (rUnit p))) (sym (transportRefl (transport p a)))) q

end

/-! ## Substitution -/

section
variable {A : Type u}

/-- Substitution: transport in a family along a path of the base. -/
def subst (B : A → Type v) {a b : A} (p : a ≡ b) (x : B a) : B b :=
  coe (fun i => B (p i)) i0 i1 x

/-- Substitution along `refl` is the identity, up to a path. -/
def substRefl (B : A → Type v) {a : A} (x : B a) : subst B (refl a) x ≡ x :=
  transportRefl x

/-- `subst` with a non-dependent family is the identity, up to a path. -/
def substConst {B : Type v} {a b : A} (p : a ≡ b) (x : B) : subst (fun _ => B) p x ≡ x :=
  transportRefl x

/-- Substitution in a family of paths `x ↦ f x ≡ g x`. -/
def substInPaths {B : Type v} (f g : A → B) {a a' : A} (p : a ≡ a') (q : f a ≡ g a) :
    subst (fun x => f x ≡ g x) p q ≡ trans (sym (cong f p)) (trans q (cong g p)) :=
  J (fun _ p => subst (fun x => f x ≡ g x) p q ≡ trans (sym (cong f p)) (trans q (cong g p)))
    (trans (substRefl (fun x => f x ≡ g x) q)
      (trans (rUnit q) (trans (lUnit (trans q (refl (g a))))
        (cong (fun r => trans r (trans q (refl (g a)))) (sym (symRefl (f a))))))) p

/-- Transport in the family `x ↦ a ≡ x` is post-composition. -/
def transportPathRight {a b c : A} (p : b ≡ c) (q : a ≡ b) :
    transport (fun i => a ≡ p i) q ≡ trans q p :=
  fromPathP (transFiller q p)

/-- Transport in the family `x ↦ x ≡ a` is pre-composition with the inverse. -/
def transportPathLeft {a b c : A} (p : b ≡ c) (q : b ≡ a) :
    transport (fun i => p i ≡ a) q ≡ trans (sym p) q :=
  J (fun _ p => transport (fun i => p i ≡ a) q ≡ trans (sym p) q)
    (trans (transportRefl q)
      (trans (lUnit q) (cong (fun r => trans r q) (sym (symRefl b))))) p

/-- Dependent paths over a path in the family `x ↦ a ≡ x` are composition squares. -/
def pathPToTrans {a b c : A} {p : b ≡ c} {q : a ≡ b} {r : a ≡ c}
    (s : PathP (fun i => a ≡ p i) q r) : trans q p ≡ r :=
  trans (sym (transportPathRight p q)) (fromPathP s)

/-- The converse of `pathPToTrans`. -/
def transToPathP {a b c : A} {p : b ≡ c} {q : a ≡ b} {r : a ≡ c}
    (s : trans q p ≡ r) : PathP (fun i => a ≡ p i) q r :=
  toPathP (trans (transportPathRight p q) s)

end

/-! ## Transport in type formers (definitional, by the Kan rules) -/

section
variable {A B : I → Type u}

/-- Transport of a function: conjugation by the transports of domain and codomain. -/
def coeFun (f : A i0 → B i0) :
    coe (fun i => A i → B i) i0 i1 f ≡ fun x => coe B i0 i1 (f (coe A i1 i0 x)) := refl _

/-- Transport of a pair is componentwise. -/
def coeProd (x : Prod (A i0) (B i0)) :
    coe (fun i => Prod (A i) (B i)) i0 i1 x ≡ Prod.mk (coe A i0 i1 x.fst) (coe B i0 i1 x.snd) :=
  refl _

end

/-! ## Further forms of `J` -/

section
variable {A : Type u}

/-- `J` for a family that depends only on the endpoint. -/
def JConst {a : A} (P : A → Type v) (d : P a) {b : A} (p : a ≡ b) : P b := subst P p d

/-- `J` on `refl`, phrased with `subst`. -/
def JConstRefl {a : A} (P : A → Type v) (d : P a) : JConst P d (refl a) ≡ d := substRefl P d

end

end Cubical
