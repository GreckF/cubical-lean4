/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Foundations.Equiv

/-!
# Univalence

`ua` (defined with `Glue` in `Cubical.Glue`) turns equivalences into paths of types. Its
computation rule `uaβ` holds up to a path (no regularity), as does `uaIdEquiv`. `univalence` is
the equivalence `(A ≡ B) ≃ Equiv A B` given by `pathToEquiv` and `ua`. `unglueIsEquiv` proves that
`unglue` is an equivalence for every `Glue` type; it gives the contractibility of
`Σ A, Equiv A B` (`EquivContr`) and the induction principle `EquivJ`.
-/

universe u v

namespace Cubical

section
variable {A B : Type u}

/-- `unglue` out of `ua e i`: `e` at `i = 0`, the identity at `i = 1`. -/
def uaUnglue (e : Equiv A B) (i : I) (x : ua e i) : B :=
  unglue (A := B) (φ := F.or (F.eq i i0) (F.eq i i1)) (T := uaTypes A B i)
    (e := sys (A := fun o => Equiv (uaTypes A B i o) B)
      (fun _ => e : IsOne (F.eq i i0) → Equiv A B)
      (fun _ => idEquiv B : IsOne (F.eq i i1) → Equiv B B)) x

/-- A path `e x ≡ y` gives a dependent path from `x` to `y` over `ua e`. -/
def uaGlue (e : Equiv A B) {x : A} {y : B} (p : e.toFun x ≡ y) : PathP (fun i => ua e i) x y :=
  fun i => glue (A := B) (φ := F.or (F.eq i i0) (F.eq i i1)) (T := uaTypes A B i)
    (e := sys (A := fun o => Equiv (uaTypes A B i o) B)
      (fun _ => e : IsOne (F.eq i i0) → Equiv A B)
      (fun _ => idEquiv B : IsOne (F.eq i i1) → Equiv B B))
    ([i = 0 ↦ x, i = 1 ↦ y]) (inS (p i))

/-- The computation rule of univalence: transport along `ua e` is `e`, up to a path. -/
def uaβ (e : Equiv A B) (x : A) : transport (ua e) x ≡ e.toFun x :=
  sym (fun i => uaUnglue e i (coe (fun j => ua e j) i0 i x))

/-- Inverse transport along `ua e` is the inverse of `e`, up to a path. -/
def uaβInv (e : Equiv A B) (y : B) : transportInv (ua e) y ≡ invEq e y :=
  trans (sym (retEq e (transportInv (ua e) y)))
    (cong (invEq e) (trans (sym (uaβ e (transportInv (ua e) y))) (transportTransportInv (ua e) y)))

/-- Transport along a path of types, as an equivalence. -/
def pathToEquiv (p : A ≡ B) : Equiv A B :=
  Equiv.mk (transport p) (coeIsEquiv (fun i => p i) i0 i1)

/-- `pathToEquiv refl` is the identity equivalence, up to a path. -/
def pathToEquivRefl : pathToEquiv (refl A) ≡ idEquiv A :=
  equivEq (funExt fun a => transportRefl a)

/-- `ua` of the identity equivalence is `refl`, up to a path. -/
def uaIdEquiv : ua (idEquiv A) ≡ refl A :=
  fun i j => Glue A (φ := F.or (F.eq i i1) (F.or (F.eq j i0) (F.eq j i1))) (fun _ => A)
    (fun _ => idEquiv A)

/-- `pathToEquiv` inverts `ua`. -/
def pathToEquivUa (e : Equiv A B) : pathToEquiv (ua e) ≡ e :=
  equivEq (funExt fun x => uaβ e x)

/-- `ua` inverts `pathToEquiv`. -/
def uaPathToEquiv (p : A ≡ B) : ua (pathToEquiv p) ≡ p :=
  J (fun _ p => ua (pathToEquiv p) ≡ p) (trans (cong ua pathToEquivRefl) uaIdEquiv) p

/-- Univalence, as an isomorphism. -/
def univalenceIso : Iso (A ≡ B) (Equiv A B) :=
  Iso.mk pathToEquiv ua pathToEquivUa uaPathToEquiv

/-- The univalence axiom (a theorem here): `pathToEquiv` is an equivalence. -/
def univalence : Equiv (A ≡ B) (Equiv A B) := isoToEquiv univalenceIso

/-- `ua` is an equivalence. -/
def uaEquiv : Equiv (Equiv A B) (A ≡ B) := isoToEquiv (invIso univalenceIso)

/-- Paths of types are equal when the transports along them are. -/
def uaInj {e f : Equiv A B} (p : ua e ≡ ua f) : e ≡ f :=
  trans (sym (pathToEquivUa e)) (trans (cong pathToEquiv p) (pathToEquivUa f))

/-- Isomorphic types are equal. -/
def isoToPath (i : Iso A B) : A ≡ B := ua (isoToEquiv i)

/-- Transport along `isoToPath i` is `i.toFun`, up to a path. -/
def isoToPathβ (i : Iso A B) (x : A) : transport (isoToPath i) x ≡ i.toFun x :=
  uaβ (isoToEquiv i) x

end

/-! ## `unglue` is an equivalence -/

section
variable (B : Type u) {φ : F} (T : Partial φ (Type u)) (e : PartialP φ (fun o => Equiv (T o) B))

/-- `unglue` is an equivalence: over `b`, the fiber is contractible because the fibers of the
partial equivalences are. -/
def unglueIsEquiv : isEquiv (fun (x : Glue B T e) => unglue x) := fun b =>
  Sigma.mk
    (Sigma.mk
      (glue (fun o => (equivCtr (e o) b).fst)
        (inS (hcom (φ := φ) i1 i0 (fun k o => (equivCtr (e o) b).snd k) (inS b))))
      (fun j => hcom (φ := φ) i1 j (fun k o => (equivCtr (e o) b).snd k) (inS b)))
    (fun v => fun i =>
      Sigma.mk
        (glue (fun o => (equivCtrPath (e o) b v i).fst)
          (inS (hcom i1 i0 (fun k => sys (φ := φ) (A := fun _ => B) (fun o => (equivCtrPath (e o) b v i).snd k)
            ([i = 0 ↦ hcom (φ := φ) i1 k (fun l o => (equivCtr (e o) b).snd l) (inS b),
              i = 1 ↦ v.snd k])) (inS b))))
        (fun j => hcom i1 j (fun k => sys (φ := φ) (A := fun _ => B) (fun o => (equivCtrPath (e o) b v i).snd k)
            ([i = 0 ↦ hcom (φ := φ) i1 k (fun l o => (equivCtr (e o) b).snd l) (inS b),
              i = 1 ↦ v.snd k])) (inS b)))

/-- `unglue` as an equivalence. -/
def unglueEquiv : Equiv (Glue B T e) B := Equiv.mk (fun x => unglue x) (unglueIsEquiv B T e)

end

/-- The types equivalent to `B` form a contractible type (via `unglueEquiv`). -/
def EquivContr (B : Type u) : isContr (Sigma (fun (A : Type u) => Equiv A B)) :=
  Sigma.mk (Sigma.mk B (idEquiv B)) (fun w => fun i =>
    Sigma.mk (Glue B (φ := F.or (F.eq i i0) (F.eq i i1)) ([i = 0 ↦ B, i = 1 ↦ w.fst])
        ([i = 0 ↦ idEquiv B, i = 1 ↦ w.snd]))
      (unglueEquiv B (φ := F.or (F.eq i i0) (F.eq i i1)) ([i = 0 ↦ B, i = 1 ↦ w.fst])
        ([i = 0 ↦ idEquiv B, i = 1 ↦ w.snd])))

/-- Induction on equivalences: to prove a property of all equivalences into `B`, it suffices to
prove it for the identity. -/
def EquivJ {B : Type u} (P : (A : Type u) → Equiv A B → Type v) (r : P B (idEquiv B))
    {A : Type u} (e : Equiv A B) : P A e :=
  subst (fun (w : Sigma (fun (A : Type u) => Equiv A B)) => P w.fst w.snd)
    (isContrToIsProp (EquivContr B) (Sigma.mk B (idEquiv B)) (Sigma.mk A e)) r

section
variable {A B C : Type u}

/-- Propositional extensionality: logically equivalent propositions are equal. -/
def propExt (hA : isProp A) (hB : isProp B) (f : A → B) (g : B → A) : A ≡ B :=
  isoToPath (Iso.mk f g (fun b => hB (f (g b)) b) (fun a => hA (g (f a)) a))

/-- `pathToEquiv` turns composition of paths into composition of equivalences. -/
def pathToEquivTrans (p : A ≡ B) (q : B ≡ C) :
    pathToEquiv (trans p q) ≡ compEquiv (pathToEquiv p) (pathToEquiv q) :=
  equivEq (funExt fun a => transportComposite p q a)

/-- `ua` turns composition of equivalences into composition of paths. -/
def uaCompEquiv (e : Equiv A B) (f : Equiv B C) : ua (compEquiv e f) ≡ trans (ua e) (ua f) :=
  trans (cong ua (equivEq (e := compEquiv e f) (f := pathToEquiv (trans (ua e) (ua f)))
      (funExt fun a =>
      trans (sym (uaβ f (e.toFun a))) (trans (cong (transport (ua f)) (sym (uaβ e a)))
        (sym (transportComposite (ua e) (ua f) a))))))
    (uaPathToEquiv (trans (ua e) (ua f)))

/-- `ua` turns the inverse equivalence into the inverse path. -/
def uaInvEquiv (e : Equiv A B) : ua (invEquiv e) ≡ sym (ua e) :=
  EquivJ (fun _ e => ua (invEquiv e) ≡ sym (ua e))
    (trans (cong ua (equivEq (e := invEquiv (idEquiv B)) (f := idEquiv B) (refl _)))
      (trans uaIdEquiv
      (trans (sym (symRefl B)) (cong sym (sym uaIdEquiv))))) e

end

end Cubical
