prelude
import Cubical.HITs

/-! Library tests for `Cubical.HITs`: computation of the eliminators of the interval, suspensions,
spheres, the torus, pushouts, truncations and set quotients on point and path constructors. -/

open Cubical

-- the interval: the contraction is `seg` at `one`, and `funExt'` computes
#reduce fun (i : I) => Interval.contraction .one i
#reduce fun {A : Type} (a b : A) (p : a ≡ b) (i : I) => Interval.rec' p (Interval.seg i)
example {A B : Type} (f g : A → B) (h : (x : A) → f x ≡ g x) (x : A) (i : I) :
    Interval.funExt' h i x ≡ h x i := refl _

-- the circle
#reduce fun (i : I) => S1.double (S1.loop i)
#reduce fun {A : Type} (a : A) (p : a ≡ a) (i : I) => S1.rec' a p (S1.loop i)

-- `Susp Bool` and `S1`: the round trip on points and on paths
#reduce s1ToSuspBool (suspBoolToS1 Susp.north)
#reduce fun (i : I) => suspBoolToS1 (Susp.merid .false i)
#reduce fun (i : I) => s1ToSuspBool (suspBoolToS1 (Susp.merid .false i))
example (i : I) : Susp.map Bool.not (Susp.merid .true i) ≡ Susp.merid .false i := refl _
example {A : Type} (x : Susp A) : Susp.map (fun a => a) x ≡ x := Susp.map_id x

-- spheres
#reduce fun (i j : I) => suspS1ToS2 (Susp.merid (S1.loop i) j)
#reduce Sphere.pt 3
example : Sphere 1 ≡ Susp Bool := refl _

-- the torus is the product of two circles
#reduce fun (i j : I) => Torus.t2c (Torus.square i j)
#reduce fun (i j : I) => Torus.c2t (Torus.t2c (Torus.square i j))
example (x : Prod S1 S1) : Torus.t2c (Torus.c2t x) ≡ x := Torus.t2c_c2t x

-- pushouts: the suspension as a pushout, wedges
#reduce fun (i : I) => pushoutToSusp (suspToPushout (Susp.merid Bool.true i))
#reduce fun (i : I) => Wedge.toProd (Wedge.glueP (a := Bool.true) (b := Bool.false) i)
#reduce fun (i : I) => Wedge.fold (Wedge.glueP (a := Bool.true) (b := Bool.true) i)

-- truncations and quotients
#reduce fun {A B : Type} (hB : (x y : B) → x ≡ y) (f : A → B) (a : A) => PropTrunc.rec' hB f (.inc a)
#reduce fun {A B : Type} (f : A → B) (a b : A) (i : I) => PropTrunc.map f (.squash (.inc a) (.inc b) i)
#reduce fun {A B : Type} (hB : (x y : B) → (p q : x ≡ y) → p ≡ q) (f : A → B) (a : A) =>
  SetTrunc.rec' hB f (.inc a)
#reduce fun {A : Type} {R : A → A → Type} {B : Type} hB (f : A → B) hf (a b : A) (r : R a b) (i : I) =>
  SetQuot.rec' hB f hf (SetQuot.eq a b r i)
-- `propPathP` has the given endpoints
example {B : I → Type} (hB : (i : I) → (x y : B i) → x ≡ y) (b0 : B i0) (b1 : B i1) :
    isPropToPathP hB b0 b1 i0 ≡ b0 := refl _
example {B : I → Type} (hB : (i : I) → (x y : B i) → x ≡ y) (b0 : B i0) (b1 : B i1) :
    isPropToPathP hB b0 b1 i1 ≡ b1 := refl _
-- negative: a recursor into a non-proposition needs the proof that it is one
def bad {A : Type} (f : A → Bool) : PropTrunc A → Bool
  | .inc a => f a
  | .squash _ _ _ => Bool.true
-- equivalences: transport along `Torus ≡ S1 × S1` and `Susp Bool ≡ S1` is the map, up to a path
-- (no regularity: the result is a composition with an empty system in the higher inductive type)
example : transport Torus.pathS1S1 Torus.point ≡ Prod.mk S1.base S1.base := isoToPathβ _ _
example : transport suspBoolPathS1 Susp.south ≡ S1.base := isoToPathβ _ _
#reduce fun (i : I) => (Susp.mapIso (Iso.refl' Bool)).toFun (Susp.merid .true i)
-- effectivity of set quotients computes on the generating paths
def T : Bool → Bool → Type := fun _ _ => Unit
def hT : (a b : Bool) → isProp (T a b) := fun _ _ x y => match x, y with | .unit, .unit => refl _
#reduce SetQuot.effective (R := T) hT (fun _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ _ => PUnit.unit)
  (SetQuot.eqP (a := Bool.true) (b := Bool.false) PUnit.unit)
