prelude
import Cubical.Foundations

/-! Library tests for `Cubical.Foundations`: univalence and isomorphisms compute on concrete
types, homotopy levels unfold definitionally, and the laws that hold only up to a path. -/

open Cubical

universe u

def notb : Bool → Bool
  | .true => .false
  | .false => .true

def notbNotb : (b : Bool) → notb (notb b) ≡ b
  | .true => refl _
  | .false => refl _

def notIso : Iso Bool Bool := Iso.mk notb notb notbNotb notbNotb

def notEquiv : Equiv Bool Bool := isoToEquiv notIso

-- transport along `ua` and `isoToPath` computes on closed terms
example : transport (ua notEquiv) Bool.true ≡ Bool.false := refl _
example : transport (isoToPath notIso) Bool.false ≡ Bool.true := refl _
example : transportInv (isoToPath notIso) Bool.false ≡ Bool.true := refl _
example : (pathToEquiv (ua notEquiv)).toFun Bool.true ≡ Bool.false := refl _
example : transport (trans (isoToPath notIso) (isoToPath notIso)) Bool.true ≡ Bool.true := refl _
example : transport (ua (compEquiv notEquiv notEquiv)) Bool.true ≡ Bool.true := refl _
example : transport (ua (invEquiv notEquiv)) Bool.true ≡ Bool.false := refl _
example : transport (sym (ua notEquiv)) Bool.true ≡ Bool.false := refl _
#reduce transport (isoToPath notIso) Bool.true
#reduce invEq notEquiv Bool.true

def swapIso : Iso (Prod Bool Bool) (Prod Bool Bool) :=
  Iso.mk (fun x => Prod.mk x.snd x.fst) (fun x => Prod.mk x.snd x.fst) (fun x => refl x)
    (fun x => refl x)

example : transport (isoToPath swapIso) (Prod.mk Bool.true Bool.false) ≡ Prod.mk Bool.false Bool.true :=
  refl _

-- the computation rule of univalence holds up to a path
example {A B : Type u} (e : Equiv A B) (x : A) : transport (ua e) x ≡ e.toFun x := uaβ e x
#check @univalence
#check @EquivJ
#check @EquivContr

-- homotopy levels unfold definitionally
example {A : Type u} : isOfHLevel 0 A ≡ isContr A := refl _
example {A : Type u} : isOfHLevel 1 A ≡ isProp A := refl _
example {A : Type u} : isOfHLevel 2 A ≡ isSet A := refl _
example {A : Type u} : isOfHLevel 4 A ≡ ((x y : A) → isGroupoid (x ≡ y)) := refl _

-- connections have the expected faces
example {A : Type u} (p : I → A) (j : I) : connAnd p i1 j ≡ p j := refl _
example {A : Type u} (p : I → A) (j : I) : connAnd p j i0 ≡ p i0 := refl _
example {A : Type u} (p : I → A) (j : I) : connOr p i0 j ≡ p j := refl _
example {A : Type u} (p : I → A) (j : I) : connOr p j i1 ≡ p i1 := refl _

-- funExt and happly are inverse definitionally
example {A B : Type u} {f g : A → B} (p : f ≡ g) : funExt (happly p) ≡ p := refl p

-- equivalences between propositions
example : isProp (isEquiv notb) := isPropIsEquiv notb

-- negative: without regularity, transport along `refl` is not the identity on variables
example (b : Bool) : transport (refl Bool) b ≡ b := refl b
-- ... but it is on constructors
example : transport (refl Bool) Bool.true ≡ Bool.true := refl _
-- negative: `J` does not compute on `refl` definitionally
example {A : Type u} (a : A) (P : (x : A) → a ≡ x → Type u) (d : P a (refl a)) :
    J P d (refl a) ≡ d := refl d
example {A : Type u} (a : A) (P : (x : A) → a ≡ x → Type u) (d : P a (refl a)) :
    J P d (refl a) ≡ d := JRefl P d

-- transport in type formers is definitional
example (f : Bool → Bool) :
    transport (fun i => ua notEquiv i → Bool) f ≡ fun x => coe (fun _ => Bool) i0 i1 (f (transportInv (ua notEquiv) x)) :=
  refl _
example : transport (fun i => Prod (ua notEquiv i) Bool) (Prod.mk Bool.true Bool.true) ≡
    Prod.mk Bool.false Bool.true := refl _
#check @isSetEquiv
#check @isOfHLevelSigma
#check @funExtEquiv
