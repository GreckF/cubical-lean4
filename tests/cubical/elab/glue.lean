prelude
import Cubical

/-! Glue types, univalence and composition in the universe (DESIGN Sect. 5). -/

open Cubical

universe u

variable {A B : Type u} (e : Equiv A B)

-- the boundary of `ua`
example : ua e i0 ≡ A := refl A
example : ua e i1 ≡ B := refl B
-- negative: `ua e i0` is not `B`
example : ua e i0 ≡ B := refl B

-- `glue` / `unglue`
example (i : I) (a : A) :
    unglue (A := B) (φ := F.eq i i0) (T := fun _ => A) (e := fun _ => e) (glue (fun _ => a) (inS (e.toFun a)))
      ≡ e.toFun a :=
  refl _
-- at `φ = ⊤`, `Glue` is the glued type and `glue` its element
example (a : A) : (glue (A := B) (φ := F.top) (T := fun _ => A) (e := fun _ => e) (fun _ => a) (inS (e.toFun a)) : A) ≡ a :=
  refl a
-- negative: the base must be the image of the glued element
example (i : I) (a : A) (b : B) : Glue B (φ := F.eq i i0) (fun _ => A) (fun _ => e) := glue (fun _ => a) (inS b)

-- transport along `ua` of the negation of `Bool`
variable (notIsEquiv : isEquiv Bool.not)

def notEquiv' : Equiv Bool Bool := Equiv.mk Bool.not notIsEquiv

example : transport (ua (notEquiv' notIsEquiv)) Bool.true ≡ Bool.false := refl _
example : transport (ua (notEquiv' notIsEquiv)) Bool.false ≡ Bool.true := refl _
-- negative
example : transport (ua (notEquiv' notIsEquiv)) Bool.true ≡ Bool.true := refl _
example : transport (ua (idEquiv Bool)) Bool.true ≡ Bool.true := refl _

-- composition in the universe: `trans (refl Bool) (ua not)` transports `true` to `false`
example : transport (trans (refl Bool) (ua (notEquiv' notIsEquiv))) Bool.true ≡ Bool.false := refl _
-- `trans (ua not) (ua not)` transports `true` to `true`
example : transport (trans (ua (notEquiv' notIsEquiv)) (ua (notEquiv' notIsEquiv))) Bool.true ≡ Bool.true :=
  refl _
