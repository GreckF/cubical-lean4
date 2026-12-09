prelude
import Cubical

/-! Conversion rules of `Glue` and of formal compositions in the universe (`box`/`cap`) in the
elaborator: eta, boundary reductions, and `unglue`/`cap` computation (DESIGN Sect. 5). -/

open Cubical

universe u

variable {A T : Type u} (e : Equiv T A) (i j : I)

abbrev G (i : I) : Type u := Glue A (φ := F.eq i i0) (fun _ => T) (fun _ => e)

-- Glue eta: `x ≡ glue (fun _ => x) (inS (unglue x))`
example (x : G e i) : x ≡ glue (fun _ => x) (inS (unglue x)) := refl x
example (x : G e i) : (glue (fun _ => x) (inS (unglue x)) : G e i) ≡ x := refl x
-- two `glue`s with the same components
example (y : T) :
    (glue (φ := F.eq i i0) (T := fun _ => T) (e := fun _ => e) (fun _ => y) (inS (e.toFun y)) : G e i) ≡
      glue (fun _ => y) (inS (e.toFun y)) := refl _
-- unglue of glue, and the boundary
example (t : T) : unglue (glue (A := A) (φ := F.eq i i0) (T := fun _ => T) (e := fun _ => e) (fun _ => t) (inS (e.toFun t))) ≡ e.toFun t :=
  refl _
example (x : G e i0) : unglue (A := A) (φ := F.eq i0 i0) (T := fun _ => T) (e := fun _ => e) x ≡ e.toFun x :=
  refl _
example (t : T) : (glue (A := A) (φ := F.eq i0 i0) (T := fun _ => T) (e := fun _ => e) (fun _ => t) (inS (e.toFun t)) : T) ≡ t :=
  refl t
-- conversion by eta inside a function
example : (fun (x : G e i) => x) ≡ (fun (x : G e i) => glue (fun _ => x) (inS (unglue x))) := refl _
-- negative: different elements
example (x y : G e i) : x ≡ glue (fun _ => y) (inS (unglue y)) := refl x
-- negative: ill-typed eta expansion (the base is not the image of the boundary)
example (x : G e i) (a : A) : x ≡ glue (fun _ => x) (inS a) := refl x

/-! Formal compositions in the universe -/

abbrev H (j : I) : Type u :=
  hcom i0 i1 (φ := F.or (F.eq j i0) (F.eq j i1)) (fun _ _ => A) (inS A)

example (x : H (A := A) j) :
    x ≡ box (fun _ => x) (inS (cap x)) := refl x
example (x : H (A := A) j) :
    box (r := i0) (s := i1) (φ := F.or (F.eq j i0) (F.eq j i1)) (B := fun _ _ => A) (A := inS A)
      (fun _ => x) (inS (cap x)) ≡ x := refl x
example (x : H (A := A) j) : (fun (y : H (A := A) j) => y) x ≡ box (fun _ => x) (inS (cap x)) := refl x
example (a : A) : cap (box (r := i0) (s := i1) (φ := F.or (F.eq j i0) (F.eq j i1)) (B := fun _ _ => A) (A := inS A)
    (fun _ => a) (inS (coe (fun _ => A) i1 i0 a))) ≡ coe (fun _ => A) i1 i0 a := refl _
example (x : H (A := A) i0) :
    cap (r := i0) (s := i1) (φ := F.or (F.eq i0 i0) (F.eq i0 i1)) (B := fun _ _ => A) (A := inS A) x
      ≡ coe (fun _ => A) i1 i0 x := refl _
example (a : A) : (box (r := i) (s := i) (φ := F.eq j i0) (B := fun _ _ => A) (A := inS A) (fun _ => a) (inS a) : A) ≡ a :=
  refl a
-- negative: different elements
example (x y : H (A := A) j) : x ≡ box (fun _ => y) (inS (cap y)) := refl x
-- negative: ill-typed eta expansion
example (x : H (A := A) j) (a : A) : x ≡ box (fun _ => x) (inS a) := refl x
