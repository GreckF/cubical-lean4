prelude
import Cubical

/-!
Holes in the body of a path lambda report their boundary: the faces of the enclosing path
lambdas, with the endpoints of outer dimensions applied to the inner ones.
-/

open Cubical

-- one dimension, anonymous and named holes
def sym1 {A : Type} {a b : A} (p : a ≡ b) : b ≡ a := fun i => _
def sym2 {A : Type} {a b : A} (p : a ≡ b) : b ≡ a := fun i => ?goal

-- two dimensions: four faces
def sq {A : Type} (a : A) (p : a ≡ a) : PathP (fun i => p i ≡ a) p (refl a) := fun i j => ?g

-- a dependent line
def dep {A : I → Type} (a : A i0) (b : A i1) : PathP A a b := fun i => ?h

-- holes that fit their boundary are solved as before
def solved {A : Type} (a : A) : a ≡ a := fun _ => _
