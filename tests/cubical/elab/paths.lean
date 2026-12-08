prelude
import Cubical.Prelude

/-! Paths: path abstraction, application, endpoints, and the library operations. -/

open Cubical

universe u v

variable {A : Type u} {a b c : A}

#check (refl a : a ≡ a)
#check fun (p : a ≡ b) => p i0

-- endpoints of a path reduce
example (p : a ≡ b) : p i0 ≡ a := refl a
example (p : a ≡ b) : p i1 ≡ b := refl b
-- negative: wrong endpoint
example (p : a ≡ b) : p i0 ≡ b := refl b
-- path abstraction checks the endpoints
example (a b : A) : a ≡ b := fun _ => a

-- path application inside a lambda
example (p : a ≡ b) : a ≡ b := fun i => p i
-- eta
example (p : a ≡ b) : (fun i => p i : a ≡ b) ≡ p := refl p

example (p : a ≡ b) : b ≡ a := sym p
example (p : a ≡ b) (q : b ≡ c) : a ≡ c := trans p q
example (p : a ≡ b) : sym p i0 ≡ b := refl b
example (p : a ≡ b) (q : b ≡ c) : trans p q i1 ≡ c := refl c

-- funExt computes
example {B : Type v} (f : A → B) : funExt (fun x => refl (f x)) ≡ refl f := refl _

-- two-dimensional paths
example (p : a ≡ b) : PathP (fun _ => a ≡ b) p p := fun _ j => p j
example (p : a ≡ b) :
    PathP (fun i => a ≡ hcom i0 i1 (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS a)) (refl a) p :=
  fun i j => hcom i0 j (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS a)
-- negative: the cap does not agree with the system
example (p : a ≡ b) (i : I) : A := hcom i0 i1 (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS b)
