prelude
import Cubical.Prelude

/-! Higher inductive types: path constructors in the inductive command. -/

open Cubical

universe u v

inductive S1 : Type where
  | base : S1
  | loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]

#check @S1.loop
#check @S1.rec

example : S1.loop i0 ≡ S1.base := refl _

inductive Circle : Type where
  | base : Circle
  | loop : base ≡ base

#check @Circle.loop

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

#check @Susp.merid

inductive Torus : Type where
  | point : Torus
  | line1 : point ≡ point
  | line2 : point ≡ point
  | square : PathP (fun i => line1 i ≡ line1 i) (fun j => line2 j) (fun j => line2 j)

#check @Torus.square

-- the recursor computes on point and path constructors
def S1.elim {A : Type u} (a : A) (p : a ≡ a) : S1 → A :=
  fun x => S1.rec (motive := fun _ => A) (base := a) (loop := fun i => inS (p i)) x

#reduce fun {A : Type} (a : A) (p : a ≡ a) => S1.elim a p S1.base
#reduce fun {A : Type} (a : A) (p : a ≡ a) (i : I) => S1.elim a p (S1.loop i)
-- the boundary of a path constructor reduces
example : S1.loop i1 ≡ S1.base := refl _
-- negative: wrong boundary for the minor premise
def S1.bad {A : Type u} (a b : A) : S1 → A :=
  fun x => S1.rec (motive := fun _ => A) (base := a) (loop := fun _ => inS b) x
