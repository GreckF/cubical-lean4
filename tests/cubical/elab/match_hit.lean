prelude
import Cubical.Prelude

/-! Pattern matching on higher inductive types in cubical mode: path-constructor clauses, boundary
checks, computation on `T.hcom`, recursion through path constructors (truncations, set quotients),
`casesOn` for higher inductive types. -/

open Cubical

universe u v

inductive S1 : Type where
  | base : S1
  | loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]

#check @S1.casesOn

def S1.elim {A : Type u} (a : A) (p : a ≡ a) : S1 → A
  | .base => a
  | .loop i => p i

#print S1.elim
#reduce fun {A : Type} (a : A) (p : a ≡ a) (i : I) => S1.elim a p (S1.loop i)

-- the loop-space style map `S1 → S1` winding twice
def double : S1 → S1
  | .base => .base
  | .loop i => trans (fun i => S1.loop i) (fun i => S1.loop i) i

#reduce fun (i : I) => double (S1.loop i)
-- computation on the formal composition, given by the recursor (no clause needed)
#reduce fun (r s : I) (u : I → Partial (F.eq r i0) S1) (cap : Sub S1 (F.eq r i0) (u r)) =>
  S1.elim Bool.true (fun _ => Bool.true) (S1.hcom r s u cap)

-- several scrutinees, path constructor in the first one
def f2 : S1 → Bool → S1
  | .base, _ => .base
  | .loop i, .true => .loop i
  | .loop _, .false => .base

#print f2

-- dependent elimination
def S1.ind {B : S1 → Type u} (b : B .base) (l : PathP (fun i => B (.loop i)) b b) : (x : S1) → B x
  | .base => b
  | .loop i => l i

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

def Susp.map {A B : Type u} (f : A → B) : Susp A → Susp B
  | .north => .north
  | .south => .south
  | .merid a i => .merid (f a) i

#print Susp.map

def suspBoolToS1 : Susp Bool → S1
  | .north => .base
  | .south => .base
  | .merid .false i => .loop i
  | .merid .true _ => .base

#reduce fun (i : I) => suspBoolToS1 (Susp.merid Bool.false i)

def isProp (A : Type u) : Type u := (x y : A) → x ≡ y
def isSet (A : Type u) : Type u := (x y : A) → (p q : x ≡ y) → p ≡ q

inductive Trunc (A : Type u) : Type u where
  | inc (a : A) : Trunc A
  | squash (x y : Trunc A) : x ≡ y

-- elimination into a proposition: recursive calls on the endpoints of `squash`
def Trunc.elim {A : Type u} {B : Type v} (hB : isProp B) (f : A → B) : Trunc A → B
  | .inc a => f a
  | .squash x y i => hB (Trunc.elim hB f x) (Trunc.elim hB f y) i

#reduce fun {A B : Type} (hB : isProp B) (f : A → B) (a : A) => Trunc.elim hB f (Trunc.inc a)

inductive SetQuot (A : Type u) (R : A → A → Type u) : Type u where
  | mk (a : A) : SetQuot A R
  | eq (a b : A) (r : R a b) : mk a ≡ mk b
  | trunc (x y : SetQuot A R) (p q : x ≡ y) : p ≡ q

-- lifting to a set quotient: recursive calls through path-typed fields
def SetQuot.lift {A : Type u} {R : A → A → Type u} {B : Type u} (f : A → B)
    (hf : (a b : A) → R a b → f a ≡ f b) (hB : isSet B) : SetQuot A R → B
  | .mk a => f a
  | .eq a b r i => hf a b r i
  | .trunc x y p q i j =>
    hB (SetQuot.lift f hf hB x) (SetQuot.lift f hf hB y)
      (fun k => SetQuot.lift f hf hB (p k)) (fun k => SetQuot.lift f hf hB (q k)) i j

#reduce fun {A : Type} {R : A → A → Type} (f : A → Bool) hf hB (a b : A) (r : R a b) (i : I) =>
  SetQuot.lift f hf hB (SetQuot.eq a b r i)

inductive Torus : Type where
  | point : Torus
  | line1 : point ≡ point
  | line2 : point ≡ point
  | square : PathP (fun i => line1 i ≡ line1 i) (fun j => line2 j) (fun j => line2 j)

def t2c : Torus → Prod S1 S1
  | .point => (.base, .base)
  | .line1 i => (.loop i, .base)
  | .line2 j => (.base, .loop j)
  | .square i j => (.loop i, .loop j)

def c2t : Prod S1 S1 → Torus
  | (.base, .base) => .point
  | (.loop i, .base) => .line1 i
  | (.base, .loop j) => .line2 j
  | (.loop i, .loop j) => .square i j

#reduce fun (i j : I) => t2c (Torus.square i j)
#reduce fun (i j : I) => c2t (t2c (Torus.square i j))

-- the integers as a higher inductive type
inductive Int : Type where
  | pos (n : Nat) : Int
  | neg (n : Nat) : Int
  | posneg : pos 0 ≡ neg 0

def Int.isZero : Int → Bool
  | .pos .zero => .true
  | .pos (.succ _) => .false
  | .neg 0 => .true
  | .neg (.succ _) => .false
  | .posneg _ => .true

def Int.negate : Int → Int
  | .pos n => .neg n
  | .neg n => .pos n
  | .posneg i => sym (fun i => Int.posneg i) i

def Int.succ : Int → Int
  | .pos n => .pos (.succ n)
  | .neg .zero => .pos 1
  | .neg (.succ n) => .neg n
  | .posneg _ => .pos 1

#reduce fun (i : I) => Int.isZero (Int.posneg i)
#reduce Int.negate (Int.negate (Int.pos 2))
#reduce Int.succ (Int.neg 2)
#reduce fun (i : I) => Int.succ (Int.posneg i)

-- nested splits in a path-constructor case are compiled in path mode
def suspBoolInd (B : Susp Bool → Type) (n : B .north) (s : B .south)
    (pt : PathP (fun i => B (.merid .true i)) n s) (pf : PathP (fun i => B (.merid .false i)) n s) :
    (x : Susp Bool) → B x
  | .north => n
  | .south => s
  | .merid .true i => pt i
  | .merid .false i => pf i

#reduce fun (B : Susp Bool → Type) n s pt pf (i : I) => suspBoolInd B n s pt pf (Susp.merid Bool.false i)

-- two higher inductive scrutinees
def pair : S1 → S1 → Prod S1 S1
  | .base, y => (.base, y)
  | .loop i, .base => (.loop i, .base)
  | .loop i, .loop j => (.loop i, .loop j)

#reduce fun (i j : I) => pair (S1.loop i) (S1.loop j)

-- recursion with a higher inductive argument varying in the recursive calls
def windN : Nat → S1 → S1
  | .zero, x => x
  | .succ n, .base => windN n .base
  | .succ n, .loop i => windN n (.loop i)

#reduce fun (i : I) => windN 2 (S1.loop i)

def Trunc.map {A B : Type u} (f : A → B) : Trunc A → Trunc B
  | .inc a => .inc (f a)
  | .squash x y i => .squash (Trunc.map f x) (Trunc.map f y) i

#reduce fun {A B : Type} (f : A → B) (a b : A) (i : I) =>
  Trunc.map f (Trunc.squash (Trunc.inc a) (Trunc.inc b) i)
