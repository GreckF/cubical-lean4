prelude
import Cubical.Prelude

/-! `noConfusion` over paths in cubical mode (encode–decode): `T.noConfusionType`,
`T.noConfusion` and the injectivity lemmas `T.c.inj`, for inductive types and families without
path constructors. Nothing is generated for higher inductive types. -/

open Cubical

universe u

#check @Nat.noConfusionType
#check @Nat.noConfusion
#check @Nat.succ.inj
#check @List.cons.inj
#check @Bool.noConfusion
#check @Sum.inl.inj
#check @Prod.mk.inj
#check @Sigma.mk.inj

-- the code computes on constructors
example (P : Type) (n : Nat) (x : P) : Nat.noConfusionType P (Nat.succ n) Nat.zero := x
example (P : Type) (n m : Nat) (p : n ≡ m) : Nat.noConfusionType P (Nat.succ n) (Nat.succ m) :=
  fun k => k p

/-! Disjointness -/

def Bool.true_ne_false (h : Bool.true ≡ Bool.false) : Empty := Bool.noConfusion h

def Nat.succ_ne_zero (n : Nat) (h : Nat.succ n ≡ Nat.zero) : Empty := Nat.noConfusion h

-- `List.{u}` lives in `Type u`: the code is lifted by `PUnit.{u}`
def List.cons_ne_nil {α : Type u} (a : α) (l : List α) (h : List.cons a l ≡ List.nil) : Empty :=
  List.noConfusion h PUnit.unit

-- an eliminator into any type
def Option.elimNoneSome {α : Type} {B : Type u} (a : α) (h : Option.none ≡ Option.some a) : B :=
  Option.noConfusion (P := B) h PUnit.unit

/-! Injectivity -/

def Nat.succ_inj {n m : Nat} (h : Nat.succ n ≡ Nat.succ m) : n ≡ m := Nat.succ.inj h

def List.head_eq {α : Type u} {a b : α} {l k : List α} (h : List.cons a l ≡ List.cons b k) : a ≡ b :=
  (List.cons.inj h).fst

def List.tail_eq {α : Type u} {a b : α} {l k : List α} (h : List.cons a l ≡ List.cons b k) : l ≡ k :=
  (List.cons.inj h).snd

-- a parameterised type
inductive Tree (A : Type u) : Type u where
  | leaf : Tree A
  | node (l : Tree A) (a : A) (r : Tree A) : Tree A

#check @Tree.node.inj
def Tree.node_ne_leaf {A : Type u} {l r : Tree A} {a : A} (h : Tree.node l a r ≡ Tree.leaf) : Empty :=
  Tree.noConfusion h PUnit.unit

-- an indexed family: the length is shared, the tail's path lies over the length's path
inductive Vec (A : Type u) : Nat → Type u where
  | nil : Vec A .zero
  | cons {n : Nat} (a : A) (v : Vec A n) : Vec A (.succ n)

#check @Vec.noConfusionType
#check @Vec.cons.inj

def Vec.cons_inj_head {A : Type u} {n : Nat} {a b : A} {v w : Vec A n}
    (h : Vec.cons a v ≡ Vec.cons b w) : a ≡ b :=
  (Vec.cons.inj h).snd.fst

-- dependent fields: a path over the path between the first components
#check @Sigma.mk.inj

-- on a reflexivity path between closed terms the result computes to a constant path; in general
-- it is a transport (`coe` has no regularity)
#reduce Nat.succ.inj (Cubical.refl (Nat.succ (Nat.succ Nat.zero)))
#reduce fun (n : Nat) => Nat.succ.inj (Cubical.refl (Nat.succ n))

/-! Nothing for higher inductive types -/

inductive S1 : Type where
  | base : S1
  | loop (i : I) : S1 [ i = 0 ↦ base, i = 1 ↦ base ]

inductive Susp (A : Type u) : Type u where
  | north : Susp A
  | south : Susp A
  | merid (a : A) : north ≡ south

#check @S1.noConfusion
#check @Susp.noConfusionType
#check @Susp.merid.inj
