/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
prelude
import Cubical.Glue

/-!
# Paths: connections, fillers and the groupoid laws

Cartesian cubical type theory has no `∧`, `∨`, `~` on the interval. Connections are built from
compositions (`connAnd`, `connOr`), and laws that Cubical Agda proves with De Morgan squares are
proved here either by explicit compositions or by path induction (`J`). Since there is no
regularity, `J` computes on `refl` only up to a path (`JRefl`).

Conventions follow `Cubical.Foundations.Prelude`/`GroupoidLaws` of agda/cubical:
`rUnit p : p ≡ trans p refl`, `lUnit p : p ≡ trans refl p`, `assoc p q r : trans p (trans q r) ≡
trans (trans p q) r`, `rCancel p : trans p (sym p) ≡ refl`, `lCancel p : trans (sym p) p ≡ refl`.
-/

universe u v w

namespace Cubical

section
variable {A : Type u}

/-! ## Basic operations -/

/-- `cong` is `ap` (agda/cubical's name). -/
abbrev cong {B : Type v} (f : A → B) {a b : A} (p : a ≡ b) : f a ≡ f b := ap f p

/-- Dependent `cong`. -/
abbrev congP {B : A → Type v} (f : (x : A) → B x) {a b : A} (p : a ≡ b) :
    PathP (fun i => B (p i)) (f a) (f b) := apd f p

/-- Binary `cong`. -/
def cong₂ {B : Type v} {C : Type w} (f : A → B → C) {a a' : A} {b b' : B} (p : a ≡ a')
    (q : b ≡ b') : f a b ≡ f a' b' :=
  fun i => f (p i) (q i)

/-- Functions out of the interval give paths. -/
def lineToPath (p : I → A) : p i0 ≡ p i1 := fun i => p i

/-! ## Connections

`connAnd p i j` is `p (i ∧ j)` and `connOr p i j` is `p (i ∨ j)` on the boundary of the square;
their interiors are compositions. -/

/-- Auxiliary face of `connAnd`: `p l` at `k = 0`, `p 0` at `k = 1` and at `l = 0`. -/
def connAndFace (p : I → A) (k l : I) : A :=
  hcom i0 l (fun m => [k = 0 ↦ p m, k = 1 ↦ p i0]) (inS (p i0))

/-- A square with `p 0` on the faces `i = 0`, `j = 0`, `p j` on `i = 1`, `p i` on `j = 1`. -/
def connAnd (p : I → A) (i j : I) : A :=
  hcom i1 i0 (fun k => [i = 1 ↦ connAndFace p k j, j = 1 ↦ connAndFace p k i,
    i = 0 ↦ p i0, j = 0 ↦ p i0]) (inS (p i0))

/-- Auxiliary face of `connOr`: `p l` at `k = 0`, `p 1` at `k = 1` and at `l = 1`. -/
def connOrFace (p : I → A) (k l : I) : A :=
  hcom i1 l (fun m => [k = 0 ↦ p m, k = 1 ↦ p i1]) (inS (p i1))

/-- A square with `p 1` on the faces `i = 1`, `j = 1`, `p j` on `i = 0`, `p i` on `j = 0`. -/
def connOr (p : I → A) (i j : I) : A :=
  hcom i1 i0 (fun k => [i = 0 ↦ connOrFace p k j, j = 0 ↦ connOrFace p k i,
    i = 1 ↦ p i1, j = 1 ↦ p i1]) (inS (p i1))

/-! ## Singletons -/

/-- The type of elements connected to `a`. -/
abbrev singl (a : A) : Type u := Sigma (fun (x : A) => a ≡ x)

/-- Every element of a singleton type is connected to `(a, refl a)`. -/
def contrSingl {a b : A} (p : a ≡ b) :
    (Sigma.mk a (refl a) : singl a) ≡ (Sigma.mk b p : singl a) :=
  fun i => Sigma.mk (p i) (fun j => connAnd (fun k => p k) i j)

/-- Singleton types are contractible. -/
def isContrSingl (a : A) : isContr (singl a) :=
  Sigma.mk (Sigma.mk a (refl a)) (fun y => contrSingl y.snd)

/-! ## Path induction -/

/-- `J` computes on `refl` up to a path. -/
def JRefl {a : A} (P : (x : A) → a ≡ x → Type v) (d : P a (refl a)) : J P d (refl a) ≡ d :=
  fun k => coe (fun i =>
      P (hcom (φ := F.or (F.eq i i0) (F.or (F.eq i i1) (F.eq i k))) i0 i1 (fun _ _ => a) (inS a))
        (fun j => hcom (φ := F.or (F.eq i i0) (F.or (F.eq i i1) (F.eq i k))) i0 j (fun _ _ => a)
          (inS a))) k i1 d

/-- Path induction with the free end on the left. -/
def J' {b : A} (P : (x : A) → x ≡ b → Type v) (d : P b (refl b)) {a : A} (p : a ≡ b) : P a p :=
  coe (fun i => P (hcom i1 i0 (fun k => [i = 0 ↦ b, i = 1 ↦ p k]) (inS b))
                  (fun j => hcom i1 j (fun k => [i = 0 ↦ b, i = 1 ↦ p k]) (inS b)))
    i0 i1 d

/-! ## Fillers and units -/

/-- The filler of `trans p q`: a square with `p` at `j = 0` and `trans p q` at `j = 1`. -/
def transFiller {a b c : A} (p : a ≡ b) (q : b ≡ c) :
    PathP (fun j => a ≡ q j) p (trans p q) :=
  fun j i => hcom i0 j (fun k => [i = 0 ↦ a, i = 1 ↦ q k]) (inS (p i))

/-- The filler of `sym p`: a square from `refl a` to `sym p` over `p`. -/
def symFiller {a b : A} (p : a ≡ b) : PathP (fun j => p j ≡ a) (refl a) (sym p) :=
  fun j i => hcom i0 j (fun k => [i = 0 ↦ p k, i = 1 ↦ a]) (inS a)

/-- Right unit law. -/
def rUnit {a b : A} (p : a ≡ b) : p ≡ trans p (refl b) := transFiller p (refl b)

/-- Left unit law, the other way round. -/
def lUnit' {a b : A} (p : a ≡ b) : trans (refl a) p ≡ p :=
  fun j i => hcom j i1 (fun k => [i = 0 ↦ a, i = 1 ↦ p k]) (inS (connAnd (fun k => p k) i j))

/-- `sym (refl a)` is `refl a`. -/
def symRefl (a : A) : sym (refl a) ≡ refl a :=
  fun j i => hcom (φ := F.or (F.eq i i0) (F.eq i i1)) j i1 (fun _ _ => a) (inS a)

/-- Composing reflexivity with itself. -/
def transRefl (a : A) : trans (refl a) (refl a) ≡ refl a :=
  fun j i => hcom (φ := F.or (F.eq i i0) (F.eq i i1)) j i1 (fun _ _ => a) (inS a)

/-! ## Basic path algebra

Every element of `x ≡ y ≡ z`-style equation below is first stated, then proved by `J` from the
reflexive case. Helper: `trans` of paths of paths. -/

/-- Symmetry is involutive. -/
def symInvol {a b : A} (p : a ≡ b) : sym (sym p) ≡ p :=
  J (fun _ p => sym (sym p) ≡ p) (trans (cong sym (symRefl a)) (symRefl a)) p

/-- Left unit law. -/
def lUnit {a b : A} (p : a ≡ b) : p ≡ trans (refl a) p := sym (lUnit' p)

/-- Right inverse law. -/
def rCancel {a b : A} (p : a ≡ b) : trans p (sym p) ≡ refl a :=
  J (fun _ p => trans p (sym p) ≡ refl a)
    (trans (cong (trans (refl a)) (symRefl a)) (transRefl a)) p

/-- Left inverse law. -/
def lCancel {a b : A} (p : a ≡ b) : trans (sym p) p ≡ refl b :=
  J' (fun _ p => trans (sym p) p ≡ refl b)
    (trans (cong (fun q => trans q (refl b)) (symRefl b)) (transRefl b)) p

/-- Associativity. -/
def assoc {a b c d : A} (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) :
    trans p (trans q r) ≡ trans (trans p q) r :=
  J (fun _ r => trans p (trans q r) ≡ trans (trans p q) r)
    (trans (cong (trans p) (sym (rUnit q))) (rUnit (trans p q))) r

/-- Symmetry reverses composition. -/
def symDistr {a b c : A} (p : a ≡ b) (q : b ≡ c) : sym (trans p q) ≡ trans (sym q) (sym p) :=
  J (fun _ q => sym (trans p q) ≡ trans (sym q) (sym p))
    (trans (cong sym (sym (rUnit p)))
      (trans (lUnit (sym p)) (cong (fun r => trans r (sym p)) (sym (symRefl b))))) q

/-- Cancellation of a path followed by its inverse inside a composite. -/
def transCancelRight {a b c : A} (p : a ≡ b) (q : b ≡ c) : trans (trans p q) (sym q) ≡ p :=
  trans (sym (assoc p q (sym q))) (trans (cong (trans p) (rCancel q)) (sym (rUnit p)))

/-- Cancellation of an inverse followed by a path inside a composite. -/
def transCancelLeft {a b c : A} (p : a ≡ b) (q : b ≡ c) : trans (sym p) (trans p q) ≡ q :=
  trans (assoc (sym p) p q) (trans (cong (fun r => trans r q) (lCancel p)) (sym (lUnit q)))

/-! ## Functoriality of `cong` -/

/-- `cong` preserves composition. -/
def congFunct {B : Type v} (f : A → B) {a b c : A} (p : a ≡ b) (q : b ≡ c) :
    cong f (trans p q) ≡ trans (cong f p) (cong f q) :=
  J (fun _ q => cong f (trans p q) ≡ trans (cong f p) (cong f q))
    (trans (cong (cong f) (sym (rUnit p))) (rUnit (cong f p))) q

/-- `cong` preserves inverses. -/
def congSym {B : Type v} (f : A → B) {a b : A} (p : a ≡ b) : cong f (sym p) ≡ sym (cong f p) :=
  J (fun _ p => cong f (sym p) ≡ sym (cong f p))
    (trans (cong (cong f) (symRefl a)) (sym (symRefl (f a)))) p

/-- `cong` along the identity. -/
def congId {a b : A} (p : a ≡ b) : cong (fun x => x) p ≡ p := refl p

/-- `cong` along a composite. -/
def congComp {B : Type v} {C : Type w} (f : A → B) (g : B → C) {a b : A} (p : a ≡ b) :
    cong (fun x => g (f x)) p ≡ cong g (cong f p) := refl _

/-- `cong` of `refl`. -/
def congRefl {B : Type v} (f : A → B) (a : A) : cong f (refl a) ≡ refl (f a) := refl _

/-! ## Squares -/

/-- A square with sides `p` (`i = 0`), `q` (`i = 1`), `r` (`j = 0`), `s` (`j = 1`). -/
abbrev Square {a₀₀ a₀₁ a₁₀ a₁₁ : A} (p : a₀₀ ≡ a₀₁) (q : a₁₀ ≡ a₁₁) (r : a₀₀ ≡ a₁₀)
    (s : a₀₁ ≡ a₁₁) : Type u :=
  PathP (fun i => r i ≡ s i) p q

/-- The square of a composite: `trans p q` is the diagonal filler of `p` and `q`. -/
def transSquare {a b c : A} (p : a ≡ b) (q : b ≡ c) : Square p (trans p q) (refl a) q :=
  transFiller p q

/-- `p` and `q` are equal iff there is a square between them with `refl` sides. -/
def squareToPath {a b : A} {p q : a ≡ b} (s : Square p q (refl a) (refl b)) : p ≡ q := s

/-- Any homotopy between functions is natural. -/
def homotopyNatural {B : Type v} {f g : A → B} (H : (x : A) → f x ≡ g x) {a b : A} (p : a ≡ b) :
    trans (H a) (cong g p) ≡ trans (cong f p) (H b) :=
  J (fun x p => trans (H a) (cong g p) ≡ trans (cong f p) (H x))
    (trans (sym (rUnit (H a))) (lUnit (H a))) p

end

/-! ## Dependent paths -/

section
variable {A : I → Type u}

/-- A dependent path from a path over the transport (`coe`) of its start. -/
def toPathP {x : A i0} {y : A i1} (p : coe A i0 i1 x ≡ y) : PathP A x y :=
  fun i => hcom (A := A i) i0 i1 (fun j => [i = 0 ↦ x, i = 1 ↦ p j])
    (inS (coe A i0 i x))

/-- The transport of the start of a dependent path is its end. -/
def fromPathP {x : A i0} {y : A i1} (p : PathP A x y) : coe A i0 i1 x ≡ y :=
  fun i => coe A i i1 (p i)

/-- Composition of a dependent path with a path in the end fiber. -/
def compPathP' {x : A i0} {y z : A i1} (p : PathP A x y) (q : y ≡ z) : PathP A x z :=
  fun i => hcom (A := A i) i0 i1 (fun j => [i = 0 ↦ x, i = 1 ↦ q j]) (inS (p i))

/-- Composition of a path in the start fiber with a dependent path. -/
def compPathP'' {x y : A i0} {z : A i1} (q : x ≡ y) (p : PathP A y z) : PathP A x z :=
  fun i => hcom (A := A i) i1 i0 (fun j => [i = 0 ↦ q j, i = 1 ↦ z]) (inS (p i))

/-- The filler of a coercion: a dependent path from `x` to `coe A i0 i1 x`. -/
def coeFiller (x : A i0) : PathP A x (coe A i0 i1 x) := fun i => coe A i0 i x

end

end Cubical
