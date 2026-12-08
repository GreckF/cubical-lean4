import Harness

/-!
Cubical kernel: higher inductive types and inductive families (DESIGN Sect. 4): validation of path
constructors, boundary reduction, recursors with path-constructor minor premises, formal `T.hcom`,
`T.transpX`, and `coe`/`hcom` on HITs and families.
-/

open Lean CubicalTest

/-! ## Helpers -/

/-- `∂ i` -/
def bd (i : Expr) : Expr := for' (feq i i0) (feq i i1)
/-- `[i = 0 ↦ a, i = 1 ↦ b]` at type `T : Type u` -/
def sys01 (u : Level) (i T a b : Expr) : Expr :=
  sys u (feq i i0) (feq i i1) (cpart (bd i) T) (cpart (feq i i0) a) (cpart (feq i i1) b)
def lu : Level := .param `u
def constName (e : Expr) : Name := e.getAppFn.constName!

def i : Expr := hoasVar "i"
def j : Expr := hoasVar "j"
def k : Expr := hoasVar "k"
def a : Expr := hoasVar "a"
def x : Expr := hoasVar "x"
def y : Expr := hoasVar "y"
def A : Expr := hoasVar "A"
def AL : Expr := hoasVar "AL"
def q : Expr := hoasVar "q"
def n : Expr := hoasVar "n"
def v : Expr := hoasVar "v"

def hitDecl (lps : List Name) (np : Nat) (T : Name) (ty : Expr) (cs : List Constructor) : Declaration :=
  .inductDecl lps np [indType T ty cs] false

/-! ## Circle -/

def S1 : Expr := cst `S1
def base : Expr := cst `S1.base
def loop (r : Expr) : Expr := mkApp (cst `S1.loop) r
def declS1 : Declaration := hitDecl [] 0 `S1 typ
  [ctor `S1.base S1,
   ctor `S1.loop (pi "i" I fun i => Sub l0 S1 (bd i) (sys01 l0 i S1 base base))]
/-- `S1.rec.{u} motive mbase mloop t` -/
def S1rec (u : Level) (C mb ml t : Expr) : Expr := mkApp4 (cst `S1.rec [u]) C mb ml t
def idC : Expr := lam "t" S1 fun _ => S1
/-- the identity, by recursion -/
def idMb : Expr := base
def idMl : Expr := lam "i" I fun i => inS l0 S1 (bd i) (loop i)

def testS1 (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "S1: declaration" env declS1
  let ctx := mkLCtx [("i", I), ("j", I), ("x", S1)]
  report "S1: boundary, formal hcom installed"
    ((env.find? `S1.loop.boundary).isSome && (env.find? `S1.hcom).isSome && (env.find? `S1.transpX).isNone)
  report "S1: loop has stripped type" ((env.find? `S1.loop).map (·.type) == some (pi "i" I fun _ => S1))
  expectDefEq "S1: loop i0 ≡ base" env ctx (loop i0) base
  expectDefEq "S1: loop i1 ≡ base" env ctx (loop i1) base
  expectNotDefEq "S1: loop i ≢ base" env ctx (loop i) base
  -- the minor premise of loop
  match env.find? `S1.rec with
  | some ci =>
    let expected := pi "motive" (arrow S1 (typ lu)) fun C => pi "base" (mkApp C base) fun mb =>
      pi "loop" (pi "i" I fun i => Sub lu (mkApp C (loop i)) (bd i)
        (sys lu (feq i i0) (feq i i1) (cpart (bd i) (mkApp C (loop i))) (cpart (feq i i0) mb) (cpart (feq i i1) mb)))
      fun _ => pi "t" S1 fun t => mkApp C t
    report "S1: recursor type" (isDefEq env {} ci.type (expected.instantiateLevelParams [`u] [lu]) &&
      ci.levelParams == [`u]) s!"{ci.type}"
  | none => report "S1: recursor type" false "no recursor"
  expectDefEq "S1: rec base" env ctx (S1rec l0 idC idMb idMl base) base
  expectDefEq "S1: rec (loop i)" env ctx (S1rec l0 idC idMb idMl (loop i)) (loop i)
  expectDefEq "S1: rec (loop i0)" env ctx (S1rec l0 idC idMb idMl (loop i0)) base
  expectType "S1: rec at Type 1" env ctx (S1rec l1 (lam "t" S1 fun _ => typ) N (lam "i" I fun i => inS l1 typ (bd i) N) (loop i)) typ
  -- hcom in S1 is formal
  let tube := lam "k" I fun k => cpart (feq j i0) (loop k)
  let h := hcom l0 S1 i0 i1 (feq j i0) tube (inS l0 S1 (feq j i0) base)
  expectWhnfHead "S1: hcom ↦ S1.hcom" env ctx h `S1.hcom
  expectReductWellTyped "S1: hcom reduct" env ctx h
  expectDefEq "S1: hcom under j = 0 is the tube" env ctx (mkApp (lam "j" I fun j =>
    hcom l0 S1 i0 i1 (feq j i0) (lam "k" I fun k => cpart (feq j i0) (loop k)) (inS l0 S1 (feq j i0) base)) i0) base
  let sh := mkAppN (cst `S1.hcom) #[i, i, feq j i0, tube, inS l0 S1 (feq j i0) base]
  expectDefEq "S1: S1.hcom r r ↦ cap" env ctx sh base
  -- recursor on S1.hcom
  let sh' := mkAppN (cst `S1.hcom) #[i0, i1, feq j i0, tube, inS l0 S1 (feq j i0) base]
  expectReductWellTyped "S1: rec (S1.hcom …)" env ctx (S1rec l0 idC idMb idMl sh')
  expectWhnfHead "S1: rec (S1.hcom …) ↦ S1.hcom" env ctx (S1rec l0 idC idMb idMl sh') `S1.hcom
  -- with `φ = ⊤` after reduction of the major premise's tube: rec (S1.hcom r s ⊤ u cap) ≡ rec (u s 1)
  expectDefEq "S1: rec (S1.hcom … ⊤ …)" env ctx
    (S1rec l0 idC idMb idMl (mkAppN (cst `S1.hcom) #[i0, i, ftop, lam "k" I fun k => cpart ftop (loop k), inS l0 S1 ftop (loop i0)]))
    (loop i)
  -- coe along the constant line
  expectDefEq "S1: coe base" env ctx (coe l0 (cline S1) i0 i1 base) base
  expectWhnfHead "S1: coe (loop j) ↦ S1.hcom" env ctx (coe l0 (cline S1) i0 i1 (loop j)) `S1.hcom
  expectReductWellTyped "S1: coe (loop j) reduct" env ctx (coe l0 (cline S1) i0 i1 (loop j))
  expectDefEq "S1: coe (loop i0)" env ctx (coe l0 (cline S1) i0 i1 (loop i0)) base
  expectReductWellTyped "S1: coe (S1.hcom …)" env ctx (coe l0 (cline S1) i0 i1 sh')
  return env

/-! ## The interval as a HIT -/

def Int' : Expr := cst `Ival
def declIval : Declaration := hitDecl [] 0 `Ival typ
  [ctor `Ival.zero Int', ctor `Ival.one Int',
   ctor `Ival.seg (pi "i" I fun i => Sub l0 Int' (bd i) (sys01 l0 i Int' (cst `Ival.zero) (cst `Ival.one)))]

def testIval (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "Ival: declaration" env declIval
  let ctx := mkLCtx [("i", I), ("j", I)]
  expectDefEq "Ival: seg i0 ≡ zero" env ctx (mkApp (cst `Ival.seg) i0) (cst `Ival.zero)
  expectDefEq "Ival: seg i1 ≡ one" env ctx (mkApp (cst `Ival.seg) i1) (cst `Ival.one)
  -- Ival → S1 sending seg to loop
  let r (t : Expr) := mkApp5 (cst `Ival.rec [l0]) (lam "t" Int' fun _ => S1) base base idMl t
  expectDefEq "Ival: rec (seg i)" env ctx (r (mkApp (cst `Ival.seg) i)) (loop i)
  expectDefEq "Ival: rec (seg i1)" env ctx (r (mkApp (cst `Ival.seg) i1)) base
  -- a minor premise with the wrong boundary is rejected (zero ↦ base, one ↦ base, seg ↦ loop 0 … ok; seg ↦ x)
  let ctx2 := mkLCtx [("i", I), ("j", I), ("x", S1)]
  expectIllTyped "Ival: rec with a minor premise of the wrong boundary" env ctx2
    (mkApp5 (cst `Ival.rec [l0]) (lam "t" Int' fun _ => S1) base base
      (lam "i" I fun i => inS l0 S1 (bd i) x) (cst `Ival.zero))
  return env

/-! ## Suspension (parameter) -/

def Susp (A : Expr) : Expr := mkApp (cst `Susp) A
def north (A : Expr) : Expr := mkApp (cst `Susp.north) A
def south (A : Expr) : Expr := mkApp (cst `Susp.south) A
def merid (A a r : Expr) : Expr := mkApp3 (cst `Susp.merid) A a r
def declSusp : Declaration := hitDecl [] 1 `Susp (arrow typ typ)
  [ctor `Susp.north (ipi "A" typ fun A => Susp A),
   ctor `Susp.south (ipi "A" typ fun A => Susp A),
   ctor `Susp.merid (ipi "A" typ fun A => pi "a" A fun a => pi "i" I fun i =>
     Sub l0 (Susp A) (bd i) (sys01 l0 i (Susp A) (north A) (south A)))]

def testSusp (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "Susp: declaration" env declSusp
  let ctx := mkLCtx [("i", I), ("j", I), ("A", typ), ("a", A), ("AL", arrow I typ), ("y", mkApp AL i0)]
  expectDefEq "Susp: merid a i0 ≡ north" env ctx (merid A a i0) (north A)
  -- Susp Bool-like: Susp A → S1 collapsing
  let r (t : Expr) := mkApp6 (cst `Susp.rec [l0]) A (lam "t" (Susp A) fun _ => S1) base base
    (lam "a" A fun _ => lam "i" I fun i => inS l0 S1 (bd i) (loop i)) t
  expectDefEq "Susp: rec (merid a i)" env ctx (r (merid A a i)) (loop i)
  -- coe along a varying parameter line: boundary correction by Susp.hcom
  let line := lam "k" I fun k => Susp (mkApp AL k)
  let e := coe l0 line i0 i1 (merid (mkApp AL i0) y j)
  expectWhnfHead "Susp: coe (merid y j), varying parameter ↦ Susp.hcom" env ctx e `Susp.hcom
  expectReductWellTyped "Susp: coe (merid y j) reduct (boundary correction)" env ctx e
  expectDefEq "Susp: coe (merid y i0) ≡ north" env ctx (coe l0 line i0 i1 (merid (mkApp AL i0) y i0)) (north (mkApp AL i1))
  expectDefEq "Susp: coe north" env ctx (coe l0 line i0 i1 (north (mkApp AL i0))) (north (mkApp AL i1))
  return env

/-! ## Propositional truncation (recursive path constructor) -/

def Tr (A : Expr) : Expr := mkApp (cst `Tr) A
def inc (A a : Expr) : Expr := mkApp2 (cst `Tr.inc) A a
def squash (A x y r : Expr) : Expr := mkApp4 (cst `Tr.squash) A x y r
def declTr : Declaration := hitDecl [] 1 `Tr (arrow typ typ)
  [ctor `Tr.inc (ipi "A" typ fun A => pi "a" A fun _ => Tr A),
   ctor `Tr.squash (ipi "A" typ fun A => pi "x" (Tr A) fun x => pi "y" (Tr A) fun y => pi "i" I fun i =>
     Sub l0 (Tr A) (bd i) (sys01 l0 i (Tr A) x y))]

def testTr (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "Tr: declaration" env declTr
  let ctx := mkLCtx [("i", I), ("A", typ), ("a", A), ("x", Tr A), ("y", Tr A)]
  -- Tr A → Tr A, by recursion (identity)
  let C := lam "t" (Tr A) fun _ => Tr A
  let mi := lam "a" A fun a => inc A a
  let ms := lam "x" (Tr A) fun x => lam "y" (Tr A) fun y => lam "xih" (Tr A) fun xi => lam "yih" (Tr A) fun yi =>
    lam "i" I fun i => inS l0 (Tr A) (bd i) (squash A xi yi i)
  let r (t : Expr) := mkApp5 (cst `Tr.rec [l0]) A C mi ms t
  expectType "Tr: identity by recursion type checks" env ctx (r x) (Tr A)
  expectDefEq "Tr: rec (squash (inc a) y i0) ≡ inc a" env ctx (r (squash A (inc A a) y i0)) (inc A a)
  expectDefEq "Tr: rec (squash x y i) ≡ squash (rec x) (rec y) i" env ctx (r (squash A x y i)) (squash A (r x) (r y) i)
  -- a minor premise ignoring the inductive hypotheses has the wrong boundary
  let bad := lam "x" (Tr A) fun x => lam "y" (Tr A) fun y => lam "xih" (Tr A) fun _ => lam "yih" (Tr A) fun _ =>
    lam "i" I fun i => inS l0 (Tr A) (bd i) (squash A x y i)
  expectIllTyped "Tr: minor premise with wrong boundary rejected" env ctx (mkApp5 (cst `Tr.rec [l0]) A C mi bad x)
  return env

/-! ## Quotient by a relation -/

def Q (A R : Expr) : Expr := mkApp2 (cst `Q) A R
def qmk (A R a : Expr) : Expr := mkApp3 (cst `Q.mk) A R a
def declQ : Declaration := hitDecl [] 2 `Q (pi "A" typ fun A => arrow (arrow A (arrow A typ)) typ)
  [ctor `Q.mk (ipi "A" typ fun A => ipi "R" (arrow A (arrow A typ)) fun R => pi "a" A fun _ => Q A R),
   ctor `Q.eq (ipi "A" typ fun A => ipi "R" (arrow A (arrow A typ)) fun R => pi "a" A fun a => pi "b" A fun b =>
     pi "r" (mkApp2 R a b) fun _ => pi "i" I fun i => Sub l0 (Q A R) (bd i) (sys01 l0 i (Q A R) (qmk A R a) (qmk A R b)))]

def testQ (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "Q: declaration" env declQ
  let R := hoasVar "R"; let b := hoasVar "b"; let rr := hoasVar "rr"
  let ctx := mkLCtx [("i", I), ("A", typ), ("R", arrow A (arrow A typ)), ("a", A), ("b", A), ("rr", mkApp2 R a b)]
  let eqE (r : Expr) := mkAppN (cst `Q.eq) #[A, R, a, b, rr, r]
  expectDefEq "Q: eq a b r i0 ≡ mk a" env ctx (eqE i0) (qmk A R a)
  expectDefEq "Q: eq a b r i1 ≡ mk b" env ctx (eqE i1) (qmk A R b)
  -- Q A R → S1 sending everything to base, eq to refl
  let r (t : Expr) := mkAppN (cst `Q.rec [l0]) #[A, R, lam "t" (Q A R) fun _ => S1, lam "a" A fun _ => base,
    lam "a" A fun _ => lam "b" A fun _ => lam "r" (mkApp2 R a b) fun _ => lam "i" I fun i => inS l0 S1 (bd i) base, t]
  expectDefEq "Q: rec (eq …)" env ctx (r (eqE i)) base
  return env

/-! ## Set truncation (path-typed recursive fields, two-dimensional constructor) -/

def STr (A : Expr) : Expr := mkApp (cst `STr) A
def stinc (A a : Expr) : Expr := mkApp2 (cst `STr.inc) A a
def stline (A : Expr) : Expr := cline (STr A)
def pth (A x y : Expr) : Expr := PathP l0 (stline A) x y
def at' (A x y p r : Expr) : Expr := papp l0 (stline A) x y p r
/-- `sq x y p q i j : STr A [i=0 ↦ p j, i=1 ↦ q j, j=0 ↦ x, j=1 ↦ y]` -/
def sqBd (A x y p q i j : Expr) : Expr :=
  sys l0 (bd i) (bd j) (cpart (for' (bd i) (bd j)) (STr A)) (sys01 l0 i (STr A) (at' A x y p j) (at' A x y q j))
    (sys01 l0 j (STr A) x y)
def declSTr : Declaration := hitDecl [] 1 `STr (arrow typ typ)
  [ctor `STr.inc (ipi "A" typ fun A => pi "a" A fun _ => STr A),
   ctor `STr.sq (ipi "A" typ fun A => pi "x" (STr A) fun x => pi "y" (STr A) fun y =>
     pi "p" (pth A x y) fun p => pi "q" (pth A x y) fun q => pi "i" I fun i => pi "j" I fun j =>
     Sub l0 (STr A) (for' (bd i) (bd j)) (sqBd A x y p q i j))]

def testST (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "STr: declaration (path-typed recursive fields)" env declSTr
  let p := hoasVar "p"; let q2 := hoasVar "q2"
  let ctx := mkLCtx [("i", I), ("j", I), ("A", typ), ("a", A), ("x", STr A), ("y", STr A), ("p", pth A x y), ("q2", pth A x y)]
  let sq (x y p q i j : Expr) := mkAppN (cst `STr.sq) #[A, x, y, p, q, i, j]
  expectDefEq "STr: sq x y p q i0 j ≡ p j" env ctx (sq x y p q2 i0 j) (at' A x y p j)
  expectDefEq "STr: sq x y p q i j0 ≡ x" env ctx (sq x y p q2 i i0) x
  -- identity by recursion
  let C := lam "t" (STr A) fun _ => STr A
  let mi := lam "a" A fun a => stinc A a
  let msq := lam "x" (STr A) fun x => lam "y" (STr A) fun y => lam "p" (pth A x y) fun _ => lam "q" (pth A x y) fun _ =>
    lam "xih" (STr A) fun xi => lam "yih" (STr A) fun yi => lam "pih" (pth A xi yi) fun pi' => lam "qih" (pth A xi yi) fun qi =>
    lam "i" I fun i => lam "j" I fun j => inS l0 (STr A) (for' (bd i) (bd j)) (sq xi yi pi' qi i j)
  let r (t : Expr) := mkAppN (cst `STr.rec [l0]) #[A, C, mi, msq, t]
  expectType "STr: identity by recursion type checks" env ctx (r (sq x y p q2 i j)) (STr A)
  let recPath (pp : Expr) := plam l0 (stline A) (lam "k" I fun k => r (at' A x y pp k))
  expectDefEq "STr: rec (sq x y p q i j)" env ctx (r (sq x y p q2 i j)) (sq (r x) (r y) (recPath p) (recPath q2) i j)
  return env

/-! ## Torus (two-dimensional constructor) -/

def T2 : Expr := cst `T2
def tb : Expr := cst `T2.b
def tp (r : Expr) : Expr := mkApp (cst `T2.p) r
def tq (r : Expr) : Expr := mkApp (cst `T2.q) r
/-- `[i=0 ↦ q j, i=1 ↦ q j, j=0 ↦ p i, j=1 ↦ p i]` -/
def surfBd (i j : Expr) : Expr :=
  sys l0 (bd i) (bd j) (cpart (for' (bd i) (bd j)) T2) (sys01 l0 i T2 (tq j) (tq j)) (sys01 l0 j T2 (tp i) (tp i))
def declT2 : Declaration := hitDecl [] 0 `T2 typ
  [ctor `T2.b T2,
   ctor `T2.p (pi "i" I fun i => Sub l0 T2 (bd i) (sys01 l0 i T2 tb tb)),
   ctor `T2.q (pi "j" I fun j => Sub l0 T2 (bd j) (sys01 l0 j T2 tb tb)),
   ctor `T2.surf (pi "i" I fun i => pi "j" I fun j => Sub l0 T2 (for' (bd i) (bd j)) (surfBd i j))]

def testT2 (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "T2: declaration" env declT2
  let ctx := mkLCtx [("i", I), ("j", I)]
  let surf (r s : Expr) := mkApp2 (cst `T2.surf) r s
  expectDefEq "T2: surf i0 j ≡ q j" env ctx (surf i0 j) (tq j)
  expectDefEq "T2: surf i j1 ≡ p i" env ctx (surf i i1) (tp i)
  expectDefEq "T2: surf i0 i0 ≡ b" env ctx (surf i0 i0) tb
  -- identity by recursion
  let C := lam "t" T2 fun _ => T2
  let r (t : Expr) := mkAppN (cst `T2.rec [l0]) #[C, tb,
    lam "i" I fun i => inS l0 T2 (bd i) (tp i), lam "j" I fun j => inS l0 T2 (bd j) (tq j),
    lam "i" I fun i => lam "j" I fun j => inS l0 T2 (for' (bd i) (bd j)) (surf i j), t]
  expectDefEq "T2: rec (surf i j)" env ctx (r (surf i j)) (surf i j)
  expectDefEq "T2: rec (surf i1 j)" env ctx (r (surf i1 j)) (tq j)
  -- swapping p and q in the minor premise for surf violates the boundary
  expectIllTyped "T2: minor premise for surf with wrong boundary" env ctx (mkAppN (cst `T2.rec [l0]) #[C, tb,
    lam "i" I fun i => inS l0 T2 (bd i) (tp i), lam "j" I fun j => inS l0 T2 (bd j) (tq j),
    lam "i" I fun i => lam "j" I fun j => inS l0 T2 (for' (bd i) (bd j)) (surf j i), tb])
  return env

/-! ## Vectors: an ordinary inductive family -/

def Vec (A n : Expr) : Expr := mkApp2 (cst `Vec) A n
def vnil (A : Expr) : Expr := mkApp (cst `Vec.nil) A
def vcons (A n a v : Expr) : Expr := mkApp4 (cst `Vec.cons) A n a v
def declVec : Declaration := hitDecl [] 1 `Vec (arrow typ (arrow N typ))
  [ctor `Vec.nil (ipi "A" typ fun A => Vec A nz),
   ctor `Vec.cons (ipi "A" typ fun A => ipi "n" N fun n => pi "a" A fun _ => pi "v" (Vec A n) fun _ => Vec A (ns n))]
/-- length, by recursion: `Vec.rec (motive := fun _ _ => N) z (fun n a v ih => s ih)` -/
def vlen (A ix t : Expr) : Expr := mkAppN (cst `Vec.rec [l0]) #[A, lam "m" N fun _ => lam "t" (Vec A (hoasVar "m")) fun _ => N,
  nz, lam "n" N fun n => lam "a" A fun _ => lam "v" (Vec A n) fun _ => lam "ih" N fun ih => ns ih, ix, t]

def testVec (env : Kernel.Environment) : IO Kernel.Environment := do
  let env ← expectOk "Vec: declaration" env declVec
  report "Vec: formal hcom and transpX installed" ((env.find? `Vec.hcom).isSome && (env.find? `Vec.transpX).isSome)
  report "N (non-indexed, non-higher): no formal operations" ((env.find? `N.hcom).isNone && (env.find? `N.transpX).isNone)
  let ctx := mkLCtx [("i", I), ("j", I), ("A", typ), ("a", A), ("n", N), ("v", Vec A n), ("q", arrow I N),
    ("AL", arrow I typ), ("y", mkApp AL i0)]
  match env.find? `Vec.transpX with
  | some ci => report "Vec: transpX type" (isDefEq env {} ci.type
      (ipi "A" typ fun A => pi "q" (arrow I N) fun q => pi "r" I fun r => pi "s" I fun s =>
        arrow (Vec A (mkApp q r)) (Vec A (mkApp q s)))) s!"{ci.type}"
  | none => pure ()
  -- coe along a non-constant index line is transpX
  let e := coe l0 (lam "k" I fun k => Vec A (mkApp q k)) i0 i1 (hoasVar "w")
  let ctxw := ctx.mkLocalDecl ⟨`_hoas_w⟩ `w (Vec A (mkApp q i0))
  expectWhnfHead "Vec: coe along index path ↦ Vec.transpX" env ctxw e `Vec.transpX
  expectReductWellTyped "Vec: coe along index path reduct" env ctxw e
  -- transpX r r
  let tx (qq r s t : Expr) := mkAppN (cst `Vec.transpX) #[A, qq, r, s, t]
  expectDefEq "Vec: transpX q r r x ≡ x" env ctxw (tx q i i (hoasVar "w")) (hoasVar "w")
  -- recursor on transpX
  let cl := lam "k" I fun _ => ns nz
  let one := vcons A nz a (vnil A)
  expectDefEq "Vec: length (transpX (const 1) 0 1 [a]) ≡ 1" env ctx (vlen A (ns nz) (tx cl i0 i1 one)) (ns nz)
  expectReductWellTyped "Vec: rec on transpX reduct" env ctx (vlen A (ns nz) (tx cl i0 i1 one))
  expectDefEq "Vec: length (coe (const) [a]) ≡ 1" env ctx
    (vlen A (ns nz) (coe l0 (cline (Vec A (ns nz))) i0 i1 one)) (ns nz)
  -- coe with a varying parameter: push through cons, then transpX along the index correction
  let line := lam "k" I fun k => Vec (mkApp AL k) (ns nz)
  let e2 := coe l0 line i0 i1 (vcons (mkApp AL i0) nz y (vnil (mkApp AL i0)))
  expectWhnfHead "Vec: coe with varying parameter ↦ Vec.transpX" env ctx e2 `Vec.transpX
  expectReductWellTyped "Vec: coe with varying parameter reduct" env ctx e2
  expectDefEq "Vec: length of coe with varying parameter" env ctx (vlen (mkApp AL i1) (ns nz) e2) (ns nz)
  -- coe with a varying parameter on transpX
  let e3 := coe l0 line i0 i1 (mkAppN (cst `Vec.transpX) #[mkApp AL i0, cl, i0, i1, vcons (mkApp AL i0) nz y (vnil (mkApp AL i0))])
  expectWhnfHead "Vec: coe with varying parameter on transpX ↦ Vec.transpX" env ctx e3 `Vec.transpX
  expectReductWellTyped "Vec: coe with varying parameter on transpX reduct" env ctx e3
  expectDefEq "Vec: length of coe with varying parameter on transpX" env ctx (vlen (mkApp AL i1) (ns nz) e3) (ns nz)
  -- hcom in Vec is formal, at fixed index
  let h := hcom l0 (Vec A n) i0 i1 (feq j i0) (lam "k" I fun _ => cpart (feq j i0) v) (inS l0 (Vec A n) (feq j i0) v)
  expectWhnfHead "Vec: hcom ↦ Vec.hcom" env ctx h `Vec.hcom
  expectReductWellTyped "Vec: rec on Vec.hcom" env ctx (vlen A n (mkAppN (cst `Vec.hcom) #[A, n, i0, i1, feq j i0,
    lam "k" I fun _ => cpart (feq j i0) v, inS l0 (Vec A n) (feq j i0) v]))
  return env

/-! ## Rejected declarations -/

def testNegative (env : Kernel.Environment) : IO Unit := do
  -- boundary mentions a later constructor
  expectFail "neg: boundary mentions a later constructor" env (hitDecl [] 0 `B1 typ
    [ctor `B1.loop (pi "i" I fun i => Sub l0 (cst `B1) (bd i) (sys01 l0 i (cst `B1) (cst `B1.base) (cst `B1.base))),
     ctor `B1.base (cst `B1)])
  -- boundary mentions the constructor itself
  expectFail "neg: boundary mentions the constructor itself" env (hitDecl [] 0 `B2 typ
    [ctor `B2.base (cst `B2),
     ctor `B2.loop (pi "i" I fun i => Sub l0 (cst `B2) (bd i) (sys01 l0 i (cst `B2) (mkApp (cst `B2.loop) i0) (cst `B2.base)))])
  -- ill-typed boundary: a face of the wrong type
  expectFail "neg: ill-typed boundary" env (hitDecl [] 0 `B3 typ
    [ctor `B3.base (cst `B3),
     ctor `B3.loop (pi "i" I fun i => Sub l0 (cst `B3) (bd i) (sys01 l0 i (cst `B3) nz (cst `B3.base)))])
  -- inconsistent faces: [i=0 ↦ seg j, j=0 ↦ b], which disagree at i = j = 0
  let B := cst `B4
  expectFail "neg: faces disagree on their overlap" env (hitDecl [] 0 `B4 typ
    [ctor `B4.a B, ctor `B4.b B,
     ctor `B4.seg (pi "i" I fun i => Sub l0 B (bd i) (sys01 l0 i B (cst `B4.a) (cst `B4.b))),
     ctor `B4.bad (pi "i" I fun i => pi "j" I fun j => Sub l0 B (for' (feq i i0) (feq j i0))
       (sys l0 (feq i i0) (feq j i0) (cpart (for' (feq i i0) (feq j i0)) B)
         (cpart (feq i i0) (mkApp (cst `B4.seg) j)) (cpart (feq j i0) (cst `B4.b))))])
  -- non-positive occurrence in a path constructor
  let B5 := cst `B5
  expectFail "neg: non-positive occurrence" env (hitDecl [] 0 `B5 typ
    [ctor `B5.base B5,
     ctor `B5.loop (pi "f" (arrow B5 N) fun _ => pi "i" I fun i => Sub l0 B5 (bd i) (sys01 l0 i B5 (cst `B5.base) (cst `B5.base)))])
  -- φ mentions a non-interval variable (here an interval-typed parameter)
  let B6 (r : Expr) := mkApp (cst `B6) r
  expectFail "neg: cofibration mentions a non-interval variable" env (hitDecl [] 1 `B6 (arrow I typ)
    [ctor `B6.base (pi "r" I fun r => B6 r),
     ctor `B6.loop (pi "r" I fun r => pi "i" I fun i => Sub l0 (B6 r) (feq r i0) (cpart (feq r i0) (mkApp (cst `B6.base) r)))])
  -- no interval argument
  expectFail "neg: path constructor without interval argument" env (hitDecl [] 0 `B7 typ
    [ctor `B7.base (cst `B7), ctor `B7.c (Sub l0 (cst `B7) ftop (cpart ftop (cst `B7.base)))])
  -- boundary outside the constructor-term grammar (a `let`)
  expectFail "neg: boundary is not a constructor term" env (hitDecl [] 0 `B8 typ
    [ctor `B8.base (cst `B8),
     ctor `B8.loop (pi "i" I fun i => Sub l0 (cst `B8) (bd i)
       (sys l0 (feq i i0) (feq i i1) (cpart (bd i) (cst `B8))
         (cpart (feq i i0) (.letE `z (cst `B8) (cst `B8.base) (.bvar 0) false)) (cpart (feq i i1) (cst `B8.base))))])
  -- a non-fibrant field
  expectFail "neg: non-fibrant field" env (hitDecl [] 0 `B9 typ
    [ctor `B9.base (cst `B9), ctor `B9.c (pi "r" I fun _ => pi "x" (cst `B9) fun _ => cst `B9)])

def main : IO Unit := do
  let env ← stdEnv
  let env ← testS1 env
  let env ← testIval env
  let env ← testSusp env
  let env ← testTr env
  let env ← testQ env
  let env ← testST env
  let env ← testT2 env
  let env ← testVec env
  testNegative env
  summary

