import Harness

/-!
Cubical kernel: installation, gating (DESIGN 1(3)), `SSet`, cofibrations, restriction,
`IsOne` irrelevance, and the reduction/eta rules of `sys`, `Sub`, `PathP` (DESIGN 2.1–2.4).
-/

open Lean CubicalTest

def A : Expr := hoasVar "A"
def a : Expr := hoasVar "a"
def b : Expr := hoasVar "b"
def p : Expr := hoasVar "p"
def i : Expr := hoasVar "i"
def j : Expr := hoasVar "j"
def φv : Expr := hoasVar "φ"
/-- `A : Type, a b : A, p : PathP (fun _ => A) a b, i j : I, φ : F` -/
def ctx : LocalContext := mkLCtx [("A", typ), ("a", A), ("b", A), ("p", PathP l0 (cline A) a b),
  ("i", I), ("j", I), ("φ", F)]
def pAt (r : Expr) : Expr := papp l0 (cline A) a b p r

def main : IO Unit := do
  let env ← initEnv
  -- installation
  report "init: cubicalInit" (Kernel.Environment.isCubicalInit env)
  report "init: twice rejected" (match initCubical env with | .ok _ => false | .error _ => true)
  let nonEmpty ← do
    let e ← mkEmptyEnvironment
    pure (match addDecl e.toKernelEnv (mkDefn `x (.sort l1) (.sort l0)) with
      | .ok k => (match initCubical k with | .ok _ => false | .error _ => true)
      | .error _ => false)
  report "init: non-empty environment rejected" nonEmpty
  expectType "SSet : SSet" env {} (cst `Cubical.SSet [l0]) (cst `Cubical.SSet [l1])
  expectType "I → Type : SSet" env {} (arrow I (typ)) (cst `Cubical.SSet [l1])
  expectType "Partial unfolds" env ctx (cpart ftop a) (Partial l0 ftop A)

  -- gating
  expectFail "gating: axiom" env (.axiomDecl { name := `ax, levelParams := [], type := typ, isUnsafe := false })
  expectFail "gating: theorem" env (.thmDecl { name := `thm, levelParams := [], type := typ l1, value := typ, all := [`thm] })
  expectFail "gating: Prop in type" env (mkDefn `d1 (.sort l1) (.sort l0))
  expectFail "gating: Sort u" env (mkDefn `d2 (.sort (.succ (.param `u))) (.sort (.param `u)) [`u])
  expectFail "gating: Prop in value" env (mkDefn `d3 (typ l1) (pi "x" (.sort l0) fun _ => typ))
  expectFail "gating: Quot" env .quotDecl
  expectFail "gating: inductive in Prop" env
    (.inductDecl [] 0 [indType `P (.sort l0) [ctor `P.mk (cst `P)]] false)
  let _ ← expectOk "gating: Type u ok" env (mkDefn `d4 (.sort (.succ (.succ (.param `u)))) (.sort (.succ (.param `u))) [`u])
  let _ ← expectOk "gating: unsafe allowed" env
    (.defnDecl { name := `uns, levelParams := [], type := typ l1, value := typ, hints := .opaque, safety := .unsafe, all := [`uns] })

  -- cofibrations
  expectDefEq "cof: i=i is top" env ctx (feq i i) ftop
  expectDefEq "cof: i0=i1 is bot" env ctx (feq i0 i1) fbot
  expectDefEq "cof: symmetric" env ctx (feq i j) (feq j i)
  expectDefEq "cof: and comm" env ctx (fand (feq i i0) φv) (fand φv (feq i i0))
  expectDefEq "cof: or idem" env ctx (for' φv φv) φv
  expectDefEq "cof: distributivity" env ctx (fand (for' (feq i i0) (feq i i1)) (feq j i0))
    (for' (fand (feq i i0) (feq j i0)) (fand (feq j i0) (feq i i1)))
  expectDefEq "cof: inconsistent clause dropped" env ctx (fand (feq i i0) (feq i i1)) fbot
  expectDefEq "cof: transitivity" env ctx (fand (feq i j) (feq j i0)) (fand (feq i i0) (feq j i0))
  expectDefEq "cof: forall drops clauses" env ctx
    (fforall (lam "k" I fun k => for' (feq k i0) (feq j i1))) (feq j i1)
  expectDefEq "cof: forall of boundary is bot" env ctx
    (fforall (lam "k" I fun k => for' (feq k i0) (feq k i1))) fbot
  expectNotDefEq "cof: i=0 vs i=1" env ctx (feq i i0) (feq i i1)
  expectNotDefEq "cof: atom vs top" env ctx φv ftop
  expectNotDefEq "cof: or not and" env ctx (for' (feq i i0) (feq j i0)) (fand (feq i i0) (feq j i0))

  -- exports used by `Meta`
  report "export: cofib normalize" (match cubicalCofibNormalize env ctx (fand (feq i i0) (feq i i1)) with
    | some e => e == fbot | none => false)
  report "export: cofib normalize top" (match cubicalCofibNormalize env ctx (for' (feq j j) φv) with
    | some e => e == ftop | none => false)
  report "export: cofib entails" (cubicalCofibEntails env ctx (fand (feq i i0) φv) φv)
  report "export: cofib does not entail" (!cubicalCofibEntails env ctx φv (fand (feq i i0) φv))
  report "export: whnf step PathP.app" (cubicalWhnfCoreStep env ctx (pAt i0) == some a)
  report "export: whnf step stuck" (cubicalWhnfCoreStep env ctx (pAt i) == none)

  -- IsOne irrelevance
  let ctxO := ctx.mkLocalDecl ⟨`_hoas_o1⟩ `o1 (IsOne φv) |>.mkLocalDecl ⟨`_hoas_o2⟩ `o2 (IsOne φv)
  expectDefEq "IsOne irrelevance" env ctxO (hoasVar "o1") (hoasVar "o2")

  -- PathP
  let reflA := plam l0 (cline A) (lam "k" I fun _ => a)
  expectType "PathP.lam refl" env ctx reflA (PathP l0 (cline A) a a)
  expectDefEq "PathP.app endpoint 0" env ctx (pAt i0) a
  expectDefEq "PathP.app endpoint 1" env ctx (pAt i1) b
  expectNotDefEq "PathP.app interior" env ctx (pAt i) a
  expectDefEq "PathP beta" env ctx (papp l0 (cline A) a a reflA i) a
  expectDefEq "PathP eta" env ctx (plam l0 (cline A) (lam "k" I fun k => pAt k)) p
  expectType "PathP: eta-expanded p has endpoints a b" env ctx
    (plam l0 (cline A) (lam "k" I fun k => pAt k)) (PathP l0 (cline A) a b)
  expectNotDefEq "PathP: wrong endpoints" env ctx
    (PathP l0 (cline A) a b) (PathP l0 (cline A) b a)

  -- sys
  let sysTy (φ ψ : Expr) := mkApp2 (cst `Cubical.PartialP [l0]) (for' φ ψ) (cpart (for' φ ψ) A)
  let mkSys (φ ψ x y : Expr) := sys l0 φ ψ (cpart (for' φ ψ) A) (cpart φ x) (cpart ψ y)
  expectType "sys: disjoint faces" env ctx (mkSys (feq i i0) (feq i i1) a b) (sysTy (feq i i0) (feq i i1))
  expectType "sys: agree under the meet only" env ctx (mkSys (feq i i0) (feq i i0) (pAt i) a)
    (sysTy (feq i i0) (feq i i0))
  expectIllTyped "sys: disagreeing faces rejected" env ctx (mkSys (feq i i0) (feq i i0) (pAt i) b)
  expectIllTyped "sys: overlapping faces rejected" env ctx (mkSys (feq i i0) (feq j i0) a b)
  expectDefEq "sys: reduces on left face" env ctx (mkApp (mkSys ftop (feq i i1) a b) one) a
  expectDefEq "sys: reduces on right face" env ctx (mkApp (mkSys (feq i0 i1) ftop a b) one) b
  expectDefEq "sys: endpoint substitution" env ctx
    (mkApp (mkSys (feq i0 i0) (feq i0 i1) a b) one) a
  expectNotDefEq "sys: stuck on interior" env ctxO
    (mkApp (mkSys (feq i i0) (feq i i1) a b) (hoasVar "o1")) a
  -- partial elements are compared under their cofibration
  expectDefEq "partial: compared under i=0" env ctx (cpart (feq i i0) (pAt i)) (cpart (feq i i0) a)
  expectNotDefEq "partial: not equal under i=1" env ctx (cpart (feq i i1) (pAt i)) (cpart (feq i i1) a)
  expectDefEq "partial: bot" env ctx (cpart fbot a) (cpart fbot b)
  expectDefEq "partial: sys eta" env ctx (mkSys (feq i i0) (feq i i1) a b)
    (lam "o" (IsOne (for' (feq i i0) (feq i i1))) fun _ => papp l0 (cline A) a b p i)

  -- bodies under `IsOne` binders are checked under the restriction
  let idSub := lam "z" (Sub l0 A ftop (cpart ftop (pAt i))) fun z => z
  expectType "partial: body checked under i=0" env ctx
    (cpart (feq i i0) (mkApp idSub (inS l0 A ftop a))) (Partial l0 (feq i i0) (Sub l0 A ftop (cpart ftop (pAt i))))
  expectIllTyped "partial: body ill-typed under i=1" env ctx (cpart (feq i i1) (mkApp idSub (inS l0 A ftop a)))

  -- Sub
  let subTy := Sub l0 A (feq i i0) (cpart (feq i i0) (pAt i))
  expectType "Sub: inS checked under the cofibration" env ctx (inS l0 A (feq i i0) a) subTy
  expectNotDefEq "Sub: wrong boundary rejected" env ctx
    (Sub l0 A (feq i i0) (cpart (feq i i0) b)) subTy
  let _ ← expectOk "Sub: inS a : Sub A (i=0) [p i]" env
    (mkDefn `subOk (pi "A" typ fun A => pi "a" A fun a => pi "b" A fun b =>
        pi "p" (PathP l0 (cline A) a b) fun p => pi "i" I fun i =>
        Sub l0 A (feq i i0) (cpart (feq i i0) (papp l0 (cline A) a b p i)))
      (lam "A" typ fun A => lam "a" A fun a => lam "b" A fun _ => lam "p" (PathP l0 (cline A) a b) fun _ =>
        lam "i" I fun i => inS l0 A (feq i i0) a))
  expectFail "Sub: inS b : Sub A (i=0) [p i] rejected" env
    (mkDefn `subBad (pi "A" typ fun A => pi "a" A fun a => pi "b" A fun b =>
        pi "p" (PathP l0 (cline A) a b) fun p => pi "i" I fun i =>
        Sub l0 A (feq i i0) (cpart (feq i i0) (papp l0 (cline A) a b p i)))
      (lam "A" typ fun A => lam "a" A fun _ => lam "b" A fun b => lam "p" (PathP l0 (cline A) a b) fun _ =>
        lam "i" I fun i => inS l0 A (feq i i0) b))
  expectDefEq "Sub: outS inS" env ctx (outS l0 A ftop (cpart ftop a) (inS l0 A ftop a)) a
  let ctxS := ctx.mkLocalDecl ⟨`_hoas_x⟩ `x (Sub l0 A ftop (cpart ftop b))
                 |>.mkLocalDecl ⟨`_hoas_y⟩ `y (Sub l0 A ftop (cpart ftop b))
                 |>.mkLocalDecl ⟨`_hoas_z⟩ `z (Sub l0 A (feq i i0) (cpart (feq i i0) b))
  expectDefEq "Sub: outS on top face" env ctxS (outS l0 A ftop (cpart ftop b) (hoasVar "x")) b
  expectDefEq "Sub: eta on top face" env ctxS (hoasVar "x") (hoasVar "y")
  expectDefEq "Sub: eta inS outS" env ctxS
    (inS l0 A (feq i i0) (outS l0 A (feq i i0) (cpart (feq i i0) b) (hoasVar "z"))) (hoasVar "z")

  -- restriction caches must not leak: `a ≡ p i` holds under `i = 0` only
  let dom := Sub l0 A (feq i i0) (cpart (feq i i0) (pAt i))
  let _ ← expectOk "restriction: control" env
    (mkDefn `leak0 (pi "A" typ fun A => pi "a" A fun a => pi "b" A fun b =>
        pi "p" (PathP l0 (cline A) a b) fun p => pi "i" I fun i =>
        arrow (Sub l0 A (feq i i0) (cpart (feq i i0) (papp l0 (cline A) a b p i)))
              (Sub l0 A (feq i i0) (cpart (feq i i0) (papp l0 (cline A) a b p i))))
      (lam "A" typ fun A => lam "a" A fun a => lam "b" A fun _ => lam "p" (PathP l0 (cline A) a b) fun _ =>
        lam "i" I fun i => lam "w" (Sub l0 A (feq i i0) (cpart (feq i i0) a)) fun _ => inS l0 A (feq i i0) a))
  expectFail "restriction: no cache leak" env
    (mkDefn `leak1 (pi "A" typ fun A => pi "a" A fun a => pi "b" A fun b =>
        pi "p" (PathP l0 (cline A) a b) fun p => pi "i" I fun i =>
        arrow (Sub l0 A (feq i i0) (cpart (feq i i0) (papp l0 (cline A) a b p i)))
              (Sub l0 A ftop (cpart ftop (papp l0 (cline A) a b p i))))
      (lam "A" typ fun A => lam "a" A fun a => lam "b" A fun _ => lam "p" (PathP l0 (cline A) a b) fun _ =>
        lam "i" I fun i => lam "w" (Sub l0 A (feq i i0) (cpart (feq i i0) a)) fun _ => inS l0 A ftop a))
  let _ := dom
  summary


