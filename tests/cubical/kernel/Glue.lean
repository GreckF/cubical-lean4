import Harness

/-!
Cubical kernel: `init_cubical_glue` (prelude shape check), `Glue`/`glue`/`unglue`, the formal
composition `hcom {Type}` in the universe with `box`/`cap`, and the Cartesian Kan operations on them
(DESIGN Sect. 5). The prelude (`Sigma`, `isContr`, `fiber`, `isEquiv`, `Equiv`, `idIsEquiv`,
`coeIsEquiv`) is built here as kernel terms.
-/

open Lean CubicalTest

@[extern "lean_kernel_init_cubical_glue"]
opaque initCubicalGlueCore (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment

/-! ## Prelude -/

def lu : Level := .param `u
def lv : Level := .param `v
def luv : Level := .max lu lv

def Sigma' (u v : Level) (A B : Expr) : Expr := mkApp2 (cst `Sigma [u, v]) A B
def smk' (u v : Level) (A B a b : Expr) : Expr := mkApp4 (cst `Sigma.mk [u, v]) A B a b
def fst' (e : Expr) : Expr := .proj `Sigma 0 e
def snd' (e : Expr) : Expr := .proj `Sigma 1 e
def path (u : Level) (A a b : Expr) : Expr := PathP u (cline A) a b
def isContr (u : Level) (A : Expr) : Expr := mkApp (cst `Cubical.isContr [u]) A
def fiber (u v : Level) (A B f y : Expr) : Expr := mkApp4 (cst `Cubical.fiber [u, v]) A B f y
def isEquiv (u v : Level) (A B f : Expr) : Expr := mkApp3 (cst `Cubical.isEquiv [u, v]) A B f
def Equiv (u v : Level) (A B : Expr) : Expr := mkApp2 (cst `Cubical.Equiv [u, v]) A B
def emk (u v : Level) (A B f p : Expr) : Expr := mkApp4 (cst `Cubical.Equiv.mk [u, v]) A B f p
def idIsEquiv (u : Level) (A : Expr) : Expr := mkApp (cst `Cubical.idIsEquiv [u]) A

def declSigma : Declaration :=
  .inductDecl [`u, `v] 2 [indType `Sigma (ipi "α" (typ lu) fun A => arrow (arrow A (typ lv)) (typ luv))
    [ctor `Sigma.mk (ipi "α" (typ lu) fun A => ipi "β" (arrow A (typ lv)) fun B =>
      pi "fst" A fun a => pi "snd" (mkApp B a) fun _ => Sigma' lu lv A B)] (struct := true)] false

def declIsContr : Declaration :=
  mkDefn `Cubical.isContr (arrow (typ lu) (typ lu))
    (lam "A" (typ lu) fun A => Sigma' lu lu A (lam "x" A fun x => pi "y" A fun y => path lu A x y)) [`u]

def declFiber : Declaration :=
  mkDefn `Cubical.fiber
    (ipi "A" (typ lu) fun A => ipi "B" (typ lv) fun B => arrow (arrow A B) (arrow B (typ luv)))
    (ilam "A" (typ lu) fun A => ilam "B" (typ lv) fun B => lam "f" (arrow A B) fun f => lam "y" B fun y =>
      Sigma' lu lv A (lam "x" A fun x => path lv B (mkApp f x) y)) [`u, `v]

def declIsEquiv : Declaration :=
  mkDefn `Cubical.isEquiv
    (ipi "A" (typ lu) fun A => ipi "B" (typ lv) fun B => arrow (arrow A B) (typ luv))
    (ilam "A" (typ lu) fun A => ilam "B" (typ lv) fun B => lam "f" (arrow A B) fun f =>
      pi "y" B fun y => isContr luv (fiber lu lv A B f y)) [`u, `v]

def declEquiv : Declaration :=
  .inductDecl [`u, `v] 2 [indType `Cubical.Equiv (arrow (typ lu) (arrow (typ lv) (typ luv)))
    [ctor `Cubical.Equiv.mk (ipi "A" (typ lu) fun A => ipi "B" (typ lv) fun B =>
      pi "toFun" (arrow A B) fun f => pi "isEquivToFun" (isEquiv lu lv A B f) fun _ => Equiv lu lv A B)]
    (struct := true)] false

/-- `idIsEquiv A y = ((y, refl), fun z k => (h k 0, fun j => h k j))` with
    `h k j = hcom 1 j [k=0 ↦ y, k=1 ↦ i. z.2 @ i] y`. -/
def declIdIsEquiv : Declaration :=
  let ty := pi "A" (typ lu) fun A => isEquiv lu lu A A (lam "a" A fun a => a)
  let val := lam "A" (typ lu) fun A => lam "y" A fun y =>
    let idA := lam "a" A fun a => a
    let fib := fiber lu lu A A idA y
    let beta := lam "x" A fun x => path lu A (mkApp idA x) y
    let center := smk' lu lu A beta y (plam lu (cline A) (lam "j" I fun _ => y))
    let contrTy := lam "c" fib fun c => pi "z" fib fun z => path lu fib c z
    let contr := lam "z" fib fun z =>
      let q := snd' z
      let h (k j : Expr) : Expr :=
        let φ := for' (feq k i0) (feq k i1)
        hcom lu A i1 j φ
          (lam "i" I fun i => sys lu (feq k i0) (feq k i1) (cpart φ A) (cpart (feq k i0) y)
            (cpart (feq k i1) (papp lu (cline A) (fst' z) y q i)))
          (inS lu A φ y)
      plam lu (cline fib) (lam "k" I fun k => smk' lu lu A beta (h k i0) (plam lu (cline A) (lam "j" I fun j => h k j)))
    smk' lu lu fib contrTy center contr
  mkDefn `Cubical.idIsEquiv ty val [`u]

/-- `coeIsEquiv A r s = coe (fun i => isEquiv (coe A i s)) s r (idIsEquiv (A s))` -/
def coeIsEquivTy : Expr :=
  pi "A" (arrow I (typ lu)) fun A => pi "r" I fun r => pi "s" I fun s =>
    isEquiv lu lu (mkApp A r) (mkApp A s) (lam "a" (mkApp A r) fun a => coe lu A r s a)
def declCoeIsEquiv : Declaration :=
  mkDefn `Cubical.coeIsEquiv coeIsEquivTy
    (lam "A" (arrow I (typ lu)) fun A => lam "r" I fun r => lam "s" I fun s =>
      coe lu (lam "i" I fun i => isEquiv lu lu (mkApp A i) (mkApp A s) (lam "a" (mkApp A i) fun a => coe lu A i s a))
        s r (idIsEquiv lu (mkApp A s))) [`u]

/-- `Bool`, `Bool.not` -/
def Bool' : Expr := cst `Bool
def bfalse : Expr := cst `Bool.false
def btrue : Expr := cst `Bool.true
def declBool : Declaration :=
  .inductDecl [] 0 [indType `Bool typ [ctor `Bool.false Bool', ctor `Bool.true Bool']] false
def bnot (b : Expr) : Expr := mkApp (cst `Bool.not) b
def declNot : Declaration :=
  mkDefn `Bool.not (arrow Bool' Bool')
    (lam "b" Bool' fun b => mkApp4 (cst `Bool.rec [l0]) (lam "_m" Bool' fun _ => Bool') btrue bfalse b)

def preludeDecls : List Declaration :=
  [declSigma, declIsContr, declFiber, declIsEquiv, declEquiv, declIdIsEquiv, declCoeIsEquiv]

def addAll (name : String) (env : Kernel.Environment) (ds : List Declaration) : IO Kernel.Environment := do
  let mut env := env
  for d in ds do
    match addDecl env d with
    | .ok e => env := e
    | .error e => report s!"{name}: add declaration" false (← excToString e)
  return env

def expectGlueInit (name : String) (env : Kernel.Environment) : IO Kernel.Environment := do
  match initCubicalGlueCore env with
  | .ok e => report name true; return e
  | .error e => report name false (← excToString e); return env

def expectGlueInitFail (name : String) (env : Kernel.Environment) (msg : String) : IO Unit := do
  match initCubicalGlueCore env with
  | .ok _ => report name false "init_cubical_glue succeeded"
  | .error e =>
    let s ← excToString e
    report name ((s.splitOn msg).length > 1) s!"unexpected error: {s}"

/-- The one-step reduct of `e`, after substituting `t` for the free variable `x`, is defeq to `expected`
    (reducts must be stable under later restrictions, e.g. `r = s`). -/
def expectStableReduct (name : String) (env : Kernel.Environment) (lctx : LocalContext) (e x t expected : Expr)
    (deps : Array Expr := #[]) (args : Array Expr := #[]) : IO Unit := do
  match cubicalWhnfCoreStep env lctx e with
  | none => report name false "no reduction"
  | some red =>
    -- `fun x deps => red` applied to `t args`: the types of `deps` may mention `x`
    let red' := mkAppN (lctx.mkLambda (#[x] ++ deps) red) (#[t] ++ args)
    if red' == expected then report name false "reduct is syntactically the expected term" else
    match inferType env lctx red' with
    | .error ex => report name false s!"substituted reduct ill-typed: {← excToString ex}"
    | .ok _ => report name (isDefEq env lctx red' expected) s!"not defeq: {red'}"

/-! ## Glue, glue, unglue -/

def Glue (u : Level) (A φ T e : Expr) : Expr := mkApp4 (cst `Cubical.Glue [u]) A φ T e
def glue (u : Level) (A φ T e t a : Expr) : Expr := mkApp6 (cst `Cubical.glue [u]) A φ T e t a
def unglue (u : Level) (A φ T e g : Expr) : Expr := mkApp5 (cst `Cubical.unglue [u]) A φ T e g
def box (u : Level) (r s φ B A b a : Expr) : Expr := mkAppN (cst `Cubical.box [u]) #[r, s, φ, B, A, b, a]
def cap (u : Level) (r s φ B A x : Expr) : Expr := mkAppN (cst `Cubical.cap [u]) #[r, s, φ, B, A, x]
def toFun (e : Expr) : Expr := .proj `Cubical.Equiv 0 e
def hcomU (r s φ B A : Expr) : Expr := hcom l1 typ r s φ B A
def outU (φ B A : Expr) : Expr := outS l1 typ φ B A

def A : Expr := hoasVar "A"
def T : Expr := hoasVar "T"
def e : Expr := hoasVar "e"
def i : Expr := hoasVar "i"
def j : Expr := hoasVar "j"
def r : Expr := hoasVar "r"
def s : Expr := hoasVar "s"
def t : Expr := hoasVar "t"
def a : Expr := hoasVar "a"
def pn : Expr := hoasVar "pn"
def Tl : Expr := hoasVar "Tl"
def el : Expr := hoasVar "el"
def Bf : Expr := hoasVar "Bf"
def c : Expr := hoasVar "c"

/-- `Glue A [i = 0 ↦ (T, e)]` -/
def G0 (φ : Expr := feq i i0) : Expr := Glue l0 A φ (cpart φ T) (cpart φ e)
def gx : Expr := hoasVar "gx"
def hx : Expr := hoasVar "hx"
def tube : Expr := hoasVar "tube"
def capv : Expr := hoasVar "capv"
def Mv : Expr := hoasVar "Mv"
def Hv : Expr := hoasVar "Hv"
def tubeU : Expr := hoasVar "tubeU"
def capU : Expr := hoasVar "capU"
def Vv : Expr := hoasVar "Vv"
def p : Expr := hoasVar "p"
def tubeV : Expr := hoasVar "tubeV"
def capV : Expr := hoasVar "capV"
def W : Expr := hoasVar "W"
def tubeW : Expr := hoasVar "tubeW"
def capW : Expr := hoasVar "capW"

/-- `Glue A {x = 0 ∨ c = 1} (T x) (e x)` along `x` -/
def glueLine : Expr := lam "x" I fun x =>
  let φ := for' (feq x i0) (feq c i1)
  Glue l0 A φ (cpart φ (mkApp Tl x)) (cpart φ (mkApp el x))

/-- `hcom {Type} i0 i1 {x = 0 ∨ c = 1} (fun k => Bf x k) (inS (Bf x 0))` along `x` -/
def hU (x : Expr) : Expr :=
  let φ := for' (feq x i0) (feq c i1)
  hcomU i0 i1 φ (lam "k" I fun k => cpart φ (mkApp2 Bf x k)) (inS l1 typ φ (mkApp2 Bf x i0))
def hULine : Expr := lam "x" I hU

/-- `hcom {Type} r s {x = 0 ∨ c = 1} (fun k => Bf x k) (inS (Bf x r))` along `x`: varying `φ` with
    variable endpoints -/
def hV (x : Expr) : Expr :=
  let φ := for' (feq x i0) (feq c i1)
  hcomU r s φ (lam "k" I fun k => cpart φ (mkApp2 Bf x k)) (inS l1 typ φ (mkApp2 Bf x r))
def hVLine : Expr := lam "x" I hV

/-! ## ua -/

def eNot : Expr := emk l0 l0 Bool' Bool' (cst `Bool.not) pn
def idEquiv (X : Expr) : Expr := emk l0 l0 X X (lam "a'" X fun a' => a') (idIsEquiv l0 X)
/-- `ua e i = Glue B [i=0 ↦ (A, e), i=1 ↦ (B, id)]` for `e : A ≃ B` -/
def ua (X Y eq k : Expr) : Expr :=
  let φ := for' (feq k i0) (feq k i1)
  let Ts := sys l1 (feq k i0) (feq k i1) (cpart φ typ) (cpart (feq k i0) X) (cpart (feq k i1) Y)
  let Es := sys l0 (feq k i0) (feq k i1) (lam "o" (IsOne φ) fun o => Equiv l0 l0 (mkApp Ts o) Y)
    (cpart (feq k i0) eq) (cpart (feq k i1) (idEquiv Y))
  Glue l0 Y φ Ts Es
def uaNot (k : Expr) : Expr := ua Bool' Bool' eNot k
def uaNotLine : Expr := lam "k" I uaNot

/-- `trans (refl Bool) (ua not)` as a line of formal compositions in the universe -/
def compLine : Expr := lam "x" I fun x =>
  let φ := for' (feq x i0) (feq x i1)
  hcomU i0 i1 φ
    (lam "k" I fun k => sys l1 (feq x i0) (feq x i1) (cpart φ typ) (cpart (feq x i0) Bool') (cpart (feq x i1) (uaNot k)))
    (inS l1 typ φ Bool')

/-- `hcom {Type} i0 i1 [j=0 ↦ Bool, j=1 ↦ Bool] Bool` -/
def φj : Expr := for' (feq j i0) (feq j i1)
def Bc : Expr := lam "k" I fun _ => cpart φj Bool'
def Abc : Expr := inS l1 typ φj Bool'
def Hc : Expr := hcomU i0 i1 φj Bc Abc

def ctx : LocalContext := mkLCtx [("A", typ), ("T", typ), ("e", Equiv l0 l0 T A), ("i", I), ("j", I),
  ("r", I), ("s", I), ("c", I), ("t", T), ("a", A), ("pn", isEquiv l0 l0 Bool' Bool' (cst `Bool.not)),
  ("gx", G0), ("Tl", arrow I typ), ("el", pi "x" I fun x => Equiv l0 l0 (mkApp Tl x) A),
  ("Bf", arrow I (arrow I typ)),
  ("tube", pi "k" I fun _ => Partial l0 (feq j i1) G0),
  ("capv", Sub l0 G0 (feq j i1) (mkApp tube r)),
  ("Mv", mkApp glueLine r),
  ("Hv", hU r),
  ("tubeU", pi "k" I fun _ => Partial l0 (feq j i1) (hU i)),
  ("capU", Sub l0 (hU i) (feq j i1) (mkApp tubeU r)), ("hx", Hc), ("Vv", hV j), ("p", I), ("tubeV", pi "k" I fun _ => Partial l0 (feq c i1) (hV j)), ("capV", Sub l0 (hV j) (feq c i1) (mkApp tubeV p)),
  ("W", mkApp2 Bf j r), ("tubeW", pi "k" I fun _ => Partial l0 (feq c i1) (mkApp2 Bf j r)),
  ("capW", Sub l0 (mkApp2 Bf j r) (feq c i1) (mkApp tubeW p))]

def main : IO Unit := do
  let base ← initEnv
  let base ← addAll "base" base [declBool, declNot]
  -- prelude shape check
  expectGlueInitFail "init: missing prelude" base "must define 'Sigma'"
  let good ← addAll "prelude" base preludeDecls
  let env ← expectGlueInit "init: good prelude" good
  expectGlueInitFail "init: twice" env "already"
  let badIsContr := mkDefn `Cubical.isContr (arrow (typ lu) (typ lu))
    (lam "A" (typ lu) fun A => Sigma' lu lu A (lam "x" A fun _ => A)) [`u]
  let bad1 ← addAll "bad isContr" base [declSigma, badIsContr, declFiber, declIsEquiv, declEquiv]
  expectGlueInitFail "init: wrong isContr" bad1 "'Cubical.isContr' does not have the expected definition"
  let badFiber := mkDefn `Cubical.fiber
    (ipi "A" (typ lu) fun A => ipi "B" (typ lv) fun B => arrow (arrow A B) (arrow B (typ luv)))
    (ilam "A" (typ lu) fun A => ilam "B" (typ lv) fun B => lam "f" (arrow A B) fun f => lam "y" B fun y =>
      Sigma' lu lv A (lam "x" A fun x => path lv B y (mkApp f x))) [`u, `v]
  let bad2 ← addAll "bad fiber" base [declSigma, declIsContr, badFiber]
  expectGlueInitFail "init: fiber with reversed path" bad2 "'Cubical.fiber' does not have the expected definition"
  let badEquiv := mkDefn `Cubical.Equiv (arrow (typ lu) (arrow (typ lv) (typ luv)))
    (lam "A" (typ lu) fun A => lam "B" (typ lv) fun B => Sigma' (.max lu lv) luv (arrow A B) (lam "f" (arrow A B) fun f => isEquiv lu lv A B f)) [`u, `v]
  let bad3 ← addAll "bad Equiv" base [declSigma, declIsContr, declFiber, declIsEquiv, badEquiv]
  expectGlueInitFail "init: Equiv not a structure" bad3 "'Cubical.Equiv' must be a structure"
  let bad4 ← addAll "no coeIsEquiv" base [declSigma, declIsContr, declFiber, declIsEquiv, declEquiv]
  expectGlueInitFail "init: missing coeIsEquiv" bad4 "must define 'Cubical.coeIsEquiv'"
  let badCoe := mkDefn `Cubical.coeIsEquiv
    (pi "A" (arrow I (typ lu)) fun A => pi "r" I fun r => pi "s" I fun _ =>
      isEquiv lu lu (mkApp A r) (mkApp A r) (lam "a" (mkApp A r) fun a => a))
    (lam "A" (arrow I (typ lu)) fun A => lam "r" I fun r => lam "s" I fun _ => idIsEquiv lu (mkApp A r)) [`u]
  let bad5 ← addAll "bad coeIsEquiv" base [declSigma, declIsContr, declFiber, declIsEquiv, declEquiv, declIdIsEquiv, badCoe]
  expectGlueInitFail "init: coeIsEquiv with the wrong type" bad5 "'Cubical.coeIsEquiv' does not have the expected type"
  -- `Glue` boundary
  expectDefEq "Glue at φ = ⊤" env ctx (G0 ftop) T
  expectDefEq "Glue at i = 0 after substitution" env ctx (mkApp (lam "k" I fun k => G0 (feq k i0)) i0) T
  expectNotDefEq "Glue at i = 0 does not reduce" env ctx G0 T
  expectWhnfHead "Glue stuck" env ctx G0 `Cubical.Glue
  expectType "Glue is a type" env ctx G0 typ
  -- glue / unglue
  let tp := cpart (feq i i0) t
  let ap := inS l0 A (feq i i0) (mkApp (toFun e) t)
  expectType "glue: typing" env ctx (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) tp ap) G0
  expectDefEq "glue at φ = ⊤" env ctx
    (glue l0 A ftop (cpart ftop T) (cpart ftop e) (cpart ftop t) (inS l0 A ftop (mkApp (toFun e) t))) t
  expectDefEq "unglue (glue t a) = outS a" env ctx
    (unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) tp ap))
    (mkApp (toFun e) t)
  expectDefEq "unglue at φ = ⊤" env ctx (unglue l0 A ftop (cpart ftop T) (cpart ftop e) t) (mkApp (toFun e) t)
  expectNotDefEq "unglue does not reduce on a neutral" env ctx
    (unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) gx) (mkApp (toFun e) gx)
  expectDefEq "Glue eta" env ctx gx
    (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) (cpart (feq i i0) gx)
      (inS l0 A (feq i i0) (unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) gx)))
  expectNotDefEq "Glue eta: different base" env ctx gx
    (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) (cpart (feq i i0) gx)
      (inS l0 A (feq i i0) (mkApp (toFun e) gx)))
  expectIllTyped "glue: base does not match on φ" env ctx
    (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) tp (inS l0 A (feq i i0) a))
  expectIllTyped "glue: wrong face" env ctx
    (glue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) (cpart (feq i i1) t) ap)
  expectIllTyped "Glue: equivalence of the wrong type" env ctx
    (Glue l0 T (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e))
  -- ua not
  expectDefEq "ua not at 0" env ctx (uaNot i0) Bool'
  expectDefEq "ua not at 1" env ctx (uaNot i1) Bool'
  expectType "ua not is a line of types" env ctx uaNotLine (arrow I typ)
  expectDefEq "transport along ua not: true ↦ false" env ctx (coe l0 uaNotLine i0 i1 btrue) bfalse
  expectDefEq "transport along ua not: false ↦ true" env ctx (coe l0 uaNotLine i0 i1 bfalse) btrue
  expectNotDefEq "transport along ua not is not the identity" env ctx (coe l0 uaNotLine i0 i1 btrue) btrue
  expectDefEq "transport along ua id: true ↦ true" env ctx
    (coe l0 (lam "k" I fun k => ua Bool' Bool' (idEquiv Bool') k) i0 i1 btrue) btrue
  -- coe along Glue lines: reducts are well typed (sys side conditions, glue base condition)
  expectReductWellTyped "coe Glue line: reduct" env ctx (coe l0 glueLine r s Mv)
  expectDefEq "coe Glue line r r" env ctx (coe l0 glueLine r r Mv) Mv
  -- hcom in Glue
  let hG := hcom l0 G0 r s (feq j i1) tube capv
  expectReductWellTyped "hcom Glue: reduct" env ctx hG
  expectWhnfHead "hcom Glue: glue" env ctx hG `Cubical.glue
  expectDefEq "hcom Glue: unglue" env ctx
    (unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) hG)
    (hcom l0 A r s (for' (feq j i1) (feq i i0))
      (lam "k" I fun k => sys l0 (feq j i1) (feq i i0) (cpart (for' (feq j i1) (feq i i0)) A)
        (lam "o" (IsOne (feq j i1)) fun o => unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e) (mkApp2 tube k o))
        (lam "o" (IsOne (feq i i0)) fun _ => mkApp (toFun e) (hcom l0 T r k (feq j i1) tube capv)))
      (inS l0 A (for' (feq j i1) (feq i i0)) (unglue l0 A (feq i i0) (cpart (feq i i0) T) (cpart (feq i i0) e)
        (outS l0 G0 (feq j i1) (mkApp tube r) capv))))
  -- formal composition in the universe
  let Hj := mkApp compLine j
  expectWhnfHead "hcom {Type}: formal" env ctx Hj `Cubical.hcom
  expectType "hcom {Type}: a type" env ctx Hj typ
  expectDefEq "hcom {Type} at j = 0" env ctx (mkApp compLine i0) Bool'
  expectDefEq "hcom {Type} at j = 1" env ctx (mkApp compLine i1) Bool'
  let bx := box l0 i0 i1 φj Bc Abc (cpart φj btrue) (inS l0 Bool' φj btrue)
  expectType "box: typing" env ctx bx Hc
  expectIllTyped "box: base does not match" env ctx (box l0 i0 i1 φj Bc Abc (cpart φj btrue) (inS l0 Bool' φj bfalse))
  expectIllTyped "box: wrong face" env ctx (box l0 i0 i1 φj Bc Abc (cpart (feq j i0) btrue) (inS l0 Bool' φj btrue))
  expectDefEq "cap (box b a) = outS a" env ctx (cap l0 i0 i1 φj Bc Abc bx) btrue
  expectDefEq "box at φ = ⊤" env ctx (mkApp (lam "k" I fun k =>
      let φk := for' (feq k i0) (feq k i1)
      box l0 i0 i1 φk (lam "k'" I fun _ => cpart φk Bool') (inS l1 typ φk Bool')
        (sys l0 (feq k i0) (feq k i1) (cpart φk Bool') (cpart (feq k i0) btrue) (cpart (feq k i1) bfalse))
        (inS l0 Bool' φk btrue)) i1) bfalse
  expectDefEq "box at r = s" env ctx (box l0 i i φj Bc Abc (cpart φj btrue) (inS l0 Bool' φj btrue)) btrue
  expectDefEq "cap at r = s" env ctx (cap l0 i i φj Bc Abc btrue) btrue
  expectDefEq "cap at φ = ⊤" env ctx
    (cap l0 i0 i1 ftop (lam "k" I fun k => cpart ftop (uaNot k)) (inS l1 typ ftop Bool') btrue)
    (coe l0 uaNotLine i1 i0 btrue)
  expectNotDefEq "cap does not reduce on a neutral" env ctx (cap l0 i0 i1 φj Bc Abc hx) hx
  expectDefEq "box eta" env ctx (box l0 i0 i1 φj Bc Abc (cpart φj hx) (inS l0 Bool' φj (cap l0 i0 i1 φj Bc Abc hx))) hx
  -- coe along the composite trans (refl Bool) (ua not)
  expectDefEq "coe along hcom {Type}: true ↦ false" env ctx (coe l0 compLine i0 i1 btrue) bfalse
  expectDefEq "coe along hcom {Type}: false ↦ true" env ctx (coe l0 compLine i0 i1 bfalse) btrue
  expectReductWellTyped "coe hcom {Type} line: reduct" env ctx (coe l0 hULine r s Hv)
  expectDefEq "coe hcom {Type} line r r" env ctx (coe l0 hULine r r Hv) Hv
  -- hcom in a formal composition
  let hH := hcom l0 (hU i) r s (feq j i1) tubeU capU
  expectReductWellTyped "hcom in hcom {Type}: reduct" env ctx hH
  expectWhnfHead "hcom in hcom {Type}: box" env ctx hH `Cubical.box
  -- stability of the reducts under a later restriction
  expectStableReduct "stable: coe Glue line at s := r" env ctx (coe l0 glueLine r s Mv) s r Mv
  expectStableReduct "stable: coe hcom {Type} line at s := r" env ctx (coe l0 hULine r s Hv) s r Hv
  expectStableReduct "stable: hcom Glue at s := r" env ctx hG s r (outS l0 G0 (feq j i1) (mkApp tube r) capv)
  expectStableReduct "stable: hcom in hcom {Type} at s := r" env ctx hH s r (outS l0 (hU i) (feq j i1) (mkApp tubeU r) capU)
  expectReductWellTyped "coe hcom {Type} line, variable endpoints: reduct" env ctx (coe l0 hVLine j p Vv)
  -- when the composition degenerates (s := r) the line is `x. Bf x r` and coe must agree with it
  expectStableReduct "stable: coe hcom {Type} line at its r = s" env ctx (coe l0 hVLine j p Vv) s r
    (coe l0 (lam "x" I fun x => mkApp2 Bf x r) j p W) #[Vv] #[W]
  let hV' := hcom l0 (hV j) p i (feq c i1) tubeV capV
  expectReductWellTyped "hcom in hcom {Type}, variable endpoints: reduct" env ctx hV'
  expectStableReduct "stable: hcom in hcom {Type} at its r = s" env ctx hV' s r
    (hcom l0 (mkApp2 Bf j r) p i (feq c i1) tubeW capW) #[Vv, tubeV, capV] #[W, tubeW, capW]
  summary
