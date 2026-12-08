import Lean

/-!
Helpers for testing the cubical kernel (`doc/cubical/DESIGN.md`, Sects. 2–3) from an ordinary
(non-cubical) Lean file: a cubical `Kernel.Environment` is built with
`Lean.Kernel.Environment.initCubical`, declarations are hand-built `Expr`s, and results are checked
with the kernel's `whnf` / `isDefEq` / `addDecl`. Each check prints `PASS name` or `FAIL name`.
-/

open Lean

namespace CubicalTest

/-! ## Expressions -/

def cst (n : Name) (ls : List Level := []) : Expr := .const n ls
def l0 : Level := .zero
def l1 : Level := .succ .zero
/-- `Type u` -/
def typ (u : Level := l0) : Expr := .sort (.succ u)
def I  : Expr := cst `Cubical.I
def i0 : Expr := cst `Cubical.i0
def i1 : Expr := cst `Cubical.i1
def F  : Expr := cst `Cubical.F
def feq (r s : Expr) : Expr := mkApp2 (cst `Cubical.F.eq) r s
def ftop : Expr := cst `Cubical.F.top
def fbot : Expr := cst `Cubical.F.bot
def fand (a b : Expr) : Expr := mkApp2 (cst `Cubical.F.and) a b
def for' (a b : Expr) : Expr := mkApp2 (cst `Cubical.F.or) a b
def fforall (f : Expr) : Expr := mkApp (cst `Cubical.F.forall) f
def IsOne (φ : Expr) : Expr := mkApp (cst `Cubical.IsOne) φ
def one : Expr := cst `Cubical.IsOne.one
def Partial (u : Level) (φ A : Expr) : Expr := mkApp2 (cst `Cubical.Partial [u]) φ A
def PathP (u : Level) (A a b : Expr) : Expr := mkApp3 (cst `Cubical.PathP [u]) A a b
def plam (u : Level) (A f : Expr) : Expr := mkApp2 (cst `Cubical.PathP.lam [u]) A f
def papp (u : Level) (A a b p r : Expr) : Expr := mkApp5 (cst `Cubical.PathP.app [u]) A a b p r
def coe (u : Level) (A r s a : Expr) : Expr := mkApp4 (cst `Cubical.coe [u]) A r s a
def hcom (u : Level) (A r s φ tube cap : Expr) : Expr := mkApp6 (cst `Cubical.hcom [u]) A r s φ tube cap
def Sub (u : Level) (A φ p : Expr) : Expr := mkApp3 (cst `Cubical.Sub [u]) A φ p
def inS (u : Level) (A φ a : Expr) : Expr := mkApp3 (cst `Cubical.inS [u]) A φ a
def outS (u : Level) (A φ p x : Expr) : Expr := mkApp4 (cst `Cubical.outS [u]) A φ p x
def sys (u : Level) (φ ψ A a b : Expr) : Expr := mkApp5 (cst `Cubical.sys [u]) φ ψ A a b
def absurd (u : Level) (A : Expr) : Expr := mkApp (cst `Cubical.absurd [u]) A

/-! Binders in higher-order style. Binder names must be distinct along each nesting path. -/

def hoasVar (n : String) : Expr := .fvar ⟨.mkSimple ("_hoas_" ++ n)⟩
def lam (n : String) (ty : Expr) (f : Expr → Expr) (bi := BinderInfo.default) : Expr :=
  let x := hoasVar n
  .lam (.mkSimple n) ty ((f x).abstract #[x]) bi
def pi (n : String) (ty : Expr) (f : Expr → Expr) (bi := BinderInfo.default) : Expr :=
  let x := hoasVar n
  .forallE (.mkSimple n) ty ((f x).abstract #[x]) bi
def ilam (n : String) (ty : Expr) (f : Expr → Expr) : Expr := lam n ty f .implicit
def ipi (n : String) (ty : Expr) (f : Expr → Expr) : Expr := pi n ty f .implicit
def arrow (a b : Expr) : Expr := .forallE `_a a b .default
/-- `fun (_ : IsOne φ) => a` -/
def cpart (φ a : Expr) : Expr := .lam `_o (IsOne φ) a .default
/-- constant line `fun _ => A` -/
def cline (A : Expr) : Expr := .lam `_i I A .default

/-! ## Kernel environment operations

The kernel entry points are declared here as well (same C symbols as `Lean.Cubical.Kernel`), so that
the tests do not depend on that module being part of the `Lean` library. -/

@[extern "lean_kernel_init_cubical"]
opaque initCubicalCore (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment
@[extern "lean_cubical_whnf_core_step"]
opaque cubicalWhnfCoreStep (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option Expr
@[extern "lean_cubical_cofib_normalize"]
opaque cubicalCofibNormalize (env : Kernel.Environment) (lctx : LocalContext) (φ : Expr) : Option Expr
@[extern "lean_cubical_cofib_entails"]
opaque cubicalCofibEntails (env : Kernel.Environment) (lctx : LocalContext) (φ ψ : Expr) : Bool

/-- `Lean.Kernel.Environment.initCubical` -/
def initCubical (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment :=
  if env.constants.fold (fun _ _ _ => false) true then initCubicalCore env
  else .error (.other "init_cubical requires an empty environment")

def initEnv : IO Kernel.Environment := do
  let env ← mkEmptyEnvironment
  match initCubical env.toKernelEnv with
  | .ok k => return k
  | .error e => throw <| IO.userError s!"initCubical failed: {← (e.toMessageData {}).toString}"

def excToString (e : Kernel.Exception) : IO String := (e.toMessageData {}).toString

def mkDefn (n : Name) (ty val : Expr) (lps : List Name := []) : Declaration :=
  .defnDecl { name := n, levelParams := lps, type := ty, value := val, hints := .abbrev, safety := .safe, all := [n] }

def addDecl (env : Kernel.Environment) (d : Declaration) : Except Kernel.Exception Kernel.Environment :=
  Kernel.Environment.addDecl env {} d

def whnf (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  Kernel.whnf (Environment.ofKernelEnv env) lctx e

def isDefEq (env : Kernel.Environment) (lctx : LocalContext) (a b : Expr) : Bool :=
  match Kernel.isDefEq (Environment.ofKernelEnv env) lctx a b with
  | .ok r => r
  | .error _ => false

def inferType (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Except Kernel.Exception Expr :=
  Kernel.check (Environment.ofKernelEnv env) lctx e

/-- A local context with free variables `xs` (name, type), where types may mention earlier ones. -/
def mkLCtx (xs : List (String × Expr)) : LocalContext := Id.run do
  let mut lctx : LocalContext := {}
  for (n, ty) in xs do
    lctx := lctx.mkLocalDecl ⟨.mkSimple ("_hoas_" ++ n)⟩ (.mkSimple n) ty
  return lctx

/-! ## Test reporting -/

initialize failures : IO.Ref Nat ← IO.mkRef 0

def report (name : String) (ok : Bool) (info : String := "") : IO Unit := do
  if ok then
    IO.println s!"PASS {name}"
  else
    failures.modify (· + 1)
    IO.println s!"FAIL {name}{if info.isEmpty then "" else ": " ++ info}"

/-- `d` must be accepted; returns the extended environment. -/
def expectOk (name : String) (env : Kernel.Environment) (d : Declaration) : IO Kernel.Environment := do
  match addDecl env d with
  | .ok env' => report name true; return env'
  | .error e => report name false (← excToString e); return env

/-- `d` must be rejected. -/
def expectFail (name : String) (env : Kernel.Environment) (d : Declaration) : IO Unit := do
  match addDecl env d with
  | .ok _ => report name false "declaration was accepted"
  | .error _ => report name true

/-- `d` must be rejected with an error message containing `msg`. -/
def expectFailWith (name : String) (env : Kernel.Environment) (d : Declaration) (msg : String) : IO Unit := do
  match addDecl env d with
  | .ok _ => report name false "declaration was accepted"
  | .error e =>
    let s ← excToString e
    report name ((s.splitOn msg).length > 1) s!"unexpected error: {s}"

def expectDefEq (name : String) (env : Kernel.Environment) (lctx : LocalContext) (a b : Expr) : IO Unit := do
  match Kernel.isDefEq (Environment.ofKernelEnv env) lctx a b with
  | .ok true => report name true
  | .ok false => report name false s!"not defeq:\n  {a}\n  {b}"
  | .error e => report name false (← excToString e)

def expectNotDefEq (name : String) (env : Kernel.Environment) (lctx : LocalContext) (a b : Expr) : IO Unit := do
  match Kernel.isDefEq (Environment.ofKernelEnv env) lctx a b with
  | .ok false => report name true
  | .ok true => report name false "unexpectedly defeq"
  | .error e => report name false (← excToString e)

/-- `whnf e` has head constant `c`. -/
def expectWhnfHead (name : String) (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) (c : Name) : IO Unit := do
  match whnf env lctx e with
  | .ok r => report name (r.getAppFn.isConstOf c) s!"whnf: {r}"
  | .error ex => report name false (← excToString ex)

/-- `e` type checks and its type is defeq to `ty`. -/
def expectType (name : String) (env : Kernel.Environment) (lctx : LocalContext) (e ty : Expr) : IO Unit := do
  match inferType env lctx e with
  | .ok t => report name (isDefEq env lctx t ty) s!"type: {t}"
  | .error ex => report name false (← excToString ex)

def expectIllTyped (name : String) (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : IO Unit := do
  match inferType env lctx e with
  | .ok t => report name false s!"type checks with type {t}"
  | .error _ => report name true

/-- `whnf e` differs from `e`, type checks (including `sys` side conditions), and has the type of `e`. -/
def expectReductWellTyped (name : String) (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : IO Unit := do
  match inferType env lctx e, whnf env lctx e with
  | .ok t, .ok r =>
    if r == e then report name false "no reduction" else
    match inferType env lctx r with
    | .ok t' => report name (isDefEq env lctx t t') s!"reduct type {t'} vs {t}"
    | .error ex => report name false s!"reduct {r} ill-typed: {← excToString ex}"
  | .error ex, _ => report name false s!"input ill-typed: {← excToString ex}"
  | _, .error ex => report name false (← excToString ex)

def summary : IO Unit := do
  let n ← failures.get
  if n == 0 then IO.println "ALL PASSED" else IO.println s!"{n} FAILED"

/-! ## Inductive types used by several tests -/

def ctor (n : Name) (ty : Expr) : Constructor := { name := n, type := ty }

def indType (n : Name) (ty : Expr) (ctors : List Constructor) (struct := false) : InductiveType :=
  { name := n, type := ty, ctors, isImpredicative := false, isK := false,
    hasProjections := struct, hasEta := struct, hasLargeElim := true }

/-- `N : Type`, `N.z : N`, `N.s : N → N` -/
def N : Expr := cst `N
def nz : Expr := cst `N.z
def ns (n : Expr) : Expr := mkApp (cst `N.s) n
def declN : Declaration :=
  .inductDecl [] 0 [indType `N (typ) [ctor `N.z N, ctor `N.s (arrow N N)]] false

/-- `L (A : Type) : Type`, `L.nil`, `L.cons (a : A) (t : L A)` -/
def L (A : Expr) : Expr := mkApp (cst `L) A
def lnil (A : Expr) : Expr := mkApp (cst `L.nil) A
def lcons (A a t : Expr) : Expr := mkApp3 (cst `L.cons) A a t
def declL : Declaration :=
  .inductDecl [] 1 [indType `L (arrow (typ) (typ))
    [ctor `L.nil (ipi "A" (typ) fun A => L A),
     ctor `L.cons (ipi "A" (typ) fun A => pi "a" A fun _ => pi "t" (L A) fun _ => L A)]] false

/-- `structure Pair (A B : Type) where fst : A; snd : B` -/
def Pair (A B : Expr) : Expr := mkApp2 (cst `Pair) A B
def pmk (A B a b : Expr) : Expr := mkApp4 (cst `Pair.mk) A B a b
def declPair : Declaration :=
  .inductDecl [] 2 [indType `Pair (arrow (typ) (arrow (typ) (typ)))
    [ctor `Pair.mk (pi "A" (typ) fun A => pi "B" (typ) fun B => pi "fst" A fun _ => pi "snd" B fun _ => Pair A B)]
    (struct := true)] false

/-- `structure Sig (A : Type) (B : A → Type) where fst : A; snd : B fst` -/
def Sig (A B : Expr) : Expr := mkApp2 (cst `Sig) A B
def smk (A B a b : Expr) : Expr := mkApp4 (cst `Sig.mk) A B a b
def declSig : Declaration :=
  .inductDecl [] 2 [indType `Sig (pi "A" (typ) fun A => arrow (arrow A (typ)) (typ))
    [ctor `Sig.mk (pi "A" (typ) fun A => pi "B" (arrow A (typ)) fun B =>
      pi "fst" A fun a => pi "snd" (mkApp B a) fun _ => Sig A B)]
    (struct := true)] false

/-- The environment with `N`, `L`, `Pair`, `Sig`. -/
def stdEnv : IO Kernel.Environment := do
  let mut env ← initEnv
  for d in [declN, declL, declPair, declSig] do
    match addDecl env d with
    | .ok e => env := e
    | .error e => throw <| IO.userError s!"failed to add test inductive: {← excToString e}"
  return env

end CubicalTest
