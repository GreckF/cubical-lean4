/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Elab.Match
public import Lean.Meta.Match.Cubical.Basic
public import Lean.Meta.Match.Cubical.NoConfusion
import Lean.Meta.Cubical.DefEq
import Lean.Meta.DecLevel
import Lean.Meta.Transform
import Lean.Elab.SyntheticMVars
import Lean.Elab.Binders

/-!
# Pattern matching in cubical mode

`doc/cubical/DESIGN.md`, Sect. 7. In cubical mode `match` (and hence definitions by equations,
`fun | …` and `nomatch`) is elaborated by a dedicated clause compiler instead of
`Lean.Meta.Match` (which needs `Prop`, `Eq`, `HEq`, `PProd`, …). Clauses are compiled to a case
tree in the style of [CAgda] Sect. 4.3, and every split is a `T.rec` application:

* the motive of a split on `y : T ps ixs` abstracts `y`, its indices and every variable whose
  type depends on them (generalisation), so the minor premises see the refined context;
* indices are unified *definitionally* where possible: for variables and constructor patterns the
  motive computes by case analysis on the index (`IxCase`), yielding `PUnit` for constructors whose
  indices conflict (no clause needed) and binding the pattern variables to the subterms of the
  constructor's indices. No transport is involved, so functions compute on constructors
  (Cartesian `coe` has no regularity). The other index subterms give path equations in the motive,
  solved in each case by `solveEqs` (deletion, solution by transport, injectivity and conflict by
  `noConfusion`);
* a path constructor's minor premise is `fun δ ihs dims => inS rhs`; the boundary is checked
  before the term is built, giving an error that names the clause and the face;
* `T.hcom` and `T.transpX` need no clauses: the recursor's computation rules give them;
* structural recursion: if the `match` is the body of a definition `f` and the right-hand sides
  call `f`, the first split is on the recursive argument and the motive generalises the other
  varying arguments; recursive calls on (applied) recursive fields become inductive hypotheses.
  If that fails, course-of-values recursion: the recursor computes pairs of the value and a memo
  table (`mkBelow`, `Prod`/`PUnit` by `T.rec`, no `Prop`), and calls on any structural subterm
  become projections of the table (not for higher inductive types).

To make the boundary conditions definitional, splits are uniform: a variable is split as soon as
*some* clause has a constructor pattern at its position, in every branch.
-/

public section

namespace Lean.Elab.Cubical.Match
open Meta Term Lean.Meta.Cubical Lean.Meta.Match.Cubical

/-- Position of a case-tree variable: discriminant index, then (constructor, field index) steps. -/
abbrev Pos := Array (Name × Nat)

structure MatchClause where
  idx : Nat
  ref : Syntax
  pats : Array Syntax
  rhs : Syntax

/-- Structural recursion of the definition `fn` whose arguments are `args` on `args[pos]`. -/
structure RecInfo where
  fn : Expr
  args : Array Expr
  pos : Nat
  done : Bool := false
  /-- Argument positions passed to the inductive hypotheses (the generalised arguments). -/
  genPos : Array Nat := #[]
  /-- Argument positions determined by the recursive argument's indices. -/
  ixPos : Array Nat := #[]
  /--
  Recursive fields (possibly applied) and their inductive hypotheses. With `cov`, the structural
  subterms and their memo-table entries (pairs of the value and the table of the subterm).
  -/
  ihs : Array (Expr × Expr) := #[]
  /-- Course-of-values recursion (the split computes a memo table, `brecOn`-style). -/
  cov : Bool := false

/--
Boundary condition of a path-constructor case compiled in *path mode*: the case tree computes a
(nested) path whose endpoints are the boundary, and the leaves abstract the dimensions `dims`.
-/
structure Bnd where
  dims : Array Expr
  φ : Expr
  /-- `u : Partial φ inner` -/
  u : Expr
  inner : Expr
  /-- The constructor term and its boundary `c.boundary … 1`, for error messages. -/
  cApp : Expr
  ctorBoundary : Expr

def Bnd.map (b : Bnd) (f : Expr → Expr) : Bnd :=
  { b with φ := f b.φ, u := f b.u, inner := f b.inner, cApp := f b.cApp,
           ctorBoundary := f b.ctorBoundary }

structure Problem where
  lhs : Array Expr
  goal : Expr
  pos : Array (FVarId × Pos) := #[]
  /-- Accessible names of refined variables and their values. -/
  renames : Array (Name × Expr) := #[]
  /-- Current values of the definition's arguments (for recursion). -/
  subst : Array (Expr × Expr) := #[]
  /-- Variables replaced by a split. -/
  dead : Array FVarId := #[]
  rec? : Option RecInfo := none
  bnd? : Option Bnd := none
  /-- Explanations for the missing cases error. -/
  notes : Array MessageData := #[]

structure Ctx where
  clauses : Array MatchClause
  used : IO.Ref (Array Nat)
  /-- Number of splits so far. -/
  splits : IO.Ref Nat

abbrev M := ReaderT Ctx TermElabM

def recursionTag : Name := `cubicalStructuralRecursion
def boundaryTag : Name := `cubicalBoundaryMismatch

def throwRecErr (msg : MessageData) : MetaM α :=
  throwError (MessageData.tagged recursionTag msg)

def isRecErr (ex : Exception) : Bool :=
  match ex with
  | .error _ msg => msg.hasTag (· == recursionTag)
  | _ => false

/-! ## Patterns -/

inductive PatView where
  | wild
  | var (id : Syntax)
  /-- A constructor pattern whose constructor depends on the (unknown) type. -/
  | ctorUnresolved
  /-- Constructor and the patterns of its fields (`none`: wildcard). -/
  | ctor (c : Name) (fields : Array (Option Syntax))

partial def unwrap (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Parser.Term.paren || stx.isOfKind ``Parser.Term.typeAscription then
    unwrap stx[1]
  else stx

def isCtor (c : Name) : CoreM Bool := do
  return (← getEnv).find? c matches some (.ctorInfo _)

def resolveCtor? (id : Syntax) : TermElabM (Option Name) := do
  let cs ← try resolveGlobalName id.getId catch _ => pure []
  for (c, fs) in cs do
    if fs.isEmpty && (← isCtor c) then return some c
  return none

/-- The field patterns of `c args` (`explicit`: `@c args`, the arguments include the parameters). -/
def ctorFieldPats (ref : Syntax) (c : Name) (args : Array Syntax) (explicit : Bool) :
    TermElabM (Array (Option Syntax)) := do
  let ctorVal ← getConstInfoCtor c
  forallTelescope ctorVal.type fun xs _ => do
    let fields := xs[ctorVal.numParams...*].toArray
    let decls ← fields.mapM (·.fvarId!.getDecl)
    let mut res : Array (Option Syntax) := Array.replicate ctorVal.numFields none
    if explicit then
      unless args.size == ctorVal.numParams + ctorVal.numFields do
        throwErrorAt ref "invalid pattern: `@{c}` expects {ctorVal.numParams + ctorVal.numFields} arguments"
      for h : j in [0:ctorVal.numFields] do
        res := res.set! j (some args[ctorVal.numParams + j]!)
      return res
    let mut j := 0
    for arg in args do
      if arg.isOfKind ``Parser.Term.namedArgument then
        let n := arg[1].getId
        let some k := decls.findIdx? (·.userName == n)
          | throwErrorAt arg "invalid pattern: `{c}` has no field `{n}`"
        res := res.set! k (some arg[3])
      else if arg.isOfKind ``Parser.Term.ellipsis then
        break
      else
        while j < decls.size && !decls[j]!.binderInfo.isExplicit do j := j + 1
        unless j < decls.size do
          throwErrorAt arg "invalid pattern: too many arguments for constructor `{c}`"
        res := res.set! j (some arg)
        j := j + 1
    return res

def mkTupleStx (elems : Array Syntax) : Syntax :=
  if elems.size == 1 then elems[0]! else
  let rest := elems.extract 1 elems.size
  let sep := mkNullNode (rest.foldl (init := #[]) fun acc e =>
    (if acc.isEmpty then acc else acc.push (mkAtom ",")).push e)
  Syntax.node .none ``Parser.Term.tuple
    #[mkAtom "(", mkNullNode #[elems[0]!, mkAtom ",", sep], mkAtom ")"]

/-- Views a pattern; `ind?` is the inductive type of the matched term, if known. -/
partial def viewPat (stx : Syntax) (ind? : Option Name) : TermElabM PatView := do
  let stx := unwrap stx
  if stx.isOfKind ``Parser.Term.hole || stx.isOfKind ``Parser.Term.inaccessible then
    return .wild
  if stx.isIdent then
    if let some c ← resolveCtor? stx then
      return .ctor c (← ctorFieldPats stx c #[] false)
    if stx.getId.eraseMacroScopes.isAtomic then
      return .var stx
    throwErrorAt stx "invalid pattern: `{stx.getId}` is not a constructor"
  if let some n := stx.isNatLit? then
    if n == 0 then return .ctor ``Nat.zero #[]
    return .ctor ``Nat.succ #[some (Syntax.mkNumLit (toString (n - 1)))]
  if stx.isOfKind ``Parser.Term.dotIdent then
    let some ind := ind? | return .ctorUnresolved
    let c := ind ++ stx[1].getId
    unless ← isCtor c do throwErrorAt stx "invalid pattern: `{c}` is not a constructor"
    return .ctor c (← ctorFieldPats stx c #[] false)
  if stx.isOfKind ``Parser.Term.app then
    let mut fn := unwrap stx[0]
    let args := stx[1].getArgs
    let mut explicit := false
    if fn.isOfKind ``Parser.Term.explicit then
      explicit := true
      fn := unwrap fn[1]
    let c ← if fn.isOfKind ``Parser.Term.dotIdent then
        match ind? with
        | some ind => pure (ind ++ fn[1].getId)
        | none => return .ctorUnresolved
      else if fn.isIdent then
        match ← resolveCtor? fn with
        | some c => pure c
        | none => throwErrorAt fn "invalid pattern: `{fn.getId}` is not a constructor"
      else throwErrorAt fn "invalid pattern: constructor expected"
    unless ← isCtor c do throwErrorAt fn "invalid pattern: `{c}` is not a constructor"
    return .ctor c (← ctorFieldPats stx c args explicit)
  if stx.isOfKind ``Parser.Term.explicit then
    let fn := unwrap stx[1]
    if fn.isIdent then
      if let some c ← resolveCtor? fn then
        return .ctor c (← ctorFieldPats stx c #[] true)
    throwErrorAt stx "invalid pattern"
  if stx.isOfKind ``Parser.Term.anonymousCtor then
    let some ind := ind? | return .ctorUnresolved
    let indVal ← getConstInfoInduct ind
    let [c] := indVal.ctors
      | throwErrorAt stx "invalid pattern: `{ind}` does not have exactly one constructor"
    return .ctor c (← ctorFieldPats stx c stx[1].getSepArgs false)
  if stx.isOfKind ``Parser.Term.tuple then
    if stx[1].isNone then throwErrorAt stx "invalid pattern `()`"
    let elems := #[stx[1][0]] ++ stx[1][2].getSepArgs
    return .ctor ``Prod.mk (← ctorFieldPats stx ``Prod.mk #[elems[0]!, mkTupleStx (elems.extract 1 elems.size)] false)
  throwErrorAt stx "unsupported pattern in cubical mode"

def isCtorPat (stx : Syntax) (ind? : Option Name) : TermElabM Bool := do
  match ← viewPat stx ind? with
  | .ctor .. | .ctorUnresolved => return true
  | _ => return false

/-- Whether the pattern `stx` has a constructor pattern at the path `path`. -/
partial def hasCtorAtPath (stx : Syntax) (path : List (Name × Nat)) : TermElabM Bool := do
  match path with
  | [] => isCtorPat stx none
  | (c, j) :: rest =>
    let ind := (← getConstInfoCtor c).induct
    match ← viewPat stx (some ind) with
    | .ctor c' fs =>
      if c' != c then return false
      match fs[j]? with
      | some (some s) => hasCtorAtPath s rest
      | _ => return false
    | _ => return false

def hasCtorAt (cl : MatchClause) (p : Pos) : TermElabM Bool := do
  let some (_, k) := p[0]? | return false
  let some stx := cl.pats[k]? | return false
  try hasCtorAtPath stx (p.extract 1 p.size).toList catch _ => return false

inductive MatchRes where
  | fail
  | stuck (y : Expr)
  | done (bs : Array (Syntax × Expr))

def inductiveOf? (type : Expr) : MetaM (Option Name) := do
  let type ← whnf type
  let .const n _ := type.getAppFn | return none
  if (← getEnv).find? n matches some (.inductInfo _) then return some n else return none

mutual
partial def matchPat (stx : Syntax) (q : Expr) : TermElabM MatchRes := do
  let q ← instantiateMVars q
  let ind? ← inductiveOf? (← inferType q)
  match ← viewPat stx ind? with
  | .wild => return .done #[]
  | .var id => return .done #[(id, q)]
  | .ctorUnresolved =>
    throwErrorAt stx "invalid pattern: the type{indentExpr (← inferType q)}\nis not an inductive type"
  | .ctor c fs =>
    if q.isFVar then return .stuck q
    let some (ctorVal, fields) ← asCtorApp? q
      | throwErrorAt stx "cannot match the pattern against{indentExpr q}"
    if some ctorVal.induct != ind? || (← getConstInfoCtor c).induct != ctorVal.induct then
      throwErrorAt stx "type mismatch in pattern: `{c}` is not a constructor of{indentExpr (← inferType q)}"
    if ctorVal.name != c then return .fail
    matchPats fs fields

partial def matchPats (pats : Array (Option Syntax)) (qs : Array Expr) : TermElabM MatchRes := do
  let mut stuck? := none
  let mut bs := #[]
  for h : j in [0:pats.size] do
    let some p := pats[j] | continue
    match ← matchPat p qs[j]! with
    | .fail => return .fail
    | .stuck y => if stuck?.isNone then stuck? := some y
    | .done b => bs := bs ++ b
  if let some y := stuck? then return .stuck y
  return .done bs
end

/-! ## Case trees -/

partial def collectFVarsOrdered (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .fvar _ => if acc.contains e then acc else acc.push e
  | .app f a => collectFVarsOrdered a (collectFVarsOrdered f acc)
  | .mdata _ b => collectFVarsOrdered b acc
  | _ => acc

def Problem.lhsFVars (P : Problem) : Array Expr :=
  P.lhs.foldl (fun acc e => collectFVarsOrdered e acc) #[]

def Problem.posOf? (P : Problem) (x : Expr) : Option Pos :=
  if let .fvar id := x then (P.pos.find? (·.1 == id)).map (·.2) else none

def Problem.current (P : Problem) (a : Expr) : Expr :=
  (P.subst.find? (·.1 == a)).map (·.2) |>.getD a

def Problem.lhsMsg (P : Problem) : MessageData :=
  MessageData.joinSep (P.lhs.toList.map toMessageData) ", "

/-- Free variables of `e` and, transitively, of their types. -/
partial def fvarClosure (e : Expr) : MetaM FVarIdSet := do
  let mut todo := (collectFVars {} (← instantiateMVars e)).fvarIds.toList
  let mut seen : FVarIdSet := {}
  while true do
    match todo with
    | [] => break
    | x :: rest =>
      todo := rest
      if seen.contains x then continue
      seen := seen.insert x
      let d ← x.getDecl
      todo := (collectFVars {} (← instantiateMVars d.type)).fvarIds.toList ++ todo
  return seen

def faceMsg (c : Lean.Meta.Cubical.Clause) : MessageData :=
  if c.subst.isEmpty && c.atoms.isEmpty then "⊤" else
  MessageData.joinSep ((c.subst.toList.map fun (x, v) => m!"{mkFVar x} = {v}") ++
    c.atoms.toList.map toMessageData) " ∧ "

/-- Explains why `a` and `b` differ, descending into common structure. -/
partial def diffMsg (a b : Expr) (fuel : Nat := 16) : MetaM MessageData := do
  let a ← whnfCore (← instantiateMVars a)
  let b ← whnfCore (← instantiateMVars b)
  let report := m!"\n  this case gives{indentExpr a}\n  but the boundary requires{indentExpr b}"
  if fuel == 0 then return report
  match a, b with
  | .lam n d ba bi, .lam _ _ bb _ =>
    withLocalDecl n bi d fun x => diffMsg (ba.instantiate1 x) (bb.instantiate1 x) (fuel - 1)
  | _, _ =>
    if a.getAppFn.isConst && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs then
      let as := a.getAppArgs
      let bs := b.getAppArgs
      let mut diffs := #[]
      for h : k in [0:as.size] do
        unless ← withNewMCtxDepth (isDefEq as[k] bs[k]!) do
          diffs := diffs.push k
      if let #[k] := diffs then
        return ← diffMsg as[k]! bs[k]! (fuel - 1)
    return report

/--
Checks `v ≡ u 1` under each clause of `φ`. `header cl` describes the mismatch on the face `cl`.
-/
def checkBoundary (ref : Syntax) (header : Lean.Meta.Cubical.Clause → MetaM MessageData)
    (φ u v : Expr) : MetaM Unit := do
  let some dnf ← toDNF φ | return
  for cl in dnf do
    let a := restrictTo cl v
    let b := restrictTo cl (mkApp u mkIsOneOne)
    unless ← withNewMCtxDepth (isDefEq a b) do
      throwErrorAt ref (MessageData.tagged boundaryTag m!"{← header cl}:{← diffMsg a b}")

partial def untagBoundary : MessageData → MessageData
  | .withContext c m => .withContext c (untagBoundary m)
  | .withNamingContext c m => .withNamingContext c (untagBoundary m)
  | .tagged n m => if n == boundaryTag then m else .tagged n (untagBoundary m)
  | m => m

/-- `φ` is the boundary `∂ dims` (so the case can be compiled as a nested path). -/
def isStdBoundary (dims : Array Expr) (φ : Expr) : MetaM Bool := do
  let faces := dims.flatMap fun i => #[(mkFEq i mkI0, i), (mkFEq i mkI1, i)]
  return (← cofibEquiv φ (mkSystemCofib faces)) == some true

private def pathLevel (A : Expr) : MetaM Level := do
  decLevel (← getLevel A)

/-- `fun dims => v` as nested `PathP.lam`s. -/
def mkPathLams (dims : Array Expr) (v : Expr) : MetaM Expr := do
  let mut v := v
  for i in dims.reverse do
    let T ← inferType v
    let lvl ← pathLevel T
    v := mkPathPLam lvl (← mkLambdaFVars #[i] T) (← mkLambdaFVars #[i] v)
  return v

/-- `p dims` as nested `PathP.app`s. -/
def mkPathApps (p : Expr) (dims : Array Expr) : MetaM Expr := do
  let mut p := p
  for i in dims do
    let T ← whnf (← inferType p)
    unless T.isAppOfArity PathPName 3 do throwError "path type expected{indentExpr T}"
    let .const _ us := T.getAppFn | unreachable!
    p := mkPathPApp (us.headD Level.zero) (T.getArg! 0) (T.getArg! 1) (T.getArg! 2) p i
  return p

/-- The nested path type with line `inner` over `dims` whose endpoints are the faces of `u`. -/
partial def mkPathGoal (dims : Array Expr) (u inner : Expr) (k : Nat := 0) : MetaM Expr := do
  if h : k < dims.size then
    let i := dims[k]
    let T ← mkPathGoal dims u inner (k + 1)
    let rest := dims.extract (k + 1) dims.size
    let face (ε : Expr) : MetaM Expr := do
      let c : Lean.Meta.Cubical.Clause := { subst := #[(i.fvarId!, ε)] }
      mkPathLams rest (restrictTo c (mkApp u mkIsOneOne))
    return mkPathP (← pathLevel T) (← mkLambdaFVars #[i] T) (← face mkI0) (← face mkI1)
  else
    return inner

/-- Introduces `n` binders of `type` with fresh inaccessible names. -/
partial def introFresh (type : Expr) (n : Nat) (k : Array Expr → Expr → M α) (acc : Array Expr := #[]) : M α := do
  if n == 0 then return ← k acc type
  let type ← if type.isForall then pure type else whnf type
  let .forallE nm d b bi := type | throwError "unexpected minor premise type{indentExpr type}"
  withLocalDecl (← mkFreshUserName nm) bi d.headBeta fun x =>
    introFresh (b.instantiate1 x) (n - 1) k (acc.push x)

/-- Applies the substitutions `ρ` (solutions of index equations) in order. -/
def applyRho (ρ : Array (Expr × Expr)) (e : Expr) : Expr :=
  ρ.foldl (fun e (a, b) => e.replaceFVar a b) e

partial def introGens (toGen : Array Expr) (σ ρ : Array (Expr × Expr)) (k : Array Expr → M α)
    (i : Nat := 0) (acc : Array Expr := #[]) : M α := do
  if h : i < toGen.size then
    let d ← toGen[i].fvarId!.getDecl
    let σ' := σ ++ (toGen.extract 0 i).zip acc
    let ty := applyRho ρ ((← instantiateMVars d.type).replaceFVars (σ'.map (·.1)) (σ'.map (·.2)))
    withLocalDecl d.userName .default ty fun g => introGens toGen σ ρ k (i + 1) (acc.push g)
  else
    k acc

/-- Re-introduces `deps` (the variables depending on a solved variable) with the types under `ρ`. -/
partial def introDeps (deps : Array Expr) (ρ : Array (Expr × Expr)) (k : Array Expr → M α)
    (i : Nat := 0) (acc : Array Expr := #[]) : M α := do
  if h : i < deps.size then
    let d ← deps[i].fvarId!.getDecl
    let ty := applyRho (ρ ++ (deps.extract 0 i).zip acc) (← instantiateMVars d.type)
    withLocalDecl d.userName d.binderInfo ty fun x => introDeps deps ρ k (i + 1) (acc.push x)
  else
    k acc

/-- `PathP (fun _ => A) a b` where `b : A`. -/
def mkPathTy (a b : Expr) : MetaM Expr := do
  let A ← inferType b
  return mkPathP (← typeLevel A) (.lam `_ mkI A .default) a b

/-- `PathP.lam (fun _ => a)`. -/
def mkReflPath (a : Expr) : MetaM Expr := do
  let A ← inferType a
  return mkPathPLam (← typeLevel A) (.lam `_ mkI A .default) (.lam `_ mkI a .default)

/-- `PathP.app e r` for `e` of a path type. -/
def mkPathAppOf (e r : Expr) : MetaM Expr := do
  let T ← whnf (← inferType e)
  unless T.isAppOfArity PathPName 3 do throwError "path type expected{indentExpr T}"
  let .const _ us := T.getAppFn | unreachable!
  return mkPathPApp (us.headD Level.zero) (T.getArg! 0) (T.getArg! 1) (T.getArg! 2) e r

/--
The variables declared after `x` whose types depend on `x` (transitively), ignoring `dead` ones;
`none` if one of them cannot be abstracted in a transport (a `let` or a non-fibrant type).
-/
def dependentsOf (x : Expr) (dead : Array FVarId) : MetaM (Option (Array Expr)) := do
  let lctx ← getLCtx
  let some xd := lctx.find? x.fvarId! | return none
  let mut set : FVarIdSet := ({} : FVarIdSet).insert x.fvarId!
  let mut deps := #[]
  for d in lctx do
    if d.index ≤ xd.index || d.isAuxDecl || d.isImplementationDetail || dead.contains d.fvarId then
      continue
    let ty ← instantiateMVars d.type
    let mentions ← if ty.hasAnyFVar set.contains then pure true
      else if d.isLet then pure ((← instantiateMVars d.value).hasAnyFVar set.contains)
      else pure false
    if mentions then
      if d.isLet then return none
      let ok ← try discard <| typeLevel ty; pure true catch _ => pure false
      unless ok do return none
      deps := deps.push d.toExpr
      set := set.insert d.fvarId
  return some deps

/-- Applies `v` to `PUnit.unit` if its type is `PUnit → _` (the lifted `noConfusionType`). -/
def applyUnitIfLifted (v : Expr) : MetaM Expr := do
  let T ← whnfD (← inferType v)
  if let .forallE _ d _ _ := T then
    if let .const ``PUnit [l] := d then
      return mkApp v (mkConst ``PUnit.unit [l])
  return v

/-- Two constructor applications that differ (recursively, through injective constructors). -/
partial def ctorClash? (a b : Expr) : MetaM (Option (Name × Name × Name)) := do
  let some (ca, fa) ← asCtorApp? a | return none
  let some (cb, fb) ← asCtorApp? b | return none
  if ca.name != cb.name then return some (ca.induct, ca.name, cb.name)
  unless hasNoConfusionCubical (← getEnv) ca.induct do return none
  for (x, y) in fa.zip fb do
    if let some r ← ctorClash? x y then return some r
  return none

def hitClashMsg (ind c₁ c₂ : Name) : MessageData :=
  m!"ruling it out needs the disjointness of `{c₁}` and `{c₂}`, but `{ind}` is a higher inductive \
    type: its constructors may be identified by paths, and it has no `noConfusion`"

/-- State of the unifier for the index equations of a case. -/
structure SolveState where
  /-- Solutions (and the re-introduced dependent variables), applied in order. -/
  ρ : Array (Expr × Expr) := #[]
  /-- Solved variables, replaced dependent variables and used equations. -/
  dead : Array FVarId := #[]
  renames : Array (Name × Expr) := #[]
  notes : Array MessageData := #[]

structure EqCtx where
  /-- The type of the case (after the equations) under a substitution. -/
  bodyTy : Array (Expr × Expr) → Expr
  /-- Builds the case once the equations are solved. -/
  cont : SolveState → M Expr
  /-- Variables replaced by the split. -/
  dead : Array FVarId

inductive ConflictRes where
  | yes
  | no
  /-- A constructor could only be ruled out by disjointness in a higher inductive type. -/
  | hit (msg : MessageData)

/-- Variables to generalise when splitting `y` with index pattern variables `patVars`. -/
def computeToGen (P : Problem) (y : Expr) (patVars : Array Expr) (psFVars : FVarIdSet) (isRec : Bool) :
    MetaM (Array Expr) := do
  let relevant := (collectFVars {} (← instantiateMVars (mkAppN P.goal
    (P.lhs ++ P.renames.map (·.2) ++ P.subst.map (·.2) ++
      (P.rec?.map (·.ihs.flatMap fun (a, b) => #[a, b])).getD #[] ++
      (P.bnd?.map fun b => #[b.u, b.inner]).getD #[])))).fvarSet
  let mut deps : FVarIdSet := patVars.foldl (·.insert ·.fvarId!) ({} : FVarIdSet) |>.insert y.fvarId!
  let mut res := #[]
  for d in ← getLCtx do
    if d.isAuxDecl || d.isLet || d.isImplementationDetail then continue
    let x := d.toExpr
    if x == y || patVars.contains x || P.dead.contains d.fvarId then continue
    let movable := isRec && (P.rec?.any (·.args.contains x)) && !psFVars.contains d.fvarId
    let ty ← instantiateMVars d.type
    let depends := ty.hasAnyFVar deps.contains
    if movable || (depends && (!d.userName.hasMacroScopes || relevant.contains d.fvarId)) then
      let ok ← try
          let l ← getLevel ty
          pure !(← isLevelDefEq l Level.zero)
        catch _ => pure false
      unless ok do
        if movable && !depends then continue
        throwError "pattern matching: cannot generalize{indentExpr x}\nof type{indentExpr ty}\n\
          which is not a fibrant type"
      res := res.push x
      deps := deps.insert d.fvarId
  return res

/-- `Prod.fst p` / `Prod.snd p`. -/
def mkProdProj (fst : Bool) (p : Expr) : MetaM Expr := do
  let T ← whnf (← inferType p)
  unless T.isAppOfArity ``Prod 2 do throwError "product type expected{indentExpr T}"
  let .const _ us := T.getAppFn | unreachable!
  return mkApp3 (mkConst (if fst then ``Prod.fst else ``Prod.snd) us) (T.getArg! 0) (T.getArg! 1) p

/-- `Prod A B` -/
def mkProdType (A B : Expr) : MetaM Expr := do
  return mkApp2 (mkConst ``Prod [← typeLevel A, ← typeLevel B]) A B

/-- Replaces the recursive calls in `e` by inductive hypotheses. -/
partial def replaceRecCalls (P : Problem) (e : Expr) : MetaM Expr := do
  let some r := P.rec? | return e
  unless r.done && e.containsFVar r.fn.fvarId! do return e
  let e ← Meta.transform e (pre := fun t => do
    unless t.getAppFn == r.fn do return .continue
    let args ← t.getAppArgs.mapM (replaceRecCalls P)
    unless args.size ≥ r.args.size do
      throwRecErr m!"structural recursion: unsupported partial application{indentExpr t}"
    let a ← instantiateMVars args[r.pos]!
    let mut base? := none
    let proj (p : Expr) : MetaM Expr := if r.cov then mkProdProj true p else pure p
    for (fld, ih) in r.ihs do
      if base?.isSome then break
      if a == fld then base? := some (← proj ih)
      else if a.getAppFn == fld then base? := some (← proj (mkAppN ih a.getAppArgs))
      else if !r.cov && a.isAppOfArity PathPAppName 5 && a.getArg! 3 == fld then
        let ihType ← whnf (← inferType ih)
        if ihType.isAppOfArity PathPName 3 then
          let .const _ us := ihType.getAppFn | pure ()
          base? := some (mkPathPApp (us.headD Level.zero) (ihType.getArg! 0) (ihType.getArg! 1)
            (ihType.getArg! 2) ih (a.getArg! 4))
    if base?.isNone && r.cov then
      for (fld, ih) in r.ihs do
        if ← (try withNewMCtxDepth (isDefEq a fld) catch _ => pure false) then
          base? := some (← proj ih)
          break
    let some base := base?
      | throwRecErr (if r.cov then
          m!"structural recursion on argument {r.pos + 1}: the argument{indentExpr a}\n\
            of the recursive call{indentExpr t}\nis not a structural subterm of the recursive argument"
        else
          m!"structural recursion on argument {r.pos + 1}: the argument{indentExpr a}\n\
            of the recursive call{indentExpr t}\nis not a recursive field of the split")
    for h : k in [0:r.args.size] do
      if k == r.pos || r.genPos.contains k || r.ixPos.contains k then continue
      unless ← isDefEq args[k]! (P.current r.args[k]) do
        throwRecErr m!"structural recursion on argument {r.pos + 1}: argument {k + 1} of the \
          recursive call{indentExpr t}\nmust be{indentExpr (P.current r.args[k])}"
    let res := mkAppN (mkAppN base (r.genPos.map (args[·]!))) (args.extract r.args.size args.size)
    return .done res)
  let e ← instantiateMVars e
  if e.containsFVar r.fn.fvarId! then
    throwRecErr m!"structural recursion: unsupported recursive call in{indentExpr e}"
  return e

/-- Binds the names of a leaf: renames inaccessible variables or introduces `let`s. -/
partial def withBindings (binds : Array (Name × Option Syntax × Expr)) (k : Array Expr → Array Expr → M α)
    (i : Nat := 0) (lets vals : Array Expr := #[]) : M α := do
  if h : i < binds.size then
    let (n, ref?, v) := binds[i]
    let v ← instantiateMVars v
    if v.isFVar then
      let d ← v.fvarId!.getDecl
      if d.userName.hasMacroScopes && !d.isLet then
        let lctx := (← getLCtx).setUserName v.fvarId! n
        return ← withLCtx lctx (← getLocalInstances) do
          if let some ref := ref? then addLocalVarInfo ref v
          withBindings binds k (i + 1) lets vals
    withLetDecl n (← inferType v) v fun x => do
      if let some ref := ref? then addLocalVarInfo ref x
      withBindings binds k (i + 1) (lets.push x) (vals.push v)
  else
    k lets vals

def motiveLevel (goal body : Expr) : MetaM Level := do
  let l ← try getLevel body catch _ =>
    throwError "pattern matching in cubical mode: the type{indentExpr goal}\nmust be a type in `Type u`"
  try decLevel l catch _ =>
    throwError "pattern matching in cubical mode: the type{indentExpr goal}\nmust be a type in `Type u`"

mutual

partial def compile (P : Problem) : M Expr := do
  if let some r := P.rec? then
    unless r.done do
      return ← split P (P.current r.args[r.pos]!) true
  let ctx ← read
  -- uniform splits
  for y in P.lhsFVars do
    if let some p := P.posOf? y then
      if ← ctx.clauses.anyM (hasCtorAt · p) then
        if (← inductiveOf? (← inferType y)).isSome then
          return ← split P y false
  for cl in ctx.clauses do
    unless cl.pats.size == P.lhs.size do
      throwErrorAt cl.ref "expected {P.lhs.size} patterns, found {cl.pats.size}"
    match ← withRef cl.ref (matchPats (cl.pats.map some) P.lhs) with
    | .fail => continue
    | .stuck y => return ← split P y false
    | .done bs => return ← leaf P cl bs
  -- no clause: eliminate an empty type
  let mut notes := P.notes
  for y in P.lhsFVars do
    match ← allCtorsConflict y with
    | .yes => return ← split P y false
    | .hit msg => notes := notes.push msg
    | .no => pure ()
  let notesMsg := notes.foldl (fun m n => m ++ m!"\nnote: {n}") MessageData.nil
  throwError "missing cases:{indentD P.lhsMsg}{notesMsg}"

partial def leaf (P : Problem) (cl : MatchClause) (bs : Array (Syntax × Expr)) : M Expr := do
  (← read).used.modify (·.push cl.idx)
  let binds := P.renames.map (fun (n, e) => (n, none, e)) ++ bs.map fun (id, e) => (id.getId, some id, e)
  withBindings binds fun lets vals => do
    let goal := (P.bnd?.map (·.inner)).getD P.goal
    let e ← withRef cl.rhs do
      let e ← elabTermEnsuringType cl.rhs goal
      synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let e := e.replaceFVars lets vals
    let e ← replaceRecCalls P e
    let some b := P.bnd? | return e
    checkBoundary cl.ref (fun c => do
        let at_ ← whnf (restrictTo c b.ctorBoundary)
        return m!"boundary mismatch: the case for{indentD P.lhsMsg}\n\
          does not agree with the case for{indentExpr at_}\non the face {faceMsg c}") b.φ b.u e
    mkPathLams b.dims e

/-- The indices of the constructor `c` (with parameters `ps`), in its own telescope. -/
partial def withCtorIndices (indVal : InductiveVal) (us : List Level) (ps : Array Expr) (c : Name)
    (k : Array Expr → MetaM α) : MetaM α := do
  let ty ← instantiateForall ((← getConstInfoCtor c).type.instantiateLevelParams indVal.levelParams us) ps
  forallTelescope ty fun _ t => do
    let t ← whnf t
    k (t.getAppArgs.extract indVal.numParams t.getAppNumArgs)

/--
The index patterns of the scrutinee `y : T ps ixs`: constructor patterns over distinct variables, and
`term`s for the rest (including indices that a constructor's indices cannot be matched against).
-/
partial def indexPats (y : Expr) (indVal : InductiveVal) (us : List Level) (ps ixs : Array Expr) :
    MetaM (Array IxPat) := do
  let psFVars ← fvarClosure (mkAppN (mkConst indVal.name us) ps)
  let mut ixPats := #[]
  let mut seen := #[]
  for ix in ixs do
    let (p, seen') := (← toIxPat (isPatVar y psFVars) ix).linearize seen
    ixPats := ixPats.push p
    seen := seen'
  for c in indVal.ctors do
    let stuck ← withCtorIndices indVal us ps c fun cIxs => do
      let mut stuck := #[]
      for h : k in [0:ixPats.size] do
        if let .stuck .. ← unifyIx ixPats[k] cIxs[k]! then stuck := stuck.push k
      return stuck
    for k in stuck do ixPats := ixPats.set! k (.term ixs[k]!)
  return ixPats

partial def allCtorsConflict (y : Expr) : M ConflictRes := do
  let yType ← whnf (← inferType y)
  let .const indName us := yType.getAppFn | return .no
  let some (.inductInfo indVal) := (← getEnv).find? indName | return .no
  let args := yType.getAppArgs
  let ps := args.extract 0 indVal.numParams
  let ixs := args.extract indVal.numParams args.size
  let ixPats ← indexPats y indVal us ps ixs
  let mut hit? := none
  for c in indVal.ctors do
    let r ← withCtorIndices indVal us ps c fun cIxs => do
      match ← unifyIxs ixPats cIxs with
      | .conflict => return ConflictRes.yes
      | .stuck .. => return .no
      | .ok bs eqs =>
        for (t, s) in eqs do
          let t := t.replaceFVars (bs.map (·.1)) (bs.map (·.2))
          if let some (ind, c₁, c₂) ← ctorClash? t s then
            if hasNoConfusionCubical (← getEnv) ind then return .yes
            return .hit m!"the case `{c}` is not impossible: {hitClashMsg ind c₁ c₂}"
        return .no
    match r with
    | .yes => pure ()
    | .no => return .no
    | .hit m => if hit?.isNone then hit? := some m
  if let some m := hit? then return .hit m
  return .yes

partial def isPatVar (y : Expr) (psFVars : FVarIdSet) (x : Expr) : MetaM Bool := do
  let d ← x.fvarId!.getDecl
  return !d.isLet && !d.isAuxDecl && x != y && !psFVars.contains d.fvarId

partial def split (P : Problem) (y : Expr) (isRec : Bool) : M Expr := do
  (← read).splits.modify (· + 1)
  let yType ← whnf (← inferType y)
  let notInd : MessageData := m!"cannot pattern match on{indentExpr y}\nof type{indentExpr yType}\n\
    which is not an inductive type"
  let .const indName us := yType.getAppFn | throwError notInd
  let some (.inductInfo indVal) := (← getEnv).find? indName | throwError notInd
  unless indVal.all.length == 1 && indVal.numNested == 0 do
    throwError "pattern matching in cubical mode: mutual and nested inductive types are not supported{indentExpr yType}"
  let recVal ← getConstInfoRec (mkRecName indName)
  let np := indVal.numParams
  let args := yType.getAppArgs
  let ps := args.extract 0 np
  let ixs := args.extract np args.size
  let psFVars ← fvarClosure (mkAppN (mkConst indName us) ps)
  let ixPats ← indexPats y indVal us ps ixs
  let patVars := ixPats.flatMap (·.vars)
  let terms := ixPats.flatMap (·.terms)
  if isRec && !terms.isEmpty then
    throwRecErr m!"structural recursion on{indentExpr y}\nof type{indentExpr yType}\nis not supported: \
      its indices are not constructor patterns over distinct variables (they need equations)"
  let toGen ← computeToGen P y patVars psFVars isRec
  let body0 ← mkForallFVars toGen P.goal
  let mut w0 ← motiveLevel P.goal body0
  -- the equations of the `term` index patterns are in the motive
  for t in terms do
    w0 := mkLevelMax w0 (← typeLevel (← inferType t))
  let w := w0.normalize
  -- motive
  let indTy ← instantiateForall (indVal.type.instantiateLevelParams indVal.levelParams us) ps
  let needY := body0.containsFVar y.fvarId!
  let motive ← forallBoundedTelescope indTy indVal.numIndices fun ixs' _ => do
    withLocalDeclD `x (mkAppN (mkConst indName us) (ps ++ ixs')) fun y' => do
      -- `cur`: the current versions of the remaining indices and of the scrutinee
      let rec go (k : Nat) (acc eqs : Array (Expr × Expr)) (cur : Array Expr) : MetaM Expr := do
        if h : k < ixPats.size then
          -- generalise over the later indices whose types depend on this one, and over the
          -- scrutinee if the goal depends on it
          let rest := cur.extract 1
          let keepIx ← (rest.extract 0 (rest.size - 1)).mapM fun x => do
            return (← inferType x).containsFVar cur[0]!.fvarId!
          let keep := keepIx.push (needY || keepIx.any id)
          mkIxCaseSel w cur[0]! ixPats[k] rest keep fun b e cur' =>
            go (k + 1) (acc ++ b) (eqs ++ e) cur'
        else
          let σ := acc.push (y, cur[0]!)
          let app (e : Expr) := e.replaceFVars (σ.map (·.1)) (σ.map (·.2))
          let mut body := app body0
          for (t, ix) in eqs.reverse do
            body := mkForall `e .default (← mkPathTy (app t) ix) body
          return body
      mkLambdaFVars (ixs'.push y') (← go 0 #[] #[] (ixs'.push y'))
  -- recursion
  let mut genPos := #[]
  let mut ixPos := #[]
  if isRec then
    let some r := P.rec? | unreachable!
    for g in toGen do
      let some k := r.args.idxOf? g
        | throwRecErr m!"structural recursion: the variable{indentExpr g}\ndepends on the recursive \
            argument but is not an argument of the function"
      genPos := genPos.push k
    ixPos := patVars.filterMap r.args.idxOf?
  let shapes ← getMinorShapes indName
  -- course-of-values recursion: the recursor computes pairs `(value, table)` where the table
  -- `Below y` holds the pairs of the recursive fields (`brecOn` without `Prop`)
  let cov := isRec && P.rec?.any (·.cov)
  let mut recMotive := motive
  let mut recLevels := w :: us
  let mut belowFn? : Option Expr := none
  if cov then
    if shapes.any (·.isPath) then
      throwRecErr m!"structural recursion on{indentExpr y}\nof the higher inductive type `{indName}`: \
        only primitive recursion (recursive calls on the fields of the constructor) is supported, \
        course-of-values recursion would need a memo table defined on the path constructors, agreeing \
        with the tables of the point constructors on the boundary"
    let (bf, w') ← mkBelow indVal recVal us ps motive w shapes
    belowFn? := some bf
    recMotive ← forallBoundedTelescope indTy indVal.numIndices fun ixs' _ => do
      withLocalDeclD `x (mkAppN (mkConst indName us) (ps ++ ixs')) fun y' => do
        let a := ixs'.push y'
        mkLambdaFVars a (← mkProdType (mkAppN motive a).headBeta (mkAppN bf a).headBeta)
    recLevels := (mkLevelMax w w').normalize :: us
  let mut recType ← instantiateForall (recVal.type.instantiateLevelParams recVal.levelParams recLevels)
    (ps.push recMotive)
  let mut minors := #[]
  for s in shapes do
    let .forallE _ mt b _ := recType | throwError "unexpected recursor type"
    let mt ← Core.betaReduce mt
    let minor ← introFresh mt s.numBinders fun bs body => do
      let δ := bs.extract 0 s.numData
      let ihs := bs.extract s.numData (s.numData + s.ihFields.size)
      let dims := bs.extract (s.numData + s.ihFields.size) bs.size
      let ctorFields := δ ++ dims
      let cApp := mkAppN (mkConst s.ctor us) (ps ++ ctorFields)
      let cType ← whnf (← inferType cApp)
      let cIxs := cType.getAppArgs.extract np cType.getAppNumArgs
      let finish (v : Expr) : M Expr := do
        let v ← if cov then
          -- `(v, table)`, the table made of the inductive hypotheses
          let .const _ prodUs := body.getAppFn | throwError "unexpected minor premise type{indentExpr body}"
          let table ← mkTable (body.getArg! 1) ihs.toList
          pure (mkApp4 (mkConst ``Prod.mk prodUs) (body.getArg! 0) (body.getArg! 1) v table)
        else pure v
        let v ← if s.isPath then
          let .const _ subUs := body.getAppFn | throwError "unexpected minor premise type{indentExpr body}"
          pure (mkInS (subUs.headD Level.zero) (body.getArg! 0) (body.getArg! 1) v)
        else pure v
        mkLambdaFVars bs v
      match ← unifyIxs ixPats cIxs with
      | .stuck _ t =>
        throwError "pattern matching on{indentExpr y}\nof type{indentExpr yType}\ncannot decide whether \
          the index{indentExpr t}\nof constructor `{s.ctor}` matches the index of the scrutinee"
      | .conflict => finish (mkConst ``PUnit.unit [w])
      | .ok bindings eqs0 =>
        let σ0 := bindings.push (y, cApp)
        let body' (pathMode : Bool) (st : SolveState := {}) : M Expr := introGens toGen σ0 st.ρ fun gens => do
          let σ := σ0 ++ toGen.zip gens
          let ks := σ.map (·.1)
          let vs := σ.map (·.2)
          let app (e : Expr) := applyRho st.ρ (e.replaceFVars ks vs)
          let mut pos := P.pos
          if let some py := P.posOf? y then
            for h : j in [0:ctorFields.size] do
              pos := pos.push (ctorFields[j].fvarId!, py.push (s.ctor, j))
          for (g, g') in toGen.zip gens do
            if let some pg := P.posOf? g then pos := pos.push (g'.fvarId!, pg)
          for (a, b) in st.ρ do
            if b.isFVar then
              if let some pa := (pos.find? (·.1 == a.fvarId!)).map (·.2) then
                pos := pos.push (b.fvarId!, pa)
          let mut renames := P.renames.map fun (n, e) => (n, app e)
          for x in #[y] ++ patVars do
            let n := (← x.fvarId!.getDecl).userName
            unless n.hasMacroScopes do renames := renames.push (n, app x)
          renames := renames ++ st.renames.map fun (n, e) => (n, app e)
          let rec' ← P.rec?.mapM fun r => do
            if isRec then
              let ihs' := (s.ihFields.zip ihs).map fun (j, ih) => (app δ[j]!, app ih)
              return ({ r with done := true, genPos, ixPos, ihs := ihs' } : RecInfo)
            else
              let mut new := #[]
              if r.cov then
                -- the table of `y` gives the entries of its recursive fields
                for (a, pair) in r.ihs do
                  unless a == y do continue
                  let mut tbl ← mkProdProj false (app pair)
                  for j in s.ihFields do
                    new := new.push (app δ[j]!, ← mkProdProj true tbl)
                    tbl ← mkProdProj false tbl
              return ({ r with ihs := r.ihs.map (fun (a, b) => (app a, app b)) ++ new } : RecInfo)
          let P' : Problem := {
            lhs := P.lhs.map app, goal := app P.goal, pos, renames,
            subst := P.subst.map fun (a, v) => (a, app v)
            dead := P.dead ++ (#[y] ++ patVars ++ toGen).map (·.fvarId!) ++ st.dead
            rec? := rec', bnd? := P.bnd?.map (·.map app), notes := P.notes ++ st.notes }
          if pathMode then
            -- the boundary of the minor premise, at the generalised variables
            let u := body.getArg! 2
            let φ := body.getArg! 1
            let uG := Expr.lam `o (mkIsOne φ) (mkAppN (mkApp u (.bvar 0)) gens) .default
            let goal ← mkPathGoal dims uG P'.goal
            let boundaryVal := mkApp (mkAppN (mkConst (s.ctor.str "boundary") us) (ps ++ ctorFields)) mkIsOneOne
            let bnd : Bnd := { dims, φ, u := uG, inner := P'.goal, cApp := app cApp,
                               ctorBoundary := app boundaryVal }
            let sub ← compile { P' with goal, bnd? := some bnd }
            return ← mkLambdaFVars gens (← mkPathApps sub dims)
          let used0 := (← (← read).used.get).size
          let splits0 ← (← read).splits.get
          let sub ← compile P'
          let isLeaf := splits0 == (← (← read).splits.get)
          let v ← mkLambdaFVars gens sub
          if s.isPath then
            let used := (← (← read).used.get)
            let clauses := (← read).clauses
            let ref0 ← getRef
            let ref := match used[used0]? with
              | some i => (clauses[i]?.map (·.ref)).getD ref0
              | none => ref0
            let boundaryVal := mkApp (mkAppN (mkConst (s.ctor.str "boundary") us) (ps ++ ctorFields)) mkIsOneOne
            -- name the variables as in the clause
            let mut lctx ← getLCtx
            if let some i := used[used0]? then
              if let some cl := clauses[i]? then
                let r ← try matchPats (cl.pats.map some) P'.lhs catch _ => pure MatchRes.fail
                if let MatchRes.done bs := r then
                  for (id, x) in bs do
                    if let .fvar xId := x then
                      if (← xId.getDecl).userName.hasMacroScopes then
                        lctx := lctx.setUserName xId id.getId
            try
              withLCtx lctx (← getLocalInstances) <| checkBoundary ref (fun c => do
                  let at_ ← whnf (restrictTo c boundaryVal)
                  return m!"boundary mismatch: the case for{indentExpr cApp}\ndoes not agree with \
                    the case for{indentExpr at_}\non the face {faceMsg c}")
                (body.getArg! 1) (body.getArg! 2) v
            catch ex =>
              -- a single case cannot be fixed by propagating the boundary to the leaves
              if isLeaf then
                if let .error ref msg := ex then throw (.error ref (untagBoundary msg))
              throw ex
          return v
        if !eqs0.isEmpty then
          if s.isPath then
            throwError "pattern matching on{indentExpr y}\nof type{indentExpr yType}\nindex equations \
              for the path constructor `{s.ctor}` are not supported"
          -- index equations: solved by the unifier (`solveEqs`)
          let bks := bindings.map (·.1)
          let bvs := bindings.map (·.2)
          let eqs := eqs0.map fun (t, u) => (t.replaceFVars bks bvs, u)
          let base := body0.replaceFVars (σ0.map (·.1)) (σ0.map (·.2))
          let E : EqCtx := {
            bodyTy := fun ρ => applyRho ρ base
            cont := fun st => body' false st
            dead := P.dead ++ (#[y] ++ patVars ++ toGen).map (·.fvarId!) }
          let rec withEqs (i : Nat) (es : Array Expr) : M Expr := do
            if h : i < eqs.size then
              let (t, u) := eqs[i]
              withLocalDeclD (← mkFreshUserName `e) (← mkPathTy t u) fun e => withEqs (i + 1) (es.push e)
            else
              let v ← solveEqs E ((eqs.zip es).toList.map fun ((t, u), e) => (t, u, e)) {}
              mkLambdaFVars es v
          return ← finish (← withEqs 0 #[])
        if s.isPath && P.bnd?.isNone then
          let st ← (saveState : TermElabM _)
          let used ← (← read).used.get
          try
            finish (← body' false)
          catch ex =>
            let isBnd := match ex with
              | .error _ msg => msg.hasTag (· == boundaryTag)
              | _ => false
            unless isBnd && (← isStdBoundary dims (body.getArg! 1)) do throw ex
            -- retry with the boundary propagated to the leaves (nested splits in the case)
            (st.restore : TermElabM Unit)
            (← read).used.set used
            finish (← body' true)
        else
          finish (← body' false)
    minors := minors.push minor
    recType := b.instantiate1 minor
  let refls ← terms.mapM fun t => (mkReflPath t : MetaM Expr)
  let r := mkAppN (mkConst recVal.name recLevels) (ps ++ #[recMotive] ++ minors ++ ixs ++ #[y])
  let r ← if cov then mkProdProj true r else pure r
  return mkAppN r (refls ++ toGen)

/-- The table `(e₁, (e₂, … PUnit.unit))` of type `chainTy` (a `Below` type). -/
partial def mkTable (chainTy : Expr) (ihs : List Expr) : MetaM Expr := do
  let T ← whnf chainTy
  match ihs with
  | [] =>
    let .const ``PUnit [l] := T | throwError "unexpected memo table type{indentExpr T}"
    return mkConst ``PUnit.unit [l]
  | ih :: rest =>
    unless T.isAppOfArity ``Prod 2 do throwError "unexpected memo table type{indentExpr T}"
    let .const _ us := T.getAppFn | unreachable!
    return mkApp4 (mkConst ``Prod.mk us) (T.getArg! 0) (T.getArg! 1) ih (← mkTable (T.getArg! 1) rest)

/--
`Below ixs y` for the motive `motive` (in `Type w`), by `T.rec` into `Type w'`: for `c δ` the product
of `motive (field) × Below (field)` over the recursive fields (`Π a⃗, …` for function-typed fields),
ending with `PUnit`. Returns the function `fun ixs y => Below ixs y` and `w'`.
-/
partial def mkBelow (indVal : InductiveVal) (recVal : RecursorVal) (us : List Level) (ps : Array Expr)
    (motive : Expr) (w : Level) (shapes : Array MinorShape) : MetaM (Expr × Level) := do
  let np := indVal.numParams
  -- `w'`: at least `w` and the levels of the domains of function-typed recursive fields
  let mut wMax := w
  for s in shapes do
    let cty ← instantiateForall ((← getConstInfoCtor s.ctor).type.instantiateLevelParams
      indVal.levelParams us) ps
    wMax ← forallTelescope cty fun xs _ => do
      let mut l := wMax
      for j in s.ihFields do
        l ← forallTelescopeReducing (← inferType xs[j]!) fun as _ => do
          let mut l := l
          for a in as do l := mkLevelMax l (← typeLevel (← inferType a))
          return l
      return l
  let w' := wMax.normalize
  let indTy ← instantiateForall (indVal.type.instantiateLevelParams indVal.levelParams us) ps
  let T := mkAppN (mkConst indVal.name us) ps
  let belowMotive ← forallBoundedTelescope indTy indVal.numIndices fun ixs' _ =>
    withLocalDeclD `x (mkAppN T ixs') fun y' => mkLambdaFVars (ixs'.push y') (mkSort (mkLevelSucc w'))
  let recLevels := mkLevelSucc w' :: us
  let mut recType ← instantiateForall (recVal.type.instantiateLevelParams recVal.levelParams recLevels)
    (ps.push belowMotive)
  let mut minors := #[]
  for s in shapes do
    let .forallE _ mt b _ := recType | throwError "unexpected recursor type"
    let minor ← forallBoundedTelescope mt s.numBinders fun bs _ => do
      let δ := bs.extract 0 s.numData
      let ihs := bs.extract s.numData (s.numData + s.ihFields.size)
      let mut entries := #[]
      for (j, ih) in s.ihFields.zip ihs do
        let e ← forallTelescopeReducing (← inferType δ[j]!) fun as body => do
          let body ← whnf body
          let ixsJ := body.getAppArgs.extract np body.getAppNumArgs
          let m := (mkAppN motive (ixsJ.push (mkAppN δ[j]! as))).headBeta
          mkForallFVars as (← mkProdType m (mkAppN ih as))
        entries := entries.push e
      let mut chain := mkConst ``PUnit [w']
      for e in entries.reverse do
        chain := mkApp2 (mkConst ``Prod [← typeLevel e, w']) e chain
      mkLambdaFVars bs chain
    minors := minors.push minor
    recType := b.instantiate1 minor
  let bf ← forallBoundedTelescope indTy indVal.numIndices fun ixs' _ =>
    withLocalDeclD `x (mkAppN T ixs') fun y' => do
      mkLambdaFVars (ixs'.push y')
        (mkAppN (mkConst recVal.name recLevels) (ps ++ #[belowMotive] ++ minors ++ ixs' ++ #[y']))
  return (bf, w')

/--
The unifier for the index equations `t ≡ u` (proofs `e`) of a case, in the style of [CAgda]
Sect. 4.3.1 / proof-relevant unification: deletion (`t` and `u` definitionally equal), solution
(a variable is replaced, the case is transported along the path), injectivity and conflict (by
`noConfusion`). Equations that cannot be solved are dropped (they stay unused hypotheses).
Returns a term of type `E.bodyTy st.ρ`.
-/
partial def solveEqs (E : EqCtx) (eqs : List (Expr × Expr × Expr)) (st : SolveState) : M Expr := do
  match eqs with
  | [] => E.cont st
  | (t0, u0, e) :: rest =>
    let st1 := { st with dead := st.dead.push e.fvarId! }
    let t ← instantiateMVars t0
    let u ← instantiateMVars u0
    if ← withNewMCtxDepth (isDefEq t u) then
      return ← solveEqs E rest st1
    let dead := E.dead ++ st1.dead
    -- solution
    for (x, val, fromStart) in [(u, t, true), (t, u, false)] do
      let x ← whnfR x
      unless x.isFVar do continue
      let xd ← x.fvarId!.getDecl
      if xd.isLet || xd.isAuxDecl || dead.contains x.fvarId! then continue
      if val.containsFVar x.fvarId! then continue
      let some deps ← dependentsOf x dead | continue
      if deps.any (val.containsFVar ·.fvarId!) then continue
      return ← solveVar E rest st1 e x val fromStart deps
    -- constructors
    let some (ct, ft) ← asCtorApp? t | return ← solveEqs E rest st1
    let some (cu, fu) ← asCtorApp? u | return ← solveEqs E rest st1
    unless hasNoConfusionCubical (← getEnv) ct.induct do
      if ct.name != cu.name then
        return ← solveEqs E rest { st1 with notes := st1.notes.push (hitClashMsg ct.induct ct.name cu.name) }
      return ← solveEqs E rest st1
    let Pty := E.bodyTy st.ρ
    let lP ← typeLevel Pty
    let tType ← whnf (← inferType t0)
    let .const _ us := tType.getAppFn | return ← solveEqs E rest st1
    let indVal ← getConstInfoInduct ct.induct
    let ps := tType.getAppArgs.extract 0 indVal.numParams
    let ixs := tType.getAppArgs.extract indVal.numParams tType.getAppNumArgs
    let nc := mkAppN (mkConst (mkNoConfusionNameCubical ct.induct) (lP :: us)) (ps ++ #[Pty] ++ ixs ++ #[t0, u0, e])
    if ct.name != cu.name then
      -- conflict
      return ← applyUnitIfLifted nc
    -- injectivity
    let cty ← instantiateForall (ct.type.instantiateLevelParams ct.levelParams us) ps
    withFieldPaths cty ft fu fun hs infos => do
      let mut newEqs := #[]
      let mut st2 := st1
      for (h, fp) in hs.zip infos do
        if fp.homogeneous then newEqs := newEqs.push (fp.lhs, fp.rhs, h)
        else st2 := { st2 with dead := st2.dead.push h.fvarId! }
      let d ← solveEqs E (newEqs.toList ++ rest) st2
      applyUnitIfLifted (mkApp nc (← mkLambdaFVars hs d))

/--
Solution `x := val` of the equation `e` (`e : val ≡ x` if `fromStart`, else `e : x ≡ val`): the
variables `deps` depending on `x` are re-introduced, and unless the result uses neither them nor
`x`, it is transported along `e`.
-/
partial def solveVar (E : EqCtx) (rest : List (Expr × Expr × Expr)) (st : SolveState) (e x val : Expr)
    (fromStart : Bool) (deps : Array Expr) : M Expr := do
  let B := E.bodyTy st.ρ
  let R ← mkForallFVars deps B
  let lR ← typeLevel R
  let xd ← x.fvarId!.getDecl
  introDeps deps #[(x, val)] fun deps' => do
    let ρ1 := #[(x, val)] ++ deps.zip deps'
    let rest' := rest.map fun (a, b, h) => (applyRho ρ1 a, applyRho ρ1 b, applyRho ρ1 h)
    let renames := if xd.userName.hasMacroScopes then st.renames else st.renames.push (xd.userName, val)
    let st' := { st with ρ := st.ρ ++ ρ1, dead := st.dead ++ #[x.fvarId!] ++ deps.map (·.fvarId!), renames }
    let d ← instantiateMVars (← solveEqs E rest' st')
    let unused := !deps'.any (d.containsFVar ·.fvarId!) && !d.containsFVar x.fvarId!
    if unused && !B.containsFVar x.fvarId! && !deps.any (B.containsFVar ·.fvarId!) then
      -- no transport needed: the function computes on constructors
      return d
    let dLam ← mkLambdaFVars deps' d
    let line ← withLocalDeclD `i mkI fun i => do
      mkLambdaFVars #[i] (R.replaceFVar x (← mkPathAppOf e i))
    let (r, s) := if fromStart then (mkI0, mkI1) else (mkI1, mkI0)
    return mkAppN (mkApp4 (mkConst coeName [lR]) line r s dLam) deps

end

/-! ## Elaboration -/

/-- Marks a `match` compiled with structural recursion; the value is the definition's arity. -/
def recMatchKey : Name := `cubicalRecursiveMatch

private def isRecMatchMData : Expr → Bool
  | .mdata d _ => (d.find recMatchKey).isSome
  | _ => false

set_option compiler.ignoreBorrowAnnotation true in
/--
Implementation of `Lean.Elab.cubicalCheckPreDefValue`: a `match` compiled with structural recursion
of `f` must be the body of `f` (its inductive hypotheses stand for `f`, not for the `match`).
-/
@[export lean_cubical_check_pre_def_value]
def checkPreDefValueImpl (value : Expr) : MetaM Unit := do
  let rec strip (e : Expr) (n : Nat) : Nat × Expr :=
    match e with
    | .lam _ _ b _ => strip b (n + 1)
    | _ => (n, e)
  let (_, body) := strip value 0
  let inner := match body with
    | .mdata d b => if (d.find recMatchKey).isSome then b else body
    | _ => body
  if (inner.find? isRecMatchMData).isSome then
    throwError "structural recursion in cubical mode: the recursive `match` must be the whole body \
      of the definition (use equations `| pat => rhs` or `:= match x with …`)"

/-- Whether some identifier in `stx` may refer to `n`. -/
partial def mentionsName (n : Name) (stx : Syntax) : Bool :=
  match stx with
  | .ident _ _ id _ =>
    let id := id.eraseMacroScopes
    let n := n.eraseMacroScopes
    id == n || (id.components.getLast? == n.components.getLast?)
  | .node _ _ args => args.any (mentionsName n)
  | _ => false

/--
If the `match` is in the position of the body of a definition `f` (the local context consists of
`f`'s auxiliary declaration followed by `f`'s arguments, and the expected type is `f`'s result
type), returns `f` and its arguments.
-/
def findRecFn? (expectedType : Expr) : MetaM (Option (Expr × Array Expr)) := do
  let lctx ← getLCtx
  let decls := lctx.decls.toArray.filterMap id
  let mut i? := none
  for h : j in [0:decls.size] do
    if decls[j].isAuxDecl then i? := some j
  let some i := i? | return none
  let fnDecl := decls[i]!
  let rest := decls.extract (i + 1) decls.size
  withNewMCtxDepth do
    let mut type := fnDecl.type
    let mut args := #[]
    for d in rest do
      if d.isLet || d.isImplementationDetail then return none
      type ← whnf type
      let .forallE _ dom b _ := type | return none
      unless ← isDefEq dom d.type do return none
      args := args.push d.toExpr
      type := b.instantiate1 d.toExpr
    unless ← isDefEq type expectedType do return none
    return some (fnDecl.toExpr, args)

partial def withDiscrs (ds : Array Expr) (goal : Expr) (k : Array Expr → Expr → TermElabM Expr)
    (i : Nat := 0) (xs : Array Expr := #[]) (newXs newDs : Array Expr := #[]) : TermElabM Expr := do
  if h : i < ds.size then
    let d := ds[i]
    let isVar ← if d.isFVar then pure !(← d.fvarId!.getDecl).isLet else pure false
    if isVar && !xs.contains d then
      withDiscrs ds goal k (i + 1) (xs.push d) newXs newDs
    else
      let goal' ← kabstract goal d
      withLocalDeclD (← mkFreshUserName `x) (← inferType d) fun x =>
        withDiscrs ds (goal'.instantiate1 x) k (i + 1) (xs.push x) (newXs.push x) (newDs.push d)
  else
    let e ← k xs goal
    return (mkAppN (← mkLambdaFVars newXs e) newDs).headBeta

def elabCubicalMatchCore (discrs : Array Syntax) (alts : Array Syntax) (expectedType : Expr) :
    TermElabM Expr := do
  let mut clauses := #[]
  for alt in alts do
    for pats in alt[1].getSepArgs do
      -- `clear% x✝` (inserted by the equation compiler) is pointless here: the discriminants
      -- are refined by the splits, and pattern variables may rename them
      let mut rhs := alt[3]
      while rhs.isOfKind ``Parser.Term.clear do rhs := rhs[3]
      clauses := clauses.push { idx := clauses.size, ref := alt, pats := pats.getSepArgs, rhs : MatchClause }
  let ds ← discrs.mapM fun d => elabTerm d none
  synthesizeSyntheticMVarsNoPostponing
  let ds ← ds.mapM instantiateMVars
  let recFn? ← findRecFn? expectedType
  withDiscrs ds expectedType fun xs goal => do
    let used ← IO.mkRef #[]
    let P0 : Problem := { lhs := xs, goal, pos := xs.mapIdx fun i x => (x.fvarId!, #[(`col, i)]) }
    let run (rec? : Option RecInfo) : TermElabM Expr := do
      used.set #[]
      let P := match rec? with
        | some r => { P0 with rec?, subst := r.args.map fun a => (a, a) }
        | none => P0
      let e ← (compile P).run { clauses, used, splits := ← IO.mkRef 0 }
      let usedIdxs ← used.get
      for cl in clauses do
        unless usedIdxs.contains cl.idx do
          throwErrorAt cl.ref "redundant alternative"
      instantiateMVars e
    if let some (fn, args) := recFn? then
      let fnName := (← fn.fvarId!.getDecl).userName
      if alts.any (mentionsName fnName ·[3]) then
        let s ← saveState
        let mut errs : Array Exception := #[]
        -- primitive recursion (straight to `T.rec`) first, then course-of-values recursion
        for cov in [false, true] do
          for h : k in [0:args.size] do
            unless xs.contains args[k] do continue
            unless (← inductiveOf? (← inferType args[k])).isSome do continue
            try
              let e ← run (some { fn, args, pos := k, cov })
              return mkMData (KVMap.empty.insert recMatchKey (DataValue.ofNat args.size)) e
            catch ex =>
              if isRecErr ex then
                if cov then errs := errs.push ex
                s.restore
              else throw ex
        let e ← run none
        if e.containsFVar fn.fvarId! then
          if let some ex := errs[0]? then throw ex
          throwError "structural recursion: no argument to recurse on (the recursive argument must be \
            one of the matched variables)"
        return e
    run none

@[builtin_term_elab Parser.Term.«match»] def elabMatchCubical : TermElab := fun stx expectedType? => do
  unless (← getEnv).isCubical do throwUnsupportedSyntax
  unless stx[1].isNone && stx[2].isNone do
    throwError "cubical `match`: `(generalizing := …)` and `(motive := …)` are not supported"
  tryPostponeIfNoneOrMVar expectedType?
  let expectedType ← match expectedType? with
    | some e => instantiateMVars e
    | none => pure (mkSort Level.one)  -- placeholder, replaced below
  -- unknown result type: a non-dependent `Type ?u`
  let expectedType ← if expectedType?.isNone || expectedType.getAppFn.isMVar then
      mkFreshExprMVar (mkSort (mkLevelSucc (← mkFreshLevelMVar)))
    else pure expectedType
  let discrs ← stx[3].getSepArgs.mapM fun d => do
    unless d[0].isNone do throwErrorAt d "cubical `match`: `h : e` discriminants are not supported"
    pure d[1]
  withoutErrToSorry <| elabCubicalMatchCore discrs stx[5][0].getArgs expectedType

@[builtin_term_elab Parser.Term.«nomatch»] def elabNoMatchCubical : TermElab := fun stx expectedType? => do
  unless (← getEnv).isCubical do throwUnsupportedSyntax
  tryPostponeIfNoneOrMVar expectedType?
  let some expectedType := expectedType?
    | throwError "cubical `nomatch`: the expected type must be known"
  let expectedType ← instantiateMVars expectedType
  withoutErrToSorry <| elabCubicalMatchCore stx[1].getSepArgs #[] expectedType

end Lean.Elab.Cubical.Match
