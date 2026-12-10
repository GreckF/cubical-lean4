/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.Cubical.Basic
import Lean.ProjFns
import Lean.Meta.ExprDefEq

/-!
# Cubical definitional equality in `Meta`

Rules of DESIGN Sect. 2.3/2.4 that are not reductions:

* comparison of functions out of `IsOne φ` (partial elements) is done once per clause of `φ`,
  substituting the clause's solution into both sides (restriction by substitution);
* cofibrations are compared up to mutual entailment;
* any two terms of type `IsOne φ` are equal;
* eta for `Sub` (`x ≡ inS (outS x)`) and `PathP` (`p ≡ PathP.lam (fun i => PathP.app p i)`);
* eta for `Glue` (`x ≡ glue (fun _ => x) (inS (unglue x))`) and for formal compositions in the universe
  (`x ≡ box (fun _ => x) (inS (cap x))`), DESIGN 5.2;
* restriction by the `IsOne φ` hypotheses of the local context: the kernel checks the body of a
  function out of `IsOne φ` under the restriction `φ`, so the elaborator compares terms under it too
  (e.g. the body of a partial element against its expected type).
-/

public section

namespace Lean.Meta.Cubical

/-- `IsOne φ` binder domain of a lambda, if any. -/
private def isOneDomain? (d : Expr) : MetaM (Option Expr) := do
  let d ← whnfR d
  if d.isAppOfArity IsOneName 1 then return some d.appArg! else return none

/-- Applies a clause to `e`: substitutes its solved interval variables and replaces its atoms by `F.top`. -/
def restrictTo (c : Clause) (e : Expr) : Expr :=
  let e := c.apply e
  if c.atoms.isEmpty then e else
  let atoms := c.atoms.map c.apply
  e.replace fun t => if atoms.contains t then some mkFTop else none

/--
Compares `a` and `b` (which may mention `o : IsOne φ`) under the restriction `φ`.
-/
def isDefEqUnder (φ : Expr) (a b : Expr) : MetaM Bool := do
  -- Equality without restriction implies equality under it, and may assign metavariables.
  if ← commitWhen (Meta.isExprDefEqAux a b) then return true
  let some d ← toDNF φ | return false
  for c in d do
    if c.isTrivial then
      -- The comparison above was already the restricted one.
      return false
    -- Metavariables are not assigned under a restriction: a solution found here would only be
    -- valid on the face `c`.
    unless ← withNewMCtxDepth (isDefEq (restrictTo c a) (restrictTo c b)) do
      return false
  return true

/-- `t` and `s`, at least one a lambda out of `IsOne φ`. -/
private def isDefEqPartial? (t s : Expr) : MetaM LBool := do
  let (lam, other, swapped) :=
    if t.isLambda then (t, s, false) else (s, t, true)
  let .lam n d _ bi := lam | return .undef
  if other.getAppFn.isMVar then return .undef
  let some φ ← isOneDomain? d | return .undef
  if let .lam _ d' _ _ := other then
    unless ← Meta.isExprDefEqAux d d' do return .false
  withLocalDecl n bi d fun o => do
    let a := (mkApp lam o).headBeta
    let b := (mkApp other o).headBeta
    let (a, b) := if swapped then (b, a) else (a, b)
    toLBoolM <| isDefEqUnder φ a b

/-- Two function types out of `IsOne φ` (e.g. `PartialP φ A`): the codomains are compared under the
restriction `φ` (DESIGN 2.3). -/
private def isDefEqPartialType? (t s : Expr) : MetaM LBool := do
  let t ← whnf t
  let s ← whnf s
  let .forallE n d b bi := t | return .undef
  let .forallE _ d' b' _ := s | return .undef
  let some φ ← isOneDomain? d | return .undef
  unless ← Meta.isExprDefEqAux d d' do return .false
  withLocalDecl n bi d fun o =>
    toLBoolM <| isDefEqUnder φ (b.instantiate1 o) (b'.instantiate1 o)

/-- Cofibrations up to mutual entailment. -/
private def isDefEqCofib? (t s : Expr) : MetaM LBool := do
  let t ← instantiateMVars t
  let s ← instantiateMVars s
  if t.hasExprMVar || s.hasExprMVar then return .undef
  match ← cofibEquiv t s with
  | some b => return Bool.toLBool b
  | none => return .undef

private def isIsOneType (type : Expr) : MetaM Bool := do
  return (← whnfR type).isAppOfArity IsOneName 1

/-- Any two terms of type `IsOne φ` are equal (provided their types are). -/
private def isDefEqIsOne? (t s : Expr) : MetaM LBool := do
  let tType ← inferType t
  unless ← isIsOneType tType do return .undef
  let sType ← inferType s
  unless ← isIsOneType sType do return .undef
  -- Unifying the types may assign metavariables. Under a restriction (substitution) the declared
  -- types of `IsOne` hypotheses can be stale, so the proofs are equal even if the types differ.
  discard <| commitWhen (Meta.isExprDefEqAux tType sType)
  return .true

private def isProofHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => isIsOneProofHeadName n
  | _ => false

private def isPartialTypeHead (e : Expr) : Bool :=
  match e with
  | .forallE _ d _ _ => d.isAppOfArity IsOneName 1
  | _ => e.isAppOf PartialPName || e.isAppOf PartialName

private def isCofibHead (e : Expr) : Bool :=
  match e.getAppFn with
  | .const n _ => isCofibHeadName n
  | _ => false

/-- `inS a =?= x` becomes `a =?= outS x`. -/
private def isDefEqSubEta? (t s : Expr) : MetaM LBool := do
  let (t, s) := if t.isAppOfArity inSName 3 then (t, s) else (s, t)
  unless t.isAppOfArity inSName 3 do return .undef
  if s.isAppOfArity inSName 3 || s.getAppFn.isMVar then return .undef
  let .const _ us := t.getAppFn | return .undef
  let args := t.getAppArgs
  let a := args[2]!
  let u := mkLambda `o .default (mkIsOne args[1]!) a
  toLBoolM <| Meta.isExprDefEqAux a (mkOutS (us.headD Level.zero) args[0]! args[1]! u s)

/-- `PathP.lam f =?= p` becomes `f =?= fun i => PathP.app p i`. -/
private def isDefEqPathEta? (t s : Expr) : MetaM LBool := do
  let (t, s) := if t.isAppOfArity PathPLamName 2 then (t, s) else (s, t)
  unless t.isAppOfArity PathPLamName 2 do return .undef
  if s.isAppOfArity PathPLamName 2 || s.getAppFn.isMVar then return .undef
  let .const _ us := t.getAppFn | return .undef
  let A := t.appFn!.appArg!
  let f := t.appArg!
  let a := (mkApp f mkI0).headBeta
  let b := (mkApp f mkI1).headBeta
  let g := mkLambda `i .default mkI (mkPathPApp (us.headD Level.zero) A a b s (mkBVar 0))
  toLBoolM <| Meta.isExprDefEqAux f g

/--
A type metavariable `?m : Sort ?u` (e.g. an omitted binder type) about to be unified with a type in
`SSet` (e.g. `I`) is retyped to `SSet`, so that the assignment type-checks.
-/
private def retypeSortMVar (t s : Expr) : MetaM Unit := do
  let .mvar mvarId := t | return
  if s.isMVar then return
  if (← mvarId.isAssigned) || !(← mvarId.isAssignable) then return
  let .sort _ ← whnfR (← instantiateMVars (← mvarId.getDecl).type) | return
  let some sTy ← observing? (do whnfR (← inferType s)) | return
  if sTy.isConstOf SSetName || sTy.isAppOf SSetName then
    mvarId.setType sTy

/-- `n` was installed by `init_cubical_glue` (an axiom: users cannot add axioms). -/
private def isGluePrim (n : Name) : MetaM Bool := do
  unless isGluePrimName n do return false
  return (← getEnv).find? n |>.any (·.isAxiom)

/-- `t` is `glue t' a` (6 arguments) or `box b a` (7 arguments). -/
private def isGlueIntro (t : Expr) : MetaM Bool := do
  let .const n _ := t.getAppFn | return false
  if n == glueName then return t.getAppNumArgs == 6 && (← isGluePrim n)
  if n == boxName then return t.getAppNumArgs == 7 && (← isGluePrim n)
  return false

/--
Eta for `Glue` and formal compositions (DESIGN 5.2): `glue p a ≡ s` iff `unglue (glue p a) ≡ unglue s`
and `p 1 ≡ s` under `φ` (resp. `cap`, `box`).
-/
private def isDefEqGlueEta? (t s : Expr) : MetaM LBool := do
  let (t, s) ← if ← isGlueIntro t then pure (t, s) else pure (s, t)
  unless ← isGlueIntro t do return .undef
  -- unification assigns metavariables; eta would hide them behind `unglue`/`cap`
  if s.getAppFn.isMVar then return .undef
  let .const n us := t.getAppFn | return .undef
  let u := us.headD Level.zero
  let args := t.getAppArgs
  if s.getAppFn.isConstOf n && s.getAppNumArgs == args.size then
    let sargs := s.getAppArgs
    if ← commitWhen ((List.range args.size).allM fun k => Meta.isExprDefEqAux args[k]! sargs[k]!) then
      return .true
  let (φ, p, elim) :=
    if n == glueName then
      (args[1]!, args[4]!, fun x => mkUnglue u args[0]! args[1]! args[2]! args[3]! x)
    else
      (args[2]!, args[5]!, fun x => mkCap u args[0]! args[1]! args[2]! args[3]! args[4]! x)
  -- an introduction that reduces (`φ = ⊤`, or `r = s` for `box`) is left to `whnf`
  let some d ← toDNF φ | return .undef
  if d.isTop then return .undef
  if n == boxName && intervalEq (← whnfInterval args[0]!) (← whnfInterval args[1]!) then return .undef
  unless ← Meta.isExprDefEqAux (elim t) (elim s) do return .false
  let pt := (mkApp p mkIsOneOne).headBeta
  for c in d do
    unless ← withNewMCtxDepth (Meta.isExprDefEqAux (restrictTo c pt) (restrictTo c s)) do
      return .false
  return .true

/--
Comparison under the conjunction of the `IsOne φ` hypotheses of the local context that mention a free
variable of `t` or `s`, by substitution. Applies only if the substitution changes `t` or `s`, so it does
not fire again on the substituted terms. With a single clause the substitution is exactly the
restriction (metavariables may be assigned); with several clauses, only terms without metavariables are
compared, clause by clause.
-/
private def isDefEqAmbient? (t s : Expr) : MetaM LBool := do
  if !t.hasFVar && !s.hasFVar then return .undef
  let mut φs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    -- cheap test first: binder types are often metavariables assigned to `IsOne φ`
    unless d.type.isAppOfArity IsOneName 1 || d.type.isMVar do continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity IsOneName 1 do continue
    let φ := ty.appArg!
    if φ.hasMVar then continue
    if φ.hasAnyFVar (fun v => t.containsFVar v || s.containsFVar v) then
      φs := φs.push φ
  if φs.isEmpty then return .undef
  let some d ← toDNF (φs.foldl (init := mkFTop) mkFAnd) | return .undef
  if d.isTop then return .undef
  if d.isBot then return .true
  let restricted := d.map fun c => (restrictTo c t, restrictTo c s)
  -- A clause that changes neither side needs `t ≡ s` itself: that is the unrestricted comparison.
  if restricted.any fun (t', s') => t' == t && s' == s then return .undef
  if let #[(t', s')] := restricted then
    return Bool.toLBool (← Meta.isExprDefEqAux t' s')
  let t ← instantiateMVars t
  let s ← instantiateMVars s
  if t.hasMVar || s.hasMVar then return .undef
  for (t', s') in restricted do
    unless ← Meta.isExprDefEqAux t' s' do return .false
  return .true

/--
`proj (c …) args`, a projection function applied to a constant: reduce the structure to a
constructor and take the field. Lazy delta reduction never weighs the constant behind a projection,
so against a definition it unfolds the other side first; in cubical mode that side can compute
through `coe`/`Glue`/`hcom` for a long time without reaching a normal form.
-/
private def reduceProjOfConst? (e other : Expr) : MetaM (Option Expr) := do
  let .const f _ := e.getAppFn | return none
  if other.isAppOf f then return none
  let some info ← getProjectionFnInfo? f | return none
  let args := e.getAppArgs
  let some struct := args[info.numParams]? | return none
  unless struct.getAppFn.isConst do return none
  let struct ← whnf struct
  let .const ctor _ := struct.getAppFn | return none
  unless ctor == info.ctorName do return none
  let some field := struct.getAppArgs[info.numParams + info.i]? | return none
  return some (mkAppN field (args.extract (info.numParams + 1) args.size)).headBeta

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Meta.cubicalIsDefEq?`. -/
@[export lean_cubical_meta_is_def_eq]
def isDefEqImpl (t s : Expr) : MetaM LBool := do
  if t == s then return .undef
  retypeSortMVar t s
  retypeSortMVar s t
  if let some t' ← unfoldCtorFVarBoundary? t then
    return Bool.toLBool (← Meta.isExprDefEqAux t' s)
  if let some s' ← unfoldCtorFVarBoundary? s then
    return Bool.toLBool (← Meta.isExprDefEqAux t s')
  if let some t' ← reduceProjOfConst? t s then
    return Bool.toLBool (← Meta.isExprDefEqAux t' s)
  if let some s' ← reduceProjOfConst? s t then
    return Bool.toLBool (← Meta.isExprDefEqAux t s')
  if t.isLambda || s.isLambda then
    let r ← isDefEqPartial? t s
    if r != .undef then return r
  if isPartialTypeHead t || isPartialTypeHead s then
    let r ← isDefEqPartialType? t s
    if r != .undef then return r
  if isCofibHead t || isCofibHead s then
    return ← isDefEqCofib? t s
  if isProofHead t || isProofHead s then
    return ← isDefEqIsOne? t s
  if t.isFVar && s.isFVar then
    return ← isDefEqIsOne? t s
  if t.isAppOf inSName || s.isAppOf inSName then
    let r ← isDefEqSubEta? t s
    if r != .undef then return r
  if t.isAppOf PathPLamName || s.isAppOf PathPLamName then
    let r ← isDefEqPathEta? t s
    if r != .undef then return r
  if t.isAppOf glueName || s.isAppOf glueName || t.isAppOf boxName || s.isAppOf boxName then
    let r ← isDefEqGlueEta? t s
    if r != .undef then return r
  isDefEqAmbient? t s

end Lean.Meta.Cubical
