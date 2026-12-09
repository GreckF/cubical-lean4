/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.Cubical.Basic
import Lean.AddDecl
import Lean.AuxRecursor
import Lean.ReducibilityAttrs
import Lean.Meta.Transform

/-!
# Eliminators for cubical pattern matching

Helpers for compiling pattern matching to recursors in cubical mode (`doc/cubical/DESIGN.md`,
Sect. 7):

* the *shape* of the minor premises of a recursor (fields, inductive hypotheses, dimensions);
* *index patterns*: the indices of a scrutinee's type, as constructor patterns over variables and
  other terms, and the type-level case analysis `IxCase` on them used in motives (definitional
  unification of indices: injectivity and conflict are computed by the motive; the other terms are
  related to the constructor's indices by paths);
* `T.casesOn` for higher inductive types, derived from `T.rec`.
-/

public section

namespace Lean.Meta.Match.Cubical
open Lean.Meta.Cubical

/-- Whether `ctorName` is a path constructor (the kernel installs `ctorName.boundary`). -/
def isPathCtor (env : Environment) (ctorName : Name) : Bool :=
  env.contains (ctorName.str "boundary")

/-- The minor premise of a recursor for a constructor: `(δ) → (ihs) → (dims) → …`. -/
structure MinorShape where
  ctor : Name
  /-- Number of fields of the constructor, including its dimensions. -/
  numFields : Nat
  numDims : Nat
  /-- For each inductive hypothesis, the index of its field (in `δ`). -/
  ihFields : Array Nat
  isPath : Bool
  deriving Inhabited

def MinorShape.numData (s : MinorShape) : Nat := s.numFields - s.numDims
def MinorShape.numBinders (s : MinorShape) : Nat := s.numFields + s.ihFields.size

/-- Whether `type` (a field type, under its telescope) is recursive in one of the inductives `all`. -/
private def isRecursiveFieldType (all : List Name) (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ b => do
    let b ← whnf b
    let isInd (e : Expr) : Bool := match e.getAppFn with
      | .const n _ => all.contains n
      | _ => false
    if isInd b then return true
    if b.isAppOfArity PathPName 3 then
      let A := b.getArg! 0
      if let .lam _ _ body _ := A then
        return isInd body
    return false

/-- Number of trailing interval binders of a path constructor's type (`0` for point constructors). -/
def ctorNumDims (ctorVal : ConstructorVal) : MetaM Nat := do
  unless isPathCtor (← getEnv) ctorVal.name do return 0
  forallTelescope ctorVal.type fun xs _ => do
    let mut n := 0
    for x in xs.reverse do
      if (← inferType x).isConstOf IName then n := n + 1 else break
    return n

/-- The shapes of the minor premises of `indName.rec`, in constructor order. -/
def getMinorShapes (indName : Name) : MetaM (Array MinorShape) := do
  let indVal ← getConstInfoInduct indName
  indVal.ctors.toArray.mapM fun c => do
    let ctorVal ← getConstInfoCtor c
    let nd ← ctorNumDims ctorVal
    forallTelescope ctorVal.type fun xs _ => do
      let fields := xs[indVal.numParams...(xs.size - nd)]
      let mut ihFields := #[]
      for h : j in [0:fields.size] do
        if ← isRecursiveFieldType indVal.all (← inferType fields[j]) then
          ihFields := ihFields.push j
      return { ctor := c, numFields := ctorVal.numFields, numDims := nd, ihFields,
               isPath := isPathCtor (← getEnv) c }

/-! ## Index patterns -/

/--
An index of a scrutinee's type, viewed as a constructor pattern over variables. `term t` is a
subterm that is neither a pattern variable nor a constructor application (of a type whose
constructors the motive can analyse): it is related to the constructor's index by an equation (a
path) instead.
-/
inductive IxPat where
  | var (x : Expr)
  | ctor (name : Name) (fields : Array IxPat)
  | term (t : Expr)
  deriving Inhabited

partial def IxPat.vars : IxPat → Array Expr
  | .var x => #[x]
  | .ctor _ fs => fs.foldl (fun acc f => acc ++ f.vars) #[]
  | .term _ => #[]

partial def IxPat.terms : IxPat → Array Expr
  | .var _ => #[]
  | .ctor _ fs => fs.foldl (fun acc f => acc ++ f.terms) #[]
  | .term t => #[t]

/-- Turns the repeated occurrences of variables into `term`s (non-linear patterns). -/
partial def IxPat.linearize (seen : Array Expr) : IxPat → IxPat × Array Expr
  | .var x => if seen.contains x then (.term x, seen) else (.var x, seen.push x)
  | .ctor c fs => Id.run do
    let mut seen := seen
    let mut fs' := #[]
    for f in fs do
      let (f', s') := f.linearize seen
      fs' := fs'.push f'
      seen := s'
    return (.ctor c fs', seen)
  | .term t => (.term t, seen)

/-- `e` as a constructor application; natural number literals become `Nat.zero`/`Nat.succ`. -/
def asCtorApp? (e : Expr) : MetaM (Option (ConstructorVal × Array Expr)) := do
  let e ← whnf e
  if let .lit (.natVal n) := e then
    if n == 0 then
      return some (← getConstInfoCtor ``Nat.zero, #[])
    else
      return some (← getConstInfoCtor ``Nat.succ, #[mkRawNatLit (n - 1)])
  let .const c _ := e.getAppFn | return none
  let some (.ctorInfo ctorVal) := (← getEnv).find? c | return none
  let args := e.getAppArgs
  unless args.size == ctorVal.numParams + ctorVal.numFields do return none
  return some (ctorVal, args[ctorVal.numParams...*].toArray)

/--
Whether the motive can analyse indices of the inductive type `indName` by cases (`IxCase`): no
indices and no path constructors.
-/
def isIxCaseType (indName : Name) : MetaM Bool := do
  let indVal ← getConstInfoInduct indName
  unless indVal.numIndices == 0 do return false
  return !indVal.ctors.any (isPathCtor (← getEnv))

/--
Views an index as a pattern. `isVar x` decides which free variables may become pattern variables;
other subterms become `term`s.
-/
partial def toIxPat (isVar : Expr → MetaM Bool) (e : Expr) : MetaM IxPat := do
  let e ← instantiateMVars e
  if e.isFVar then
    if ← isVar e then return .var e
  let some (ctorVal, fields) ← asCtorApp? e | return .term e
  unless ← isIxCaseType ctorVal.induct do return .term e
  return .ctor ctorVal.name (← fields.mapM (toIxPat isVar))

inductive IxUnify where
  /-- Values of the pattern variables, and equations `(t, s)` (`t` from a `term` pattern). -/
  | ok (bindings : Array (Expr × Expr)) (eqs : Array (Expr × Expr))
  | conflict
  | stuck (pat : IxPat) (t : Expr)

/-- Matches the index `t` of a constructor against an index pattern. -/
partial def unifyIx (pat : IxPat) (t : Expr) : MetaM IxUnify := do
  match pat with
  | .var x => return .ok #[(x, t)] #[]
  | .term u => return .ok #[] #[(u, t)]
  | .ctor c fs =>
    let some (ctorVal, fields) ← asCtorApp? t | return .stuck pat t
    if ctorVal.name != c then return .conflict
    let mut bs := #[]
    let mut es := #[]
    for h : j in [0:fs.size] do
      match ← unifyIx fs[j] fields[j]! with
      | .ok b e => bs := bs ++ b; es := es ++ e
      | r => return r
    return .ok bs es

/-- Unifies the indices of a constructor with the index patterns of the scrutinee. -/
def unifyIxs (pats : Array IxPat) (ts : Array Expr) : MetaM IxUnify := do
  let mut bs := #[]
  let mut es := #[]
  for h : k in [0:pats.size] do
    match ← unifyIx pats[k] ts[k]! with
    | .ok b e => bs := bs ++ b; es := es ++ e
    | r => return r
  return .ok bs es

/--
`IxCase w ix pat k`: the type (in `Type w`) obtained by case analysis on `ix` following `pat`, with
`PUnit` for the constructors that do not match. `k` receives the bindings of the pattern variables
and the equations `(t, ixᵢ)` of the `term` patterns, in the order of `IxPat.terms`.
-/
partial def mkIxCase (w : Level) (ix : Expr) (pat : IxPat)
    (k : Array (Expr × Expr) → Array (Expr × Expr) → MetaM Expr) : MetaM Expr := do
  match pat with
  | .var x => k #[(x, ix)] #[]
  | .term t => k #[] #[(t, ix)]
  | .ctor c fs =>
    let ctorVal ← getConstInfoCtor c
    let indVal ← getConstInfoInduct ctorVal.induct
    let ixType ← whnf (← inferType ix)
    let .const _ us := ixType.getAppFn | throwError "unexpected index type{indentExpr ixType}"
    let ps := ixType.getAppArgs
    let recVal ← getConstInfoRec (mkRecName indVal.name)
    let shapes ← getMinorShapes indVal.name
    let tw := mkSort (mkLevelSucc w)
    let motive ← withLocalDeclD `t ixType fun t => mkLambdaFVars #[t] tw
    let mut recType ← instantiateForall recVal.type (ps.push motive)
    let mut minors := #[]
    for s in shapes do
      let .forallE _ mt b _ := recType | throwError "unexpected recursor type"
      let minor ← forallBoundedTelescope mt s.numBinders fun xs _ => do
        if s.ctor == c then
          let fields := xs[*...s.numFields].toArray
          let rec go (j : Nat) (acc eqs : Array (Expr × Expr)) : MetaM Expr := do
            if h : j < fs.size then
              mkIxCase w fields[j]! fs[j] fun b e => go (j + 1) (acc ++ b) (eqs ++ e)
            else
              k acc eqs
          mkLambdaFVars xs (← go 0 #[] #[])
        else
          mkLambdaFVars xs (mkConst ``PUnit [w])
      minors := minors.push minor
      recType := b.instantiate1 minor
    return mkAppN (mkConst recVal.name (mkLevelSucc w :: us)) (ps ++ #[motive] ++ minors ++ #[ix])

/-! ## `casesOn` for higher inductive types -/

/--
Defines `T.casesOn` for a higher inductive type from `T.rec`: the minor premise of a path
constructor is `(δ) → (dims) → Sub (motive ix (c δ dims)) φ u`, where `u` refers to the earlier
minor premises of `casesOn`. Not defined if a boundary mentions an inductive hypothesis (e.g.
truncations): its value at a recursive argument is not expressible without recursion.
Returns whether `casesOn` was defined.
-/
def mkCasesOnHIT (indName : Name) : MetaM Bool := do
  let recVal ← getConstInfoRec (mkRecName indName)
  unless recVal.numMotives == 1 do return false
  let shapes ← getMinorShapes indName
  let np := recVal.numParams
  let nm := recVal.numMinors
  let r? ← forallTelescope recVal.type fun xs _ => do
    let ps := xs[*...np].toArray
    let motive := xs[np]!
    let recMinors := xs[(np + 1)...(np + 1 + nm)].toArray
    let ixs := xs[(np + 1 + nm)...(np + 1 + nm + recVal.numIndices)].toArray
    let major := xs[np + 1 + nm + recVal.numIndices]!
    let rec go (k : Nat) (newMinors adapters : Array Expr) : MetaM (Option (Expr × Expr)) := do
      if h : k < shapes.size then
        let s := shapes[k]
        let mt ← Core.betaReduce ((← inferType recMinors[k]!).replaceFVars recMinors[*...k] adapters)
        forallBoundedTelescope mt s.numBinders fun bs body => do
          let δ := bs[*...s.numData].toArray
          let ihs := bs[s.numData...(s.numData + s.ihFields.size)].toArray
          let dims := bs[(s.numData + s.ihFields.size)...*].toArray
          let newType ← mkForallFVars (δ ++ dims) body
          if ihs.any (newType.containsFVar ·.fvarId!) then return none
          let cname := s.ctor.replacePrefix indName .anonymous
          withLocalDeclD cname newType fun m => do
            let adapter ← mkLambdaFVars bs (mkAppN m (δ ++ dims))
            -- `bs` are not in the result: the remaining minor types do not mention them
            go (k + 1) (newMinors.push m) (adapters.push adapter)
      else
        let e := mkAppN (mkConst recVal.name (recVal.levelParams.map mkLevelParam))
          (ps ++ #[motive] ++ adapters ++ ixs ++ #[major])
        let vs := ps ++ #[motive] ++ ixs ++ #[major] ++ newMinors
        return some (← mkForallFVars vs (← inferType e), ← mkLambdaFVars vs e)
    go 0 #[] #[]
  let some (type, value) := r? | return false
  -- binder infos as for ordinary `casesOn`: parameters, motive and indices implicit
  let nImplicit := np + 1 + recVal.numIndices
  let rec setBi (n : Nat) (e : Expr) : Expr :=
    match n, e with
    | n + 1, .forallE x d b _ => .forallE x d (setBi n b) .implicit
    | n + 1, .lam x d b _ => .lam x d (setBi n b) .implicit
    | _, e => e
  let name := mkCasesOnName indName
  let decl ← mkDefinitionValInferringUnsafe name recVal.levelParams (setBi nImplicit type)
    (setBi nImplicit value) .abbrev
  addDecl (.defnDecl decl)
  setReducibleAttribute name
  modifyEnv fun env => markAuxRecursor env name
  modifyEnv fun env => addProtected env name
  return true

end Lean.Meta.Match.Cubical
