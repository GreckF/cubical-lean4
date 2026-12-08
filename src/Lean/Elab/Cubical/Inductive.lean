/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Elab.Inductive
public import Lean.Meta.Cubical.Basic
import Lean.Meta.DecLevel

/-!
# The inductive command in cubical mode

Path constructors (`doc/cubical/DESIGN.md`, Sects. 4.1 and 6). A constructor whose resulting type is
`Cubical.Sub (T …) φ u` (written `T … [ φ ↦ u, … ]`) or a path type `a ≡ b` / `PathP A a b` (curried
into interval binders, the endpoints becoming the boundary) is a path constructor.

During elaboration its resulting type is represented as the redex
`(fun (_cubical_boundary : Cubical.Partial φ (T …)) => T …) u`, which reduces to `T …`, so that the
analyses of the inductive command (universe inference, parameter promotion, ...) see an ordinary
constructor. `finalizeCtorTypeImpl` turns it into the kernel format `Cubical.Sub (T …) φ u` and
replaces the references to earlier constructors (auxiliary local declarations) by the constants.

In cubical mode the auxiliary constructions are `recOn` and, for types without path constructors,
`casesOn`, with motives in `Type u` (the kernel rejects motives in `Sort u`).
-/

public section

namespace Lean.Elab.Cubical
open Meta Lean.Meta.Cubical

def boundaryBinderName : Name := `_cubical_boundary
def ctorFVarPrefix : Name := `_cubical_ctor

/-- `(fun (_cubical_boundary : Partial.{u} φ X) => X) p` -/
def mkBoundaryMarker (u : Level) (X φ p : Expr) : Expr :=
  mkApp (.lam boundaryBinderName (mkApp2 (mkConst PartialName [u]) φ X) X .default) p

/-- Recognizes `mkBoundaryMarker`; returns `(u, X, φ, p)`. -/
def boundaryMarker? (e : Expr) : Option (Level × Expr × Expr × Expr) :=
  match e with
  | .app (.lam n d X _) p =>
    if n == boundaryBinderName && d.isAppOfArity PartialName 2 then
      some (d.getAppFn.constLevels!.headD Level.zero, X, d.appFn!.appArg!, p)
    else none
  | _ => none

/--
Curries a path type `PathP A a b` into an interval binder (recursively for higher paths), collecting
the boundary faces; `k` receives the interval variables and the faces once the type is not a path
type any more.
-/
partial def curryPath (X : Expr) (faces : Array (Expr × Expr)) (ivars : Array Expr)
    (k : Array Expr → Array (Expr × Expr) → Expr → MetaM Expr) : MetaM Expr := do
  let X' ← whnf X
  if X'.isAppOfArity PathPName 3 then
    let u := X'.getAppFn.constLevels!.headD Level.zero
    let A := X'.getArg! 0
    let a := X'.getArg! 1
    let b := X'.getArg! 2
    withLocalDeclD (Name.mkSimple s!"i{ivars.size + 1}") mkI fun i => do
      let faces := faces.map fun (φ, v) => (φ, mkPathPApp u A a b v i)
      let faces := faces ++ #[(mkFEq i mkI0, a), (mkFEq i mkI1, b)]
      curryPath (mkApp A i).headBeta faces (ivars.push i) k
  else
    k ivars faces X

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalElabCtorType`. -/
@[export lean_cubical_elab_ctor_type]
def elabCtorTypeImpl (indFVar : Expr) (type : Expr) : MetaM Expr := do
  forallTelescope type fun xs body => do
    if body.isAppOfArity SubName 3 then
      let u := body.getAppFn.constLevels!.headD Level.zero
      let args := body.getAppArgs
      unless args[0]!.getAppFn == indFVar do return type
      mkForallFVars xs (mkBoundaryMarker u args[0]! args[1]! args[2]!)
    else if (← whnf body).isAppOfArity PathPName 3 then
      curryPath body #[] #[] fun ivars faces X => do
        unless (← whnf X).getAppFn == indFVar do
          throwError "the path constructor's type must be a (higher) path type in{indentExpr indFVar}, \
            but its points have type{indentExpr X}"
        let u ← getDecLevel X
        let φ := mkSystemCofib faces
        mkForallFVars (xs ++ ivars) (mkBoundaryMarker u X φ (mkSystem u X faces))
    else
      return type

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalFinalizeCtorType`. -/
@[export lean_cubical_finalize_ctor_type]
def finalizeCtorTypeImpl (levelNames : List Name) (params : Array Expr) (type : Expr) : MetaM Expr := do
  let lvls := levelNames.map mkLevelParam
  let type := type.replace fun e =>
    match e with
    | .fvar fvarId =>
      if ctorFVarPrefix.isPrefixOf fvarId.name then
        some (mkAppN (mkConst (fvarId.name.replacePrefix ctorFVarPrefix .anonymous) lvls) params)
      else none
    | _ => none
  return type.replace fun e => boundaryMarker? e |>.map fun (u, X, φ, p) => mkSub u X φ p

/-- Whether `ctorName` is a path constructor (the kernel installs `ctorName.boundary`). -/
def isPathCtor (env : Environment) (ctorName : Name) : Bool :=
  env.contains (ctorName.str "boundary")

/-- `e` with the eliminator's universe parameter `u` replaced by `u+1` (motives in `Type u`). -/
private def shiftElimLevel (elimLevel : Name) (e : Expr) : Expr :=
  e.instantiateLevelParams [elimLevel] [mkLevelSucc (mkLevelParam elimLevel)]

private def addAuxRecursor (decl : DefinitionVal) : MetaM Unit := do
  addDecl (.defnDecl decl)
  setReducibleAttribute decl.name
  modifyEnv fun env => markAuxRecursor env decl.name
  modifyEnv fun env => addProtected env decl.name

/-- `T.recOn` with motive in `Type u`. -/
def mkRecOnCubical (indName : Name) : MetaM Unit := do
  let .recInfo recInfo ← getConstInfo (mkRecName indName) | return
  let some elimLevel := recInfo.levelParams.head? | return
  let recType := shiftElimLevel elimLevel recInfo.type
  forallTelescope recType fun xs t => do
    let e := shiftElimLevel elimLevel (.const recInfo.name (recInfo.levelParams.map (.param ·)))
    let e := mkAppN e xs
    let AC := xs.size - recInfo.numMinors - recInfo.numIndices - 1
    let vs := xs[*...AC] ++ xs[(AC + recInfo.numMinors)...(AC + recInfo.numMinors + 1 + recInfo.numIndices)] ++
      xs[AC...(AC + recInfo.numMinors)]
    let type ← mkForallFVars vs t
    let value ← mkLambdaFVars vs e
    addAuxRecursor (← mkDefinitionValInferringUnsafe (mkRecOnName indName) recInfo.levelParams type value .abbrev)

/-- `T.casesOn` with motive in `Type u` (only for types without path constructors). -/
def mkCasesOnCubical (indName : Name) : MetaM Unit := do
  let .recInfo recInfo ← getConstInfo (mkRecName indName) | return
  let some elimLevel := recInfo.levelParams.head? | return
  let decl ← ofExceptKernelException (mkCasesOnImp (← getEnv).toKernelEnv indName)
  let .defnDecl val := decl | return
  addAuxRecursor { val with
    type := shiftElimLevel elimLevel val.type
    value := shiftElimLevel elimLevel val.value }

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalMkAuxConstructions`. -/
@[export lean_cubical_mk_aux_constructions]
def mkAuxConstructionsImpl (declNames : Array Name) : MetaM Unit := do
  -- The kernel adds constants besides those of the declaration (`T.hcom`, `T.transpX`,
  -- `c.boundary`, DESIGN 4.2–4.5); make them known to the elaborator.
  let env ← getEnv
  let kenv := env.toKernelEnv
  let extra := kenv.constants.foldStage2 (fun acc c _ =>
    if declNames.any (·.isPrefixOf c) && !env.contains c then acc.push c else acc) #[]
  unless extra.isEmpty do
    setEnv (env.setKernelEnvAddingConsts kenv extra)
  for n in declNames do
    let indVal ← getConstInfoInduct n
    let env ← getEnv
    unless indVal.ctors.any (isPathCtor env) do
      mkCasesOnCubical n
    mkRecOnCubical n

end Lean.Elab.Cubical
