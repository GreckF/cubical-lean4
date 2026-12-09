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
import Lean.Meta.DecLevel
import Lean.Meta.Match.Cubical.Basic

/-!
# `noConfusion` in cubical mode

`doc/cubical/DESIGN.md`, Sect. 7.4. For an inductive type (or family) `T` *without* path
constructors, encode–decode over paths:

* `T.noConfusionType P x y : Type w` (by case analysis on `x` and `y`): for the same constructor
  `c a` / `c b` it is `((h₁ : a₁ ≡ b₁) → … → (hₙ : PathP (fun i => Bⁿ (h₁ i) …) aₙ bₙ) → P) → P`,
  for different constructors it is `P`. If `T : Type lT` with `lT ≠ 0`, the final `P` is
  `PUnit.{lT} → P` instead, to land in `Type (max w lT)` (there is no cumulativity). With
  `P := Empty` this is `Code x y → Empty`.
* `T.noConfusion (h : x ≡ y) : T.noConfusionType P x y` transports the reflexive code (the
  continuation applied to reflexivity paths) along `h`.
* `T.c.inj (h : c a ≡ c b)`: the paths between the fields, as nested `Sigma`s (a single path for a
  constructor with one field). The fields of `b` that are determined by the indices of `c a` (e.g. the
  length in `Vec.cons`) are shared with `a`.

Nothing is generated for types with path constructors: disjointness and injectivity fail for them
in general (`Susp.north ≡ Susp.south` by `merid`).
-/

public section

namespace Lean.Meta.Match.Cubical
open Lean.Meta.Cubical

def mkNoConfusionTypeNameCubical (indName : Name) : Name := indName.str "noConfusionType"
def mkNoConfusionNameCubical (indName : Name) : Name := indName.str "noConfusion"
def mkInjNameCubical (ctorName : Name) : Name := ctorName.str "inj"

/-- `u` such that `A : Type u`. -/
def typeLevel (A : Expr) : MetaM Level := do
  let l ← getLevel A
  let some u ← decLevel? l
    | throwError "noConfusion: the type{indentExpr A}\nis not in `Type u`"
  return u.normalize

/-- A path `h : PathP line lhs rhs` between two fields. -/
structure FieldPath where
  level : Level
  line : Expr
  lhs : Expr
  rhs : Expr
  /-- The line is constant (the field's type does not depend on earlier fields). -/
  homogeneous : Bool

def FieldPath.app (fp : FieldPath) (h r : Expr) : Expr :=
  mkPathPApp fp.level fp.line fp.lhs fp.rhs h r

/--
`ctorType` is the type of a constructor applied to its parameters. Introduces the paths
`h_j : PathP (fun i => B_j (h_1 i) … (h_{j-1} i)) xs[j] ys[j]` between the fields and calls `k`.
-/
def withFieldPaths {n : Type → Type} [Monad n] [MonadControlT MetaM n] [MonadLiftT MetaM n]
    (ctorType : Expr) (xs ys : Array Expr)
    (k : Array Expr → Array FieldPath → n α) (j : Nat := 0) (hs : Array Expr := #[])
    (infos : Array FieldPath := #[]) : n α := do
  if _hj : j < xs.size then
    let (line, level, name) ← (withLocalDeclD `i mkI fun i => do
      let vals := (hs.zip infos).map fun (h, fp) => fp.app h i
      let ty ← whnfD (← instantiateForall ctorType vals)
      let .forallE n d _ _ := ty | throwError "noConfusion: unexpected constructor type{indentExpr ty}"
      return (← mkLambdaFVars #[i] d, ← typeLevel d, n) : MetaM _)
    let homogeneous := !line.bindingBody!.hasLooseBVars
    let fp : FieldPath := { level, line, lhs := xs[j]!, rhs := ys[j]!, homogeneous }
    let hName := Name.mkSimple ("h_" ++ name.eraseMacroScopes.toString)
    withLocalDeclD hName (mkPathP level line xs[j]! ys[j]!) fun h =>
      withFieldPaths ctorType xs ys k (j + 1) (hs.push h) (infos.push fp)
  else
    k hs infos
termination_by xs.size - j

/-- Sets the binder infos of the first binders of nested `forallE`/`lam`s. -/
def setBinderInfos (e : Expr) (bis : List BinderInfo) : Expr :=
  match bis, e with
  | bi :: bis, .forallE n d b _ => .forallE n d (setBinderInfos b bis) bi
  | bi :: bis, .lam n d b _ => .lam n d (setBinderInfos b bis) bi
  | _, e => e

/-- `T.casesOn` at elimination level `elim`; `minor j fields` gives the `j`-th minor premise's body. -/
def mkCasesOnAppM (indVal : InductiveVal) (us : List Level) (elim : Level) (ps : Array Expr)
    (motive : Expr) (ixs : Array Expr) (major : Expr) (minor : Nat → Array Expr → MetaM Expr) :
    MetaM Expr := do
  let c := mkAppN (mkConst (mkCasesOnName indVal.name) (elim :: us)) (ps ++ #[motive] ++ ixs ++ #[major])
  let mut ty ← inferType c
  let mut args := #[]
  for j in [0:indVal.ctors.length] do
    let ty' ← whnfD ty
    let .forallE _ d b _ := ty' | throwError "noConfusion: unexpected casesOn type{indentExpr ty'}"
    let ctorVal ← getConstInfoCtor indVal.ctors[j]!
    let m ← forallBoundedTelescope d ctorVal.numFields fun fs _ => do
      mkLambdaFVars fs (← minor j fs)
    args := args.push m
    ty := b.instantiate1 m
  return mkAppN c args

/-- The indices of `T ps ixs`. -/
def indicesOf (np : Nat) (type : Expr) : MetaM (Array Expr) := do
  let type ← whnfD type
  return type.getAppArgs.extract np type.getAppNumArgs

private def freshLevelName (lps : List Name) : Name := Id.run do
  let mut n : Name := `w
  let mut k := 1
  while lps.contains n do
    n := Name.mkSimple s!"w_{k}"
    k := k + 1
  return n

private def addAux (name : Name) (lps : List Name) (type value : Expr) (reducible : Bool) :
    MetaM Unit := do
  let decl ← mkDefinitionValInferringUnsafe name lps type value
    (if reducible then .abbrev else .regular 0)
  addDecl (.defnDecl decl)
  if reducible then setReducibleAttribute name
  modifyEnv fun env => addProtected env name

/-- Whether `T.noConfusion` is generated for `indName` (no path constructors, `casesOn` exists). -/
def hasNoConfusionCubical (env : Environment) (indName : Name) : Bool :=
  env.contains (mkNoConfusionNameCubical indName)

/--
Defines `T.noConfusionType`, `T.noConfusion` and `T.c.inj` (see the module docstring). Does nothing
for types with path constructors.
-/
def mkNoConfusionCubical (indName : Name) : MetaM Unit := do
  let env ← getEnv
  let indVal ← getConstInfoInduct indName
  if indVal.ctors.any (isPathCtor env) then return
  unless env.contains (mkCasesOnName indName) do return
  let lps := indVal.levelParams
  let wName := freshLevelName lps
  let w := mkLevelParam wName
  let us := lps.map mkLevelParam
  let np := indVal.numParams
  let ni := indVal.numIndices
  let nctName := mkNoConfusionTypeNameCubical indName
  let ncName := mkNoConfusionNameCubical indName
  -- `noConfusionType P x y : Type (max w lT)`: the paths between fields are in `Type lT`
  let some lT ← forallTelescopeReducing indVal.type fun _ s => do
      let .sort l := s | return none
      return (← decLevel? l).map (·.normalize)
    | return
  let V := (mkLevelMax w lT).normalize
  -- unless `lT = 0`, `PUnit.{lT} → P` lifts `P` to `Type (max w lT)` (there is no cumulativity)
  let lift (P : Expr) : Expr :=
    if lT.normalize == Level.zero then P else mkForall `u .default (mkConst ``PUnit [lT]) P
  let ctorTypeAt (c : Name) (ps : Array Expr) : MetaM Expr := do
    instantiateForall ((← getConstInfoCtor c).type.instantiateLevelParams lps us) ps
  -- `noConfusionType`
  forallBoundedTelescope indVal.type (np + ni) fun psixs _ => do
    let ps := psixs.extract 0 np
    let ixs := psixs.extract np psixs.size
    let Tps := mkAppN (mkConst indName us) ps
    withLocalDeclD `P (mkSort (mkLevelSucc w)) fun P => do
    withLocalDeclD `x (mkAppN Tps ixs) fun x => do
    withLocalDeclD `y (mkAppN Tps ixs) fun y => do
      let indTy ← instantiateForall (indVal.type.instantiateLevelParams lps us) ps
      let motiveOuter ← forallBoundedTelescope indTy ni fun ixs' _ =>
        withLocalDeclD `x (mkAppN Tps ixs') fun x' =>
          mkLambdaFVars (ixs'.push x') (mkForall `y .default (mkAppN Tps ixs') (mkSort (mkLevelSucc V)))
      let elimOuter ← forallBoundedTelescope indTy ni fun ixs' _ =>
        typeLevel (mkForall `y .default (mkAppN Tps ixs') (mkSort (mkLevelSucc V)))
      let motiveInner ← forallBoundedTelescope indTy ni fun ixs' _ =>
        withLocalDeclD `y (mkAppN Tps ixs') fun y' =>
          mkLambdaFVars (ixs'.push y') (mkSort (mkLevelSucc V))
      let body ← mkCasesOnAppM indVal us elimOuter ps motiveOuter ixs x fun j xs => do
        let c := indVal.ctors[j]!
        let cty ← ctorTypeAt c ps
        let ixsC ← indicesOf np (← inferType (mkAppN (mkConst c us) (ps ++ xs)))
        withLocalDeclD `y (mkAppN Tps ixsC) fun y' => do
          let inner ← mkCasesOnAppM indVal us (mkLevelSucc V) ps motiveInner ixsC y' fun j' ys => do
            if j == j' then
              withFieldPaths cty xs ys fun hs _ => do
                return mkForall `k .default (← mkForallFVars hs P) (lift P)
            else
              return lift P
          mkLambdaFVars #[y'] inner
      let vs := ps ++ #[P] ++ ixs ++ #[x, y]
      let bis := List.replicate np .implicit ++ [.default] ++ List.replicate ni .implicit ++ [.default, .default]
      let type := setBinderInfos (← mkForallFVars vs (mkSort (mkLevelSucc V))) bis
      let value := setBinderInfos (← mkLambdaFVars vs (mkApp body y)) bis
      addAux nctName (wName :: lps) type value true
  -- `noConfusion`
  forallBoundedTelescope indVal.type (np + ni) fun psixs _ => do
    let ps := psixs.extract 0 np
    let ixs := psixs.extract np psixs.size
    let Tps := mkAppN (mkConst indName us) ps
    let nct (ixs : Array Expr) (P a b : Expr) := mkAppN (mkConst nctName (w :: us)) (ps ++ #[P] ++ ixs ++ #[a, b])
    withLocalDeclD `P (mkSort (mkLevelSucc w)) fun P => do
    withLocalDeclD `x (mkAppN Tps ixs) fun x => do
    withLocalDeclD `y (mkAppN Tps ixs) fun y => do
      let line := Expr.lam `_ mkI (mkAppN Tps ixs) .default
      withLocalDeclD `h (mkPathP lT line x y) fun h => do
        let indTy ← instantiateForall (indVal.type.instantiateLevelParams lps us) ps
        let motive ← forallBoundedTelescope indTy ni fun ixs' _ =>
          withLocalDeclD `x (mkAppN Tps ixs') fun x' =>
            mkLambdaFVars (ixs'.push x') (nct ixs' P x' x')
        let diag ← mkCasesOnAppM indVal us V ps motive ixs x fun j xs => do
          let cty ← ctorTypeAt indVal.ctors[j]! ps
          withFieldPaths cty xs xs fun hs infos => do
            let kType ← mkForallFVars hs P
            withLocalDeclD `k kType fun k => do
              let refls ← (xs.zip infos).mapM fun (a, fp) => do
                let A ← inferType a
                return mkPathPLam fp.level (.lam `_ mkI A .default) (.lam `_ mkI a .default)
              let v := mkAppN k refls
              let v := if lT.normalize == Level.zero then v else .lam `_ (mkConst ``PUnit [lT]) v .default
              mkLambdaFVars #[k] v
        let coeLine ← withLocalDeclD `i mkI fun i =>
          mkLambdaFVars #[i] (nct ixs P x (mkPathPApp lT line x y h i))
        let value := mkApp4 (mkConst coeName [V]) coeLine mkI0 mkI1 diag
        let vs := ps ++ #[P] ++ ixs ++ #[x, y, h]
        let bis := List.replicate (np + 1 + ni + 2) .implicit
        let type := setBinderInfos (← mkForallFVars vs (nct ixs P x y)) bis
        let value := setBinderInfos (← mkLambdaFVars vs value) bis
        addAux ncName (wName :: lps) type value false
  -- `c.inj`
  for c in indVal.ctors do
    mkInjCubical indVal c
where
  mkInjCubical (indVal : InductiveVal) (c : Name) : MetaM Unit := do
    let ctorVal ← getConstInfoCtor c
    let nf := ctorVal.numFields
    if nf == 0 then return
    if nf > 1 && !(← getEnv).contains ``Sigma then return
    let lps := indVal.levelParams
    let us := lps.map mkLevelParam
    let np := indVal.numParams
    forallBoundedTelescope (ctorVal.type.instantiateLevelParams lps us) np fun ps cty => do
    forallTelescope cty fun xs tyX => do
      -- the fields of the right-hand side, unified with the left-hand side's indices
      let mut ysM := #[]
      for _ in [0:nf] do
        let ty ← whnfD (← instantiateForall cty ysM)
        let .forallE _ d _ _ := ty | return
        ysM := ysM.push (← mkFreshExprMVar d)
      let tyY ← instantiateForall cty ysM
      unless ← isDefEq tyX tyY do return
      let rec mkYs (j : Nat) (ys locals : Array Expr) : MetaM Unit := do
        if j < nf then
          let v ← instantiateMVars ysM[j]!
          if v.isMVar then
            let n := (← xs[j]!.fvarId!.getUserName).appendAfter "'"
            let bi := (← xs[j]!.fvarId!.getDecl).binderInfo
            let ty ← instantiateMVars (← inferType v)
            withLocalDecl n bi ty fun y => do
              v.mvarId!.assign y
              mkYs (j + 1) (ys.push y) (locals.push y)
          else
            mkYs (j + 1) (ys.push v) locals
        else
          let ys ← ys.mapM instantiateMVars
          let lhs := mkAppN (mkConst c us) (ps ++ xs)
          let rhs := mkAppN (mkConst c us) (ps ++ ys)
          let Tty ← inferType lhs
          let lT ← typeLevel Tty
          withLocalDeclD `h (mkPathP lT (.lam `_ mkI Tty .default) lhs rhs) fun h => do
          withFieldPaths cty xs ys fun hs _ => do
            -- `Σ h₁, Σ h₂, … hₙ` and its element
            let mut R ← inferType hs.back!
            let mut V := hs.back!
            for k in [0:hs.size - 1] do
              let j := hs.size - 2 - k
              let hj := hs[j]!
              let A ← inferType hj
              let β ← mkLambdaFVars #[hj] R
              let lA ← typeLevel A
              let lR ← typeLevel R
              V := mkApp4 (mkConst ``Sigma.mk [lA, lR]) A β hj V
              R := mkApp2 (mkConst ``Sigma [lA, lR]) A β
            let lR ← typeLevel R
            let ixsC ← indicesOf np Tty
            let nc := mkAppN (mkConst (mkNoConfusionNameCubical indVal.name) (lR :: us))
              (ps ++ #[R] ++ ixsC ++ #[lhs, rhs, h])
            let value := mkApp nc (← mkLambdaFVars hs V)
            let lT ← typeLevel Tty
            let value := if lT.normalize == Level.zero then value else
              mkApp value (mkConst ``PUnit.unit [lT])
            let vs := ps ++ xs ++ locals ++ #[h]
            let bis := List.replicate (vs.size - 1) .implicit
            let type := setBinderInfos (← mkForallFVars vs R) bis
            let value := setBinderInfos (← mkLambdaFVars vs value) bis
            addAux (mkInjNameCubical c) lps type value false
      mkYs 0 #[] #[]

end Lean.Meta.Match.Cubical
