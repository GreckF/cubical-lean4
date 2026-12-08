/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Elab.Cubical.Syntax
public import Lean.Elab.Binders
public import Lean.Meta.Cubical.DefEq
import Lean.Meta.DecLevel

/-!
# Elaboration of the cubical notation

* cofibrations (`Lean.Parser.Cofib.*`);
* systems `[ φ ↦ u, … ]` → nested `Cubical.sys`, with the agreement of the branches on their
  overlaps checked under the restriction `φᵢ ∧ φⱼ`;
* `A [ φ ↦ u, … ]` → `Cubical.Sub A φ …`;
* `a ≡ b` → `Cubical.PathP (fun _ => A) a b`;
* `fun i => t` checked against a `PathP` type → `Cubical.PathP.lam (fun i => t)`.

Path application (`p r` → `Cubical.PathP.app p r`) is handled by `Lean.Meta.coerceToFunction?`.
-/

public section

namespace Lean.Elab.Cubical
open Meta Term Lean.Meta.Cubical

/-- Elaborates an interval term; the numerals `0` and `1` denote the endpoints. -/
def elabInterval (stx : Syntax) : TermElabM Expr := do
  match stx.isNatLit? with
  | some 0 => return mkI0
  | some 1 => return mkI1
  | _ => elabTermEnsuringType stx mkI

/-- Elaborates a cofibration (syntax category `cofib`). -/
partial def elabCofib (stx : Syntax) : TermElabM Expr := withRef stx do
  let k := stx.getKind
  if k == ``Parser.Cofib.paren then
    elabCofib stx[1]
  else if k == ``Parser.Cofib.and then
    return mkFAnd (← elabCofib stx[0]) (← elabCofib stx[2])
  else if k == ``Parser.Cofib.or then
    return mkFOr (← elabCofib stx[0]) (← elabCofib stx[2])
  else if k == ``Parser.Cofib.forall then
    withLocalDeclD stx[1].getId mkI fun i => do
      addLocalVarInfo stx[1] i
      return mkFForall (← mkLambdaFVars #[i] (← elabCofib stx[3]))
  else if k == ``Parser.Cofib.eq then
    if stx[1].isNone then
      elabTermEnsuringType stx[0] mkF
    else
      return mkFEq (← elabInterval stx[0]) (← elabInterval stx[1][1])
  else
    throwErrorAt stx "unexpected cofibration syntax"

/-- `[φ ↦ u]` as a disjunction `φ₁ ∨ (φ₂ ∨ … φₙ)`; `F.bot` if `n = 0`. -/
def disj (φs : Array Expr) : Expr :=
  if φs.isEmpty then mkFBot else
  φs.pop.foldr (init := φs.back!) mkFOr

/--
Elaborates the branches `φᵢ ↦ uᵢ` of a system with elaborated cofibrations `φs` into a partial
element `PartialP (φ₁ ∨ … ∨ φₙ) A`. The motive `A` is taken from the expected type (a function out
of `IsOne _`) or, if there is none, from the type of the first branch.
-/
def elabSystemBranches (φs : Array Expr) (branches : Array Syntax) (expectedType? : Option Expr) :
    TermElabM Expr := do
  let n := branches.size
  let total := disj φs
  -- `motive : IsOne total → Type u` (as a lambda) and `u`
  let (motive, u) ← do
    let eT? ← expectedType?.mapM fun eT => do whnf (← instantiateMVars eT)
    match eT? with
    | some eT@(.forallE nm d b bi) =>
      if (← whnfR d).isAppOfArity IsOneName 1 then
        let u ← withLocalDecl nm bi d fun o => getDecLevel (b.instantiate1 o)
        pure (Expr.lam nm d b bi, u)
      else
        throwError "system expected to have a type of partial elements, but has type{indentExpr eT}"
    | some eT => throwError "system expected to have a type of partial elements, but has type{indentExpr eT}"
    | none =>
      let some b0 := branches[0]? | throwError "cannot infer the type of the empty system"
      let T ← withLocalDeclD `o (mkIsOne φs[0]!) fun _ => do
        let v ← elabTerm b0[2] none
        instantiateMVars (← inferType v)
      if T.hasLooseBVars then throwError "cannot infer the type of the system"
      pure (Expr.lam `o (mkIsOne total) T .default, ← getDecLevel T)
  if n == 0 then
    return mkAbsurd u motive
  -- ψ[k] = φ[k] ∨ ψ[k+1]
  let mut ψs : Array Expr := #[]
  for i in [0:n] do
    let k := n - 1 - i
    ψs := ψs.push (if k == n - 1 then φs[k]! else mkFOr φs[k]! ψs.back!)
  ψs := ψs.reverse
  -- `inj k o : IsOne total` for `o : IsOne ψ[k]`
  let inj (k : Nat) (o : Expr) : Expr := Id.run do
    let mut o := o
    for j in [0:k] do
      let j := k - 1 - j
      o := mkApp3 (mkConst IsOneInrName) φs[j]! ψs[j+1]! o
    return o
  let mut lams : Array Expr := #[]
  for k in [0:n] do
    let b := branches[k]!
    let lam ← withRef b <| withLocalDeclD `o (mkIsOne φs[k]!) fun o => do
      let into := if k + 1 < n then inj k (mkApp3 (mkConst IsOneInlName) φs[k]! ψs[k+1]! o) else inj k o
      let ty := (mkApp motive into).headBeta
      let v ← elabTermEnsuringType b[2] ty
      mkLambdaFVars #[o] v
    lams := lams.push lam
  -- agreement on the overlaps
  for i in [0:n] do
    for j in [i+1:n] do
      let φij := mkFAnd φs[i]! φs[j]!
      let ok ← withLocalDeclD `o (mkIsOne φij) fun o => do
        let a := (mkApp lams[i]! (mkApp3 (mkConst IsOneFstName) φs[i]! φs[j]! o)).headBeta
        let b := (mkApp lams[j]! (mkApp3 (mkConst IsOneSndName) φs[i]! φs[j]! o)).headBeta
        isDefEqUnder φij a b
      unless ok do
        throwErrorAt branches[j]! "the branches of the system for{indentExpr φs[i]!}\nand{indentExpr φs[j]!}\ndo not agree on their intersection"
  let mut r := lams[n-1]!
  for i in [1:n] do
    let k := n - 1 - i
    let Ak := Expr.lam `o (mkIsOne ψs[k]!) (mkApp motive (inj k (mkBVar 0))).headBeta .default
    r := mkSys u φs[k]! ψs[k+1]! Ak lams[k]! r
  return r

@[builtin_term_elab Parser.Term.cubicalSystem] def elabCubicalSystem : TermElab := fun stx expectedType? => do
  tryPostponeIfNoneOrMVar expectedType?
  let branches := stx[1].getSepArgs
  let φs ← branches.mapM (elabCofib ·[0])
  elabSystemBranches φs branches expectedType?

@[builtin_term_elab Parser.Term.cubicalSub] def elabCubicalSub : TermElab := fun stx _ => do
  let A ← elabType stx[0]
  let u ← getDecLevel A
  let branches := stx[2].getSepArgs
  let φs ← branches.mapM (elabCofib ·[0])
  let φ := disj φs
  let p ← elabSystemBranches φs branches (some (mkForall `o .default (mkIsOne φ) A))
  return mkSub u A φ p

@[builtin_term_elab Parser.Term.cubicalPath] def elabCubicalPath : TermElab := fun stx _ => do
  let a ← elabTerm stx[0] none
  let A ← instantiateMVars (← inferType a)
  let b ← elabTermEnsuringType stx[2] A
  let u ← getDecLevel A
  return mkPathP u (.lam `_ mkI A .default) a b

/--
`fun i => t` against an expected type `PathP A a b` elaborates `t : A i` and inserts
`PathP.lam`; the endpoints are checked when the result type is unified with the expected type.
-/
@[builtin_term_elab Parser.Term.fun] def elabFunPathP : TermElab := fun stx expectedType? => do
  unless (← getEnv).isCubical do throwUnsupportedSyntax
  let some expectedType := expectedType? | throwUnsupportedSyntax
  let eT ← whnf (← instantiateMVars expectedType)
  unless eT.isAppOfArity PathPName 3 do throwUnsupportedSyntax
  let basic := stx[1]
  unless basic.getKind == ``Parser.Term.basicFun do throwUnsupportedSyntax
  let binders := basic[0].getArgs
  let some b0 := binders[0]? | throwUnsupportedSyntax
  let n ← if b0.isIdent then pure b0.getId
    else if b0.getKind == ``Parser.Term.hole then pure `_i
    else throwUnsupportedSyntax
  let .const _ us := eT.getAppFn | throwUnsupportedSyntax
  let A := eT.getArg! 0
  let body := if binders.size == 1 then basic[3] else
    stx.setArg 1 (basic.setArg 0 (mkNullNode (binders.extract 1)))
  withLocalDeclD n mkI fun i => do
    if b0.isIdent then addLocalVarInfo b0 i
    let t ← elabTermEnsuringType body (mkApp A i).headBeta
    let f ← mkLambdaFVars #[i] t
    return mkPathPLam (us.headD Level.zero) A f

end Lean.Elab.Cubical
