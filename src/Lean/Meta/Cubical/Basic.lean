/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.InferType

/-!
# Cubical primitives in `Meta`

Names of the kernel primitives (`doc/cubical/DESIGN.md`, Sect. 2), builders, and the cofibration
normaliser used by `whnf` and `isDefEq` in cubical environments.

A *restriction* (DESIGN, Sect. 2.3) is represented in `Meta` by substitution: to compare two terms
under a clause of a cofibration, the interval variables solved by the clause are replaced in both
terms. No restriction state is needed in `MetaM`.
-/

public section

namespace Lean.Meta.Cubical

/-! ## Names -/

def SSetName := `Cubical.SSet
def IName := `Cubical.I
def i0Name := `Cubical.i0
def i1Name := `Cubical.i1
def FName := `Cubical.F
def FEqName := `Cubical.F.eq
def FTopName := `Cubical.F.top
def FBotName := `Cubical.F.bot
def FAndName := `Cubical.F.and
def FOrName := `Cubical.F.or
def FForallName := `Cubical.F.forall
def IsOneName := `Cubical.IsOne
def IsOneOneName := `Cubical.IsOne.one
def IsOneInlName := `Cubical.IsOne.inl
def IsOneInrName := `Cubical.IsOne.inr
def IsOneFstName := `Cubical.IsOne.fst
def IsOneSndName := `Cubical.IsOne.snd
def IsOnePairName := `Cubical.IsOne.pair
def PartialName := `Cubical.Partial
def PartialPName := `Cubical.PartialP
def sysName := `Cubical.sys
def absurdName := `Cubical.absurd
def SubName := `Cubical.Sub
def inSName := `Cubical.inS
def outSName := `Cubical.outS
def PathPName := `Cubical.PathP
def PathPLamName := `Cubical.PathP.lam
def PathPAppName := `Cubical.PathP.app
def coeName := `Cubical.coe
def hcomName := `Cubical.hcom
/-! Installed by `init_cubical_glue` (DESIGN Sect. 5). -/
def GlueName := `Cubical.Glue
def glueName := `Cubical.glue
def unglueName := `Cubical.unglue
def boxName := `Cubical.box
def capName := `Cubical.cap
def EquivName := `Cubical.Equiv

def isGluePrimName (n : Name) : Bool :=
  n == GlueName || n == glueName || n == unglueName || n == boxName || n == capName

def isCofibHeadName (n : Name) : Bool :=
  n == FEqName || n == FTopName || n == FBotName || n == FAndName || n == FOrName ||
  n == FForallName

def isIsOneProofHeadName (n : Name) : Bool :=
  n == IsOneOneName || n == IsOneInlName || n == IsOneInrName || n == IsOneFstName ||
  n == IsOneSndName || n == IsOnePairName

/-- Primitives that never reduce (type formers and canonical forms). -/
def isInertPrimName (n : Name) : Bool :=
  n == SSetName || n == IName || n == i0Name || n == i1Name || n == FName || isCofibHeadName n ||
  n == IsOneName || isIsOneProofHeadName n || n == SubName || n == inSName || n == PathPName ||
  n == PathPLamName

/-! ## Builders -/

def mkI : Expr := mkConst IName
def mkI0 : Expr := mkConst i0Name
def mkI1 : Expr := mkConst i1Name
def mkF : Expr := mkConst FName
def mkFTop : Expr := mkConst FTopName
def mkFBot : Expr := mkConst FBotName
def mkFEq (r s : Expr) : Expr := mkApp2 (mkConst FEqName) r s
def mkFAnd (a b : Expr) : Expr := mkApp2 (mkConst FAndName) a b
def mkFOr (a b : Expr) : Expr := mkApp2 (mkConst FOrName) a b
def mkFForall (f : Expr) : Expr := mkApp (mkConst FForallName) f
def mkIsOne (φ : Expr) : Expr := mkApp (mkConst IsOneName) φ
def mkIsOneOne : Expr := mkConst IsOneOneName
def mkSSet (u : Level) : Expr := mkConst SSetName [u]
def mkUnglue (u : Level) (A φ T e x : Expr) : Expr := mkAppN (mkConst unglueName [u]) #[A, φ, T, e, x]
def mkCap (u : Level) (r s φ B A x : Expr) : Expr := mkAppN (mkConst capName [u]) #[r, s, φ, B, A, x]
def mkCoe (u : Level) (A r s a : Expr) : Expr := mkApp4 (mkConst coeName [u]) A r s a
/-- `(e : Equiv T A).toFun` as a projection -/
def mkEquivToFun (e : Expr) : Expr := .proj EquivName 0 e

/-- `@Cubical.outS.{u} A φ p x` -/
def mkOutS (u : Level) (A φ p x : Expr) : Expr := mkApp4 (mkConst outSName [u]) A φ p x
/-- `@Cubical.inS.{u} A φ a` -/
def mkInS (u : Level) (A φ a : Expr) : Expr := mkApp3 (mkConst inSName [u]) A φ a
/-- `@Cubical.PathP.app.{u} A a b p r` -/
def mkPathPApp (u : Level) (A a b p r : Expr) : Expr :=
  mkApp5 (mkConst PathPAppName [u]) A a b p r
/-- `@Cubical.PathP.lam.{u} A f` -/
def mkPathPLam (u : Level) (A f : Expr) : Expr := mkApp2 (mkConst PathPLamName [u]) A f
/-- `Cubical.PathP.{u} A a b` -/
def mkPathP (u : Level) (A a b : Expr) : Expr := mkApp3 (mkConst PathPName [u]) A a b
/-- `Cubical.Sub.{u} A φ p` -/
def mkSub (u : Level) (A φ p : Expr) : Expr := mkApp3 (mkConst SubName [u]) A φ p
/-- `@Cubical.sys.{u} φ ψ A a b` -/
def mkSys (u : Level) (φ ψ A a b : Expr) : Expr := mkAppN (mkConst sysName [u]) #[φ, ψ, A, a, b]
/-- `@Cubical.absurd.{u} A` -/
def mkAbsurd (u : Level) (A : Expr) : Expr := mkApp (mkConst absurdName [u]) A

/--
The system `[φ₁ ↦ v₁, …, φₙ ↦ vₙ] : Partial (φ₁ ∨ (φ₂ ∨ …)) A` for a type `A : Type u` (non-dependent
motive), as nested `Cubical.sys`. The values `vᵢ` must not depend on the `IsOne` proof.
-/
def mkSystem (u : Level) (A : Expr) (faces : Array (Expr × Expr)) : Expr := Id.run do
  let n := faces.size
  if n == 0 then
    return mkAbsurd u (.lam `o (mkIsOne mkFBot) A .default)
  -- ψ[k] = φ[k] ∨ ψ[k+1]
  let mut ψs : Array Expr := Array.replicate n mkFBot
  ψs := ψs.set! (n - 1) faces[n - 1]!.1
  for i in [1:n] do
    let k := n - 1 - i
    ψs := ψs.set! k (mkFOr faces[k]!.1 ψs[k + 1]!)
  let lam (k : Nat) : Expr := .lam `o (mkIsOne faces[k]!.1) faces[k]!.2 .default
  let mut r := lam (n - 1)
  for i in [1:n] do
    let k := n - 1 - i
    let Ak := Expr.lam `o (mkIsOne ψs[k]!) A .default
    r := mkSys u faces[k]!.1 ψs[k + 1]! Ak (lam k) r
  return r

/-- The disjunction `φ₁ ∨ (φ₂ ∨ …)` of the cofibrations of `faces`, `F.bot` if there are none. -/
def mkSystemCofib (faces : Array (Expr × Expr)) : Expr :=
  if faces.isEmpty then mkFBot else
  faces.pop.foldr (init := faces.back!.1) fun (φ, _) ψ => mkFOr φ ψ

/-! ## Interval terms -/

/-- Weak head normal form of an interval term. -/
def whnfInterval (r : Expr) : MetaM Expr := do
  let r ← whnf r
  if r.isMVar then instantiateMVars r else return r

def isEndpoint (r : Expr) : Bool :=
  r.isConstOf i0Name || r.isConstOf i1Name

/--
Two interval terms in whnf are equal (no restriction: restrictions are applied by substitution).
-/
def intervalEq (r s : Expr) : Bool :=
  r == s

/-! ## Cofibrations -/

/--
A clause of a cofibration in disjunctive normal form: a solved system of interval equations
(`subst`, an idempotent substitution from interval fvars to `i0`, `i1` or other interval fvars,
stored fully resolved) and opaque atoms (neutral terms of type `F`, and equations between interval
terms that are neither endpoints nor variables).
-/
structure Clause where
  subst : Array (FVarId × Expr) := #[]
  atoms : Array Expr := #[]
  deriving Inhabited

namespace Clause

def isTrivial (c : Clause) : Bool :=
  c.subst.isEmpty && c.atoms.isEmpty

def resolve (c : Clause) (r : Expr) : Expr :=
  match r with
  | .fvar fvarId => (c.subst.find? (·.1 == fvarId)).map (·.2) |>.getD r
  | _ => r

/-- Adds the equation `r = s` (both in whnf); `none` if the clause becomes inconsistent. -/
def addEq (c : Clause) (r s : Expr) : Option Clause :=
  let r := c.resolve r
  let s := c.resolve s
  if r == s then
    some c
  else if isEndpoint r && isEndpoint s then
    none
  else
    let bind (x : FVarId) (v : Expr) : Clause :=
      let xe := mkFVar x
      let subst := c.subst.map fun (y, w) => (y, if w == xe then v else w)
      { c with subst := subst.push (x, v) }
    match r, s with
    | .fvar x, .fvar y =>
      if Name.quickLt y.name x.name then some (bind x s) else some (bind y r)
    | .fvar x, _ => if isEndpoint s then some (bind x s) else some { c with atoms := c.atoms.push (mkFEq r s) }
    | _, .fvar y => if isEndpoint r then some (bind y r) else some { c with atoms := c.atoms.push (mkFEq r s) }
    | _, _ => some { c with atoms := c.atoms.push (mkFEq r s) }

def keys (c : Clause) : Array Expr := c.subst.map (mkFVar ·.1)
def vals (c : Clause) : Array Expr := c.subst.map (·.2)

/-- Applies the clause's substitution to `e`. -/
def apply (c : Clause) (e : Expr) : Expr :=
  if c.subst.isEmpty then e else e.replaceFVars c.keys c.vals

def mentions (c : Clause) (x : FVarId) : Bool :=
  c.subst.any (fun (y, v) => y == x || v == mkFVar x) || c.atoms.any (·.containsFVar x)

def and (c d : Clause) : Option Clause := do
  let mut c := c
  for (x, v) in d.subst do
    c ← c.addEq (mkFVar x) v
  return { c with atoms := c.atoms ++ d.atoms.filter (!c.atoms.contains ·) }

end Clause

/-- Disjunctive normal form; `#[]` is `F.bot`. -/
abbrev DNF := Array Clause

def DNF.isBot (d : DNF) : Bool := d.isEmpty
def DNF.isTop (d : DNF) : Bool := d.any (·.isTrivial)

/--
Normalises a cofibration to DNF. Returns `none` if the cofibration contains an unassigned
metavariable in a position that matters.
-/
partial def toDNF (φ : Expr) : MetaM (Option DNF) := do
  let φ ← whnf φ
  let φ ← if φ.getAppFn.isMVar then instantiateMVars φ else pure φ
  match φ.getAppFn with
  | .const n _ =>
    let args := φ.getAppArgs
    if n == FTopName && args.size == 0 then return some #[{}]
    else if n == FBotName && args.size == 0 then return some #[]
    else if n == FEqName && args.size == 2 then
      let r ← whnfInterval args[0]!
      let s ← whnfInterval args[1]!
      if r.hasExprMVar || s.hasExprMVar then return none
      match ({} : Clause).addEq r s with
      | some c => return some #[c]
      | none => return some #[]
    else if n == FOrName && args.size == 2 then
      let some a ← toDNF args[0]! | return none
      let some b ← toDNF args[1]! | return none
      return some (a ++ b)
    else if n == FAndName && args.size == 2 then
      let some a ← toDNF args[0]! | return none
      let some b ← toDNF args[1]! | return none
      let mut r := #[]
      for c in a do
        for d in b do
          if let some cd := c.and d then
            r := r.push cd
      return some r
    else if n == FForallName && args.size == 1 then
      let f := args[0]!
      withLocalDeclD `i mkI fun i => do
        let some d ← toDNF (mkApp f i).headBeta | return none
        let x := i.fvarId!
        -- A clause whose atoms mention `i` cannot be decided: the cofibration is an atom.
        if d.any (fun c => c.atoms.any (·.containsFVar x)) then
          return some #[{ atoms := #[φ] }]
        return some (d.filter (!·.mentions x))
    else
      atom φ
  | _ => atom φ
where
  atom (φ : Expr) : MetaM (Option DNF) := do
    let φ ← instantiateMVars φ
    if φ.hasExprMVar then return none
    return some #[{ atoms := #[φ] }]

/-- `c ⊨ ψ`: after applying the solution of `c`, some clause of `ψ` holds trivially or by `c`'s atoms. -/
def clauseEntails (c : Clause) (ψ : Expr) : MetaM (Option Bool) := do
  let some d ← toDNF (c.apply ψ) | return none
  let atoms := c.atoms.map c.apply
  return d.any fun e => e.subst.isEmpty && e.atoms.all atoms.contains

/-- `φ ⊨ ψ`; `none` if undetermined because of metavariables. -/
def entails (φ ψ : Expr) : MetaM (Option Bool) := do
  let some d ← toDNF φ | return none
  for c in d do
    match ← clauseEntails c ψ with
    | some true => pure ()
    | r => return r
  return some true

/-- Cofibration equivalence (definitional equality of cofibrations). -/
def cofibEquiv (φ ψ : Expr) : MetaM (Option Bool) := do
  match ← entails φ ψ with
  | some true => entails ψ φ
  | r => return r

/-- `φ` normalises to `F.top`; `none` if undetermined. -/
def isTop? (φ : Expr) : MetaM (Option Bool) := do
  let some d ← toDNF φ | return none
  return some d.isTop

def isTop (φ : Expr) : MetaM Bool :=
  return (← isTop? φ) == some true

/-! ## Path constructors during elaboration (see `Lean.Elab.Cubical.Inductive`) -/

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
`c δ r⃗` for an earlier path constructor `c` of the declaration being elaborated (an auxiliary
local declaration whose type ends in a boundary marker), reduced to its boundary if the boundary
cofibration holds.
-/
def unfoldCtorFVarBoundary? (e : Expr) : MetaM (Option Expr) := do
  let .fvar fvarId := e.getAppFn | return none
  unless ctorFVarPrefix.isPrefixOf fvarId.name do return none
  let some decl ← fvarId.findDecl? | return none
  let some type ← observing? (instantiateForall decl.type e.getAppArgs) | return none
  let some (_, _, φ, p) := boundaryMarker? type | return none
  unless ← isTop φ do return none
  return mkApp p mkIsOneOne

end Lean.Meta.Cubical
