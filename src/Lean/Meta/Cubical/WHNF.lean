/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.Cubical.Basic
import Lean.Cubical.Kernel

/-!
# Cubical reduction in `Meta`

The structural rules of DESIGN Sect. 2.4 (`outS`/`inS`, `PathP.app`/`PathP.lam`, path endpoints,
`sys`, `coe r r`, `hcom r r`, `hcom` with `φ = ⊤`) and the rules of `Glue`/`glue`/`unglue`/`box`/`cap`
(Sect. 5.2) are implemented here, so that they also work on terms with metavariables. Everything else (type-directed Kan operations, higher inductive types,
the Kan operations of Glue types) is delegated to the kernel reducer (`Lean.Kernel.cubicalWhnfCoreStep`).
-/

public section

namespace Lean.Meta.Cubical

/-- Calls the kernel reducer on `e` (with metavariables instantiated; `none` if any remain). -/
def kernelStep? (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.hasMVar then return none
  let lctx ← getLCtx
  if lctx.any (fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))) then
    -- The kernel cannot type free variables whose types contain metavariables.
    let lctx ← instantiateLCtxMVars lctx
    if lctx.any (fun d => d.type.hasMVar || (d.value?.any (·.hasMVar))) then return none
    return Kernel.cubicalWhnfCoreStep (← getEnv).toKernelEnv lctx e
  return Kernel.cubicalWhnfCoreStep (← getEnv).toKernelEnv lctx e

/-- `f a₁ … aₙ` applied to the extra arguments `args[n:]`. -/
private def withExtra (r : Expr) (args : Array Expr) (n : Nat) : Expr :=
  mkAppRange r n args.size args

/-- `n` is a constant installed by `init_cubical_glue` (an axiom: users cannot add axioms). -/
def isInstalledGluePrim (n : Name) : MetaM Bool := do
  unless isGluePrimName n do return false
  return (← getEnv).find? n |>.any (·.isAxiom)

/-- `fun o => coe (fun k => B k o) s r (b o)`: the boundary of `box b a` (DESIGN 5.2). -/
private def boxBoundary (u : Level) (r s φ B b : Expr) : Expr :=
  let line := mkLambda `k .default mkI (mkApp2 B (mkBVar 0) (mkBVar 1))
  mkLambda `o .default (mkIsOne φ) (mkCoe u line s r (mkApp b (mkBVar 0)))

/-- `outS a` for the base `a` of `box {r s φ B A} b a`, at type `outS A`. -/
private def boxBase (u : Level) (args : Array Expr) : Expr :=
  let (r, s, φ, B, A, b, a) := (args[0]!, args[1]!, args[2]!, args[3]!, args[4]!, args[5]!, args[6]!)
  let Ab := mkOutS u.succ (mkSort u.succ) φ (mkApp B r).headBeta A
  mkOutS u Ab φ (boxBoundary u r s φ B b) a

/-- Glue and `box`/`cap` rules (DESIGN 5.2), also on terms with metavariables. -/
private def glueStep? (n : Name) (u : Level) (args : Array Expr) : MetaM (Option Expr) := do
  let one := mkIsOneOne
  if n == GlueName && args.size ≥ 4 then
    if ← isTop args[1]! then return some (withExtra (mkApp args[2]! one).headBeta args 4)
  else if n == glueName && args.size ≥ 6 then
    if ← isTop args[1]! then return some (withExtra (mkApp args[4]! one).headBeta args 6)
  else if n == unglueName && args.size ≥ 5 then
    let x ← whnf args[4]!
    if x.isAppOfArity glueName 6 then
      let g := x.getAppArgs
      let p := mkLambda `o .default (mkIsOne g[1]!)
        (mkApp (mkEquivToFun (mkApp g[3]! (mkBVar 0))) (mkApp g[4]! (mkBVar 0)))
      return some (withExtra (mkOutS u g[0]! g[1]! p g[5]!) args 5)
    if ← isTop args[1]! then
      return some (withExtra (mkApp (mkEquivToFun (mkApp args[3]! one).headBeta) args[4]!) args 5)
  else if n == boxName && args.size ≥ 7 then
    if intervalEq (← whnfInterval args[0]!) (← whnfInterval args[1]!) then
      return some (withExtra (boxBase u args) args 7)
    if ← isTop args[2]! then return some (withExtra (mkApp args[5]! one).headBeta args 7)
  else if n == capName && args.size ≥ 6 then
    let x ← whnf args[5]!
    if x.isAppOfArity boxName 7 then
      return some (withExtra (boxBase u x.getAppArgs) args 6)
    if intervalEq (← whnfInterval args[0]!) (← whnfInterval args[1]!) then
      return some (withExtra args[5]! args 6)
    if ← isTop args[2]! then
      let line := mkLambda `k .default mkI (mkApp2 args[3]! (mkBVar 0) one)
      return some (withExtra (mkCoe u line args[1]! args[0]! args[5]!) args 6)
  return none

/-- Lean-side structural rules; `none` if none applies. -/
def structuralStep? (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let args := e.getAppArgs
  if n == outSName && args.size ≥ 4 then
    -- outS (inS a) ↦ a ; outS {φ := ⊤} {u} x ↦ u 1
    let x ← whnf args[3]!
    if x.isAppOfArity inSName 3 then
      return some (withExtra x.appArg! args 4)
    if ← isTop args[1]! then
      return some (withExtra (mkApp args[2]! mkIsOneOne).headBeta args 4)
    return none
  else if n == PathPAppName && args.size ≥ 5 then
    let p ← whnf args[3]!
    if p.isAppOfArity PathPLamName 2 then
      return some (withExtra (mkApp p.appArg! args[4]!).headBeta args 5)
    let r ← whnfInterval args[4]!
    if r.isConstOf i0Name then return some (withExtra args[1]! args 5)
    if r.isConstOf i1Name then return some (withExtra args[2]! args 5)
    return none
  else if n == coeName && args.size ≥ 4 then
    let r ← whnfInterval args[1]!
    let s ← whnfInterval args[2]!
    if intervalEq r s then return some (withExtra args[3]! args 4)
    return none
  else if n == hcomName && args.size ≥ 6 then
    -- @hcom A r s φ u cap
    let r ← whnfInterval args[1]!
    let s ← whnfInterval args[2]!
    let u := us.headD Level.zero
    if intervalEq r s then
      let ur := (mkApp args[4]! args[1]!).headBeta
      return some (withExtra (mkOutS u args[0]! args[3]! ur args[5]!) args 6)
    if ← isTop args[3]! then
      return some (withExtra (mkApp2 args[4]! args[2]! mkIsOneOne).headBeta args 6)
    return none
  else if n == sysName && args.size ≥ 6 then
    -- @sys φ ψ A a b o
    if ← isTop args[0]! then
      return some (withExtra (mkApp args[3]! mkIsOneOne).headBeta args 6)
    if ← isTop args[1]! then
      return some (withExtra (mkApp args[4]! mkIsOneOne).headBeta args 6)
    return none
  else if ← isInstalledGluePrim n then
    glueStep? n (us.headD Level.zero) args
  else
    return none

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Meta.cubicalWhnfCoreStep?`. -/
@[export lean_cubical_meta_whnf_core_step]
def whnfCoreStepImpl (e : Expr) : MetaM (Option Expr) := do
  let .const n _ := e.getAppFn | return none
  if isInertPrimName n then return none
  if let some e' ← structuralStep? e then return some e'
  -- `outS`, `PathP.app` and `sys` have no type-directed rules.
  if n == outSName || n == PathPAppName || n == sysName || n == absurdName then return none
  let env ← getEnv
  match env.find? n with
  | some (.axiomInfo _) => kernelStep? e
  | some (.ctorInfo _) =>
    -- Path constructors reduce to their boundary (DESIGN 4.2).
    if env.contains (n.str "boundary") then kernelStep? e else return none
  | some (.recInfo rv) =>
    -- Recursors stuck on a formal Kan operation (`T.hcom`, `T.transpX`, DESIGN 4.3, 4.5).
    let some major := e.getAppArgs[rv.getMajorIdx]? | return none
    let .const m _ := (← whnf major).getAppFn | return none
    if (env.find? m).any (·.isAxiom) then kernelStep? e else return none
  | _ => return none

end Lean.Meta.Cubical
