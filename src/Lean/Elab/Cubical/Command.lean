/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Elab.Command
import Lean.Meta.Reduce
import Lean.Elab.Term
public import Lean.Elab.Cubical.Syntax
public import Lean.Meta.Cubical.WHNF

/-!
# The commands `init_cubical` and `init_cubical_glue`

`init_cubical` asks the kernel to install the cubical primitives (`doc/cubical/DESIGN.md`,
Sect. 2) into the (empty) environment and makes the new constants known to the elaborator.
-/

public section

namespace Lean.Elab.Cubical
open Command

@[extern "lean_kernel_init_cubical"]
private opaque kernelInitCubical (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment

/-- Replaces the environment by the result of a kernel command that only adds constants. -/
def applyKernelCommand (f : Kernel.Environment → Except Kernel.Exception Kernel.Environment) :
    CoreM Unit := do
  let env ← getEnv
  let kenv := env.toKernelEnv
  match f kenv with
  | .error ex => throwKernelException ex
  | .ok kenv' =>
    let newConsts := kenv'.constants.foldStage2 (fun acc n _ =>
      if (kenv.find? n).isSome then acc else acc.push n) #[]
    setEnv (env.setKernelEnvAddingConsts kenv' newConsts)

@[builtin_command_elab Parser.Command.init_cubical] def elabInitCubical : CommandElab := fun _ =>
  liftCoreM do
    if (← getEnv).isCubical then
      throwError "`init_cubical`: the environment is already cubical"
    let env ← getEnv
    unless env.header.moduleNames.isEmpty && env.constants.foldStage2 (fun n _ _ => n + 1) 0 == 0 do
      throwError "`init_cubical` requires an environment without any constant (a cubical development \
        must start with `prelude` and must not import `Init`)"
    applyKernelCommand kernelInitCubical

@[builtin_command_elab Parser.Command.init_cubical_glue] def elabInitCubicalGlue : CommandElab := fun _ =>
  liftCoreM do
    unless (← getEnv).isCubical do
      throwError "`init_cubical_glue` requires a cubical environment (run `init_cubical` first)"
    throwError "`init_cubical_glue` is not supported by this kernel yet"

@[builtin_command_elab Parser.Command.cubicalReduce] def elabCubicalReduce : CommandElab := fun stx =>
  withoutModifyingEnv <| runTermElabM fun _ => Term.withDeclName `_reduce do
    let e ← Term.elabTerm stx[1] none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← Term.levelMVarToParam (← instantiateMVars e)
    logInfoAt stx[0] (← Meta.reduce e (explicitOnly := true) (skipProofs := true) (skipTypes := true))

end Lean.Elab.Cubical
