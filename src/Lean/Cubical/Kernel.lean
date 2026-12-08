/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Environment

public section

/-!
# Kernel entry points of the cubical mode

See `doc/cubical/DESIGN.md`, Sects. 2 and 3. The kernel side is implemented in
`src/kernel/cubical.cpp`.
-/

namespace Lean.Kernel

@[extern "lean_kernel_init_cubical"]
private opaque Environment.initCubicalCore (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment

/--
Installs the cubical primitives (`Cubical.I`, `Cubical.coe`, ...) and switches the kernel to cubical
mode (`cubicalInit = true`). The environment must not contain any constant.
-/
def Environment.initCubical (env : Kernel.Environment) : Except Kernel.Exception Kernel.Environment :=
  if env.constants.map₁.isEmpty && env.constants.map₂.isEmpty then
    initCubicalCore env
  else
    .error <| .other "`init_cubical` requires an environment without any constant (a cubical development must not import `Init`)"

/--
One step of the kernel's cubical reduction rules (primitives, Kan operations and the rules of
registered kernel extensions) at the head of `e`, or `none` if no rule applies. `e` must not contain
metavariables in positions the rules inspect (the result is `none` if it contains any).
-/
@[extern "lean_cubical_whnf_core_step"]
opaque cubicalWhnfCoreStep (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option Expr

/--
Normal form of the cofibration `φ : Cubical.F`: a disjunction of conjunctions of equations
`Cubical.F.eq r s` (solved form) and opaque atoms, or `Cubical.F.bot` / `Cubical.F.top`.
`none` if the environment is not cubical or `φ` contains metavariables.
-/
@[extern "lean_cubical_cofib_normalize"]
opaque cubicalCofibNormalize (env : Kernel.Environment) (lctx : LocalContext) (φ : Expr) : Option Expr

/-- Whether the cofibration `φ` entails `ψ` (`false` if undecided, e.g. in the presence of metavariables). -/
@[extern "lean_cubical_cofib_entails"]
opaque cubicalCofibEntails (env : Kernel.Environment) (lctx : LocalContext) (φ ψ : Expr) : Bool

end Lean.Kernel
