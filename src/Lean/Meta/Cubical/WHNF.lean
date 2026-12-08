/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.WHNF

public section

namespace Lean.Meta.Cubical

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Meta.cubicalWhnfCoreStep?`. -/
@[export lean_cubical_meta_whnf_core_step]
def whnfCoreStepImpl (_e : Expr) : MetaM (Option Expr) :=
  return none

end Lean.Meta.Cubical
