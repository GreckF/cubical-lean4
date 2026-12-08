/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Meta.ExprDefEq

public section

namespace Lean.Meta.Cubical

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Meta.cubicalIsDefEq?`. -/
@[export lean_cubical_meta_is_def_eq]
def isDefEqImpl (_t _s : Expr) : MetaM LBool :=
  return .undef

end Lean.Meta.Cubical
