/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Elab.Inductive

public section

namespace Lean.Elab.Cubical
open Meta

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalElabCtorType`. -/
@[export lean_cubical_elab_ctor_type]
def elabCtorTypeImpl (_indFVar : Expr) (type : Expr) : MetaM Expr :=
  return type

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalFinalizeCtorType`. -/
@[export lean_cubical_finalize_ctor_type]
def finalizeCtorTypeImpl (_levelNames : List Name) (_params : Array Expr) (type : Expr) : MetaM Expr :=
  return type

set_option compiler.ignoreBorrowAnnotation true in
/-- Implementation of `Lean.Elab.Command.cubicalMkAuxConstructions`. -/
@[export lean_cubical_mk_aux_constructions]
def mkAuxConstructionsImpl (_declNames : Array Name) : MetaM Unit :=
  return

end Lean.Elab.Cubical
