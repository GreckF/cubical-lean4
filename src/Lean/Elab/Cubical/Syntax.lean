/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

prelude
public import Lean.Parser.Command

/-!
# Surface syntax of cubical mode

The cubical library cannot define notation itself (`syntax`/`macro` need `Init`), so the cubical
syntax is builtin. All term- and command-level parsers fail outside cubical environments.

* cofibrations (category `cofib`): `r = s` (with `0`/`1` for the endpoints), `φ ∧ ψ`, `φ ∨ ψ`,
  `∀ i, φ`, `(φ)`, and any term of type `F` as an atom;
* systems `[ φ ↦ u, ψ ↦ v ]` (partial elements) and `A [ φ ↦ u ]` (`Sub A φ u`);
* `a ≡ b` (non-dependent paths);
* commands `init_cubical` and `init_cubical_glue`.
-/

public section

namespace Lean.Parser

/-- Fails unless the environment is cubical. -/
def whenCubical : Parser → Parser := withFn fun f c s =>
  if c.env.isCubical then f c s else s.mkUnexpectedError "cubical syntax outside of cubical mode"

/-- `cofib` is the syntax category of cofibrations (`doc/cubical/DESIGN.md`, Sect. 2.2). -/
meta def Category.cofib : Category := {}

@[inline] def cofibParser (rbp : Nat := 0) : Parser :=
  categoryParser `cofib rbp

namespace Cofib

/-- A parenthesized cofibration. -/
def paren := leading_parser
  "(" >> withoutPosition cofibParser >> ")"
/-- `r = s` for interval terms `r`, `s` (`0`, `1` denote the endpoints), or an atom `φ : F`. -/
def eq := leading_parser:maxPrec
  notFollowedBy "(" "parenthesis" >> termParser maxPrec >> optional (" = " >> termParser maxPrec)
/-- Conjunction of cofibrations. -/
def and := trailing_parser:35:36
  " ∧ " >> cofibParser 35
/-- Disjunction of cofibrations. -/
def or := trailing_parser:30:31
  " ∨ " >> cofibParser 30
/-- `∀ i, φ`: the cofibration `φ` holds for all `i`. -/
def «forall» := leading_parser:leadPrec
  "∀ " >> ident >> ", " >> cofibParser

end Cofib

builtin_initialize
  registerBuiltinParserAttribute `builtin_cofib_parser ``Category.cofib
  addBuiltinLeadingParser `cofib ``Cofib.paren Cofib.paren 1000
  addBuiltinLeadingParser `cofib ``Cofib.eq Cofib.eq 1000
  addBuiltinLeadingParser `cofib ``Cofib.forall Cofib.forall 1000
  addBuiltinTrailingParser `cofib ``Cofib.and Cofib.and 1000
  addBuiltinTrailingParser `cofib ``Cofib.or Cofib.or 1000

namespace Term

/-- A branch `φ ↦ u` of a system. -/
def sysBranch := leading_parser
  cofibParser >> " ↦ " >> termParser

/--
A system `[ φ₁ ↦ u₁, …, φₙ ↦ uₙ ]`: the partial element on `φ₁ ∨ … ∨ φₙ` given by the branches,
which must agree on their overlaps. `[]` is the empty system on `F.bot`.
-/
@[builtin_term_parser] def cubicalSystem := leading_parser:leadPrec
  whenCubical ("[" >> withoutPosition (sepBy sysBranch ", ") >> "]")

/-- `A [ φ ↦ u, … ]` is the type `Sub A φ [ φ ↦ u, … ]` of elements of `A` that are `u` on `φ`. -/
@[builtin_term_parser] def cubicalSub := trailing_parser:leadPrec:leadPrec
  whenCubical (" [" >> withoutPosition (sepBy1 sysBranch ", ") >> "]")

/-- `a ≡ b` is the type of paths from `a` to `b` (`PathP (fun _ => A) a b`). -/
@[builtin_term_parser] def cubicalPath := trailing_parser:50:51
  whenCubical (" ≡ " >> termParser 51)

end Term

namespace Command

/-- Installs the cubical primitives (`doc/cubical/DESIGN.md`, Sect. 2) into an empty environment. -/
@[builtin_command_parser] def «init_cubical» := leading_parser
  "init_cubical"

/--
Installs `Glue` (`doc/cubical/DESIGN.md`, Sect. 5) once the cubical prelude has defined the
notions of equivalence it refers to.
-/
@[builtin_command_parser] def «init_cubical_glue» := leading_parser
  "init_cubical_glue"

/-- `#reduce e` in cubical mode (the usual `#reduce` syntax is declared in `Init`). -/
@[builtin_command_parser] def cubicalReduce := leading_parser
  whenCubical ("#reduce " >> termParser)

end Command

end Lean.Parser
