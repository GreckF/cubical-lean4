/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Higher inductive types and inductive families in cubical mode (doc/cubical/DESIGN.md, Sect. 4).
*/
#pragma once
#include "kernel/environment.h"
#include "kernel/type_checker.h"
#include "kernel/cubical.h"

namespace lean {
/* `T.hcom`, `T.transpX`, `c.boundary`. */
name mk_hit_hcom_name(name const & T);
name mk_hit_transpX_name(name const & T);
name mk_boundary_name(name const & c);

/* If `T` is an inductive type with kernel-installed formal operations (a HIT or an inductive family
   in cubical mode), return its `inductive_val`. Recognised by the axiom `T.hcom`: axioms cannot be
   added by users in cubical mode. */
optional<inductive_val> get_formal_kan_inductive(environment const & env, name const & T);

/* If `c` is a path constructor, return the name of its boundary definition `c.boundary`. A
   constructor is a path constructor iff the computation rule of its recursor ends in `outS`, so the
   registry is derived from kernel-installed constants only. */
optional<name> get_path_ctor_boundary(environment const & env, name const & c);

/* ---------------------------------------------------------------------------------------------
   Reduction rules, registered with the type checker as a `cubical_extension` by
   `initialize_cubical_hit` (and therefore only used in cubical mode).
   --------------------------------------------------------------------------------------------- */

/* One `whnf_core` step for applications headed by HIT-generated constants:
   - `c ps δ r⃗ ↦ c.boundary ps δ r⃗ IsOne.one` when `φ[r⃗] ≡ F.top` (path constructor `c`);
   - `T.hcom ps ix r r u cap ↦ outS cap`, `T.hcom ps ix r s u cap ↦ u s IsOne.one` when `φ ≡ F.top`;
   - `T.transpX ps q⃗ r r x ↦ x`.
   The recursor rules on `T.hcom`/`T.transpX` are ordinary `recursor_rule`s of `T.rec`. */
optional<expr> hit_whnf_core_step(type_checker & tc, expr const & e);

/* `hcom {A} r s {φ} u cap` where `A` is in whnf with head an inductive with formal operations:
   returns `T.hcom ps ix r s φ u cap`. */
optional<expr> hit_hcom(type_checker & tc, expr const & A, expr const & r, expr const & s, expr const & phi,
                        expr const & u, expr const & cap);

/* `coe A r s a` where `x` is a fresh interval free variable of `tc`'s local context and `Ax` is the
   whnf of `A x`, an application of an inductive with formal operations (DESIGN 4.4, 4.5). */
optional<expr> hit_coe(type_checker & tc, expr const & x, expr const & Ax, expr const & r, expr const & s,
                       expr const & a);

/* ---------------------------------------------------------------------------------------------
   Used by `inductive.cpp` while checking a declaration.
   --------------------------------------------------------------------------------------------- */

/* While a HIT declaration is being checked, its earlier path constructors are axioms of a scratch
   environment; this scope registers them (thread-local) so that their boundaries reduce. */
class pending_path_ctors_scope {
    name_map<name> * m_saved;
    name_map<name>   m_map;
public:
    pending_path_ctors_scope();
    ~pending_path_ctors_scope();
    void add(name const & c, name const & boundary) { m_map.insert(c, boundary); }
};

void initialize_cubical_hit();
void finalize_cubical_hit();
}
