/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Cartesian cubical type theory (ABCFHL): primitives, cofibrations, restrictions and
the extension interface used by the Glue (`cubical_glue.cpp`) and HIT (`cubical_hit.cpp`)
parts of the kernel. See `doc/cubical/DESIGN.md`, Sects. 2 and 3.
*/
#pragma once
#include <memory>
#include <vector>
#include <functional>
#include "util/lbool.h"
#include "kernel/environment.h"

namespace lean {
class type_checker;

/* ---------------------------------------------------------------------------------------------
   Primitives (DESIGN Sect. 2)
   --------------------------------------------------------------------------------------------- */
enum class cubical_prim {
    None,
    SSet, I, I0, I1,
    F, FEq, FTop, FBot, FAnd, FOr, FForall,
    IsOne, IsOneOne, IsOneInl, IsOneInr, IsOneFst, IsOneSnd, IsOnePair,
    Partial, PartialP, Sys, Absurd,
    Sub, InS, OutS,
    PathP, PathPLam, PathPApp,
    Coe, Hcom
};

/* `cubical_prim::None` if `n` is not the name of a kernel cubical primitive. */
cubical_prim get_cubical_prim(name const & n);
name const & get_cubical_prim_name(cubical_prim p);
/* `cubical_prim::None` unless `e` is a (possibly applied) primitive constant. */
cubical_prim get_cubical_prim_head(expr const & e);
inline bool is_cubical_prim_head(expr const & e, cubical_prim p) { return get_cubical_prim_head(e) == p; }
/* `e` is `Cubical.SSet.{l}`. */
bool is_sset(expr const & e);
level const & sset_level(expr const & e);

/* Builders. Level arguments are the universe parameter of the primitive. */
expr mk_cubical_const(cubical_prim p, levels const & ls = levels());
expr mk_sset(level const & l);
expr mk_interval_type();            // I
expr mk_i0();
expr mk_i1();
expr mk_cofib_type();               // F
expr mk_cof_eq(expr const & r, expr const & s);
expr mk_cof_top();
expr mk_cof_bot();
expr mk_cof_and(expr const & a, expr const & b);
expr mk_cof_or(expr const & a, expr const & b);
expr mk_isone(expr const & phi);
expr mk_isone_one();
/* `fun (_ : IsOne phi) => a` */
expr mk_const_partial(expr const & phi, expr const & a);
expr mk_coe(level const & u, expr const & line, expr const & r, expr const & s, expr const & a);
expr mk_hcom(level const & u, expr const & A, expr const & r, expr const & s, expr const & phi,
             expr const & tube, expr const & cap);
expr mk_inS(level const & u, expr const & A, expr const & phi, expr const & a);
expr mk_outS(level const & u, expr const & A, expr const & phi, expr const & partial, expr const & x);
/* `@sys.{u} phi psi A a b` */
expr mk_sys(level const & u, expr const & phi, expr const & psi, expr const & A, expr const & a, expr const & b);
expr mk_absurd(level const & u, expr const & A);
expr mk_pathp(level const & u, expr const & A, expr const & a, expr const & b);
expr mk_path_lam(level const & u, expr const & A, expr const & f);
expr mk_path_app(level const & u, expr const & A, expr const & a, expr const & b, expr const & p, expr const & r);
/* Heterogeneous composition (DESIGN 2.4):
   `com line r s tube cap := hcom (line s) r s (fun i o => coe line i s (tube i o)) (inS (coe line r s cap))`.
   `cap : line r` is a plain value (not a `Sub`). All arguments must be closed terms (no loose bvars). */
expr mk_com(level const & u, expr const & line, expr const & r, expr const & s, expr const & phi,
            expr const & tube, expr const & cap);
/* `line t` with head beta when `line` is a lambda. */
expr app_line(expr const & line, expr const & t);
/* `fun (x : I) => e[x]` abstracting the free variable `x`. */
expr mk_interval_lambda(expr const & x, expr const & e, name const & n = name("i"));

/* For a fibrant type `A : Type u` (= `Sort (u+1)`): the predecessor `u` of the sort level `l`. */
optional<level> dec_level(level const & l);

/* ---------------------------------------------------------------------------------------------
   Cofibrations (DESIGN 2.2)
   An `interval_subst` is an idempotent substitution from interval fvars to `i0`, `i1` or other
   interval fvars (union-find, stored fully resolved). A clause is such a substitution (its solved
   equations) together with opaque cofibration atoms (neutral terms of type `F`).
   --------------------------------------------------------------------------------------------- */
class interval_subst {
    std::vector<std::pair<expr, expr>> m_map;
public:
    bool empty() const { return m_map.empty(); }
    std::vector<std::pair<expr, expr>> const & entries() const { return m_map; }
    optional<expr> find(expr const & fvar) const;
    /* Representative of an interval term in whnf (`i0`, `i1`, an fvar, or anything else). */
    expr resolve(expr const & e) const;
    /* Add `r = s`, returns false if it makes the substitution inconsistent (`i0 = i1`). */
    bool add(expr const & r, expr const & s);
    /* Apply to all free variables of `e`. */
    expr apply(expr const & e) const;
    bool mentions(expr const & fvar) const;
};

struct cofib_clause {
    interval_subst    m_eqs;
    std::vector<expr> m_atoms;
    bool is_trivial() const { return m_eqs.empty() && m_atoms.empty(); }
};

/* Disjunctive normal form. Empty: `F.bot`. A single trivial clause: `F.top`. */
struct cofib_dnf {
    std::vector<cofib_clause> m_clauses;
    bool is_bot() const { return m_clauses.empty(); }
    bool is_top() const { return m_clauses.size() == 1 && m_clauses[0].is_trivial(); }
};
typedef std::shared_ptr<cofib_dnf const> cofib_dnf_ptr;

expr clause_to_expr(cofib_clause const & c);
expr dnf_to_expr(cofib_dnf const & d);

/* Restriction (DESIGN 2.3): an interval substitution plus assumed atoms. */
struct cubical_restriction {
    interval_subst    m_subst;
    std::vector<expr> m_atoms;
    bool empty() const { return m_subst.empty() && m_atoms.empty(); }
};

/* ---------------------------------------------------------------------------------------------
   Extension interface (hooks for K2 = Glue/universe and K3 = HITs/indexed families).

   Extensions are registered once at initialization (`register_cubical_extension`, typically from
   `initialize_cubical_hit` / `initialize_cubical_glue`) and are consulted only when the
   environment is cubical. Every hook may be `nullptr`. Hooks run with the type checker's current
   restriction and local context; they may call the public `type_checker` API (whnf, infer,
   is_def_eq, cofibration queries, ...). A hook that creates free variables must restore the local
   context (e.g. `flet<local_ctx> s(tc.lctx(), tc.lctx())`). Reducts must not contain the fresh
   variables a hook received (`x` in `cubical_coe_args`).
   --------------------------------------------------------------------------------------------- */

/* `coe.{u} line r s a` where `r` and `s` are not equal under the restriction.
   `x` is a fresh interval fvar (declared in `tc.lctx()`), `line_x = whnf (line x)`. */
struct cubical_coe_args {
    level u;
    expr  line;
    expr  x;
    expr  line_x;
    expr  r, s, a;
};

/* `@hcom.{u} A r s phi tube cap` where `r ≠ s` and `phi ≠ ⊤` under the restriction.
   `A_whnf = whnf A`. */
struct cubical_hcom_args {
    level u;
    expr  A;
    expr  A_whnf;
    expr  r, s, phi, tube, cap;
};

struct cubical_extension {
    char const * m_name = "";
    /* The extension owns the Kan operations of this inductive type (HITs, indexed families): the
       generic K1 rules for inductive types are then not applied to it. */
    bool (*m_claims_inductive)(environment const & env, name const & I) = nullptr;
    /* One reduction step for an application `e` whose head is a constant that is not a K1
       primitive (path constructor boundaries, `T.hcom r r`, `T.transpX p r r x`, `Glue` with
       `phi = ⊤`, `unglue (glue ...)`, ...). */
    optional<expr> (*m_whnf_core_step)(type_checker & tc, expr const & e) = nullptr;
    /* Recursor applications that the ordinary iota rule does not reduce
       (`T.rec ... (T.hcom ...)`, `T.rec ... (T.transpX ...)`, ...). */
    optional<expr> (*m_reduce_rec)(type_checker & tc, expr const & e) = nullptr;
    /* Type-directed `coe` / `hcom`. Called before the K1 rules for Pi, PathP, structures and
       inductives (but after the generic `r = s` / `phi = ⊤` rules). */
    optional<expr> (*m_coe)(type_checker & tc, cubical_coe_args const & args) = nullptr;
    optional<expr> (*m_hcom)(type_checker & tc, cubical_hcom_args const & args) = nullptr;
    /* Extra conversion rules (e.g. Glue eta). Called on whnf'd terms after the K1 rules failed. */
    lbool (*m_is_def_eq)(type_checker & tc, expr const & t, expr const & s) = nullptr;
    /* Extra typing side conditions in checking (not infer-only) mode, called for each
       application `e` with a constant head after its type has been inferred.
       Throw a `kernel_exception` to reject. */
    void (*m_check_app)(type_checker & tc, expr const & e) = nullptr;
};

void register_cubical_extension(cubical_extension const & ext);
std::vector<cubical_extension> const & get_cubical_extensions();

void initialize_cubical();
void finalize_cubical();
}
