/*
Copyright (c) 2013-14 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Author: Leonardo de Moura
*/
#pragma once
#include <unordered_set>
#include <memory>
#include <utility>
#include <algorithm>
#include "runtime/flet.h"
#include "util/lbool.h"
#include "util/name_set.h"
#include "util/name_generator.h"
#include "kernel/environment.h"
#include "kernel/local_ctx.h"
#include "kernel/expr_maps.h"
#include "kernel/cubical.h"

namespace lean {
/** \brief Lean Type Checker. It can also be used to infer types, check whether a
    type \c A is convertible to a type \c B, etc. */
class type_checker {
public:
    class state {
        typedef expr_map<expr> infer_cache;
        typedef lean::unordered_set<expr_pair, expr_pair_hash, expr_pair_eq> expr_pair_set;
    public:
        /* Caches whose content depends on the restriction (cubical mode, DESIGN 2.3). They are
           replaced by fresh ones while a restriction is active. */
        struct caches {
            infer_cache               m_infer_type[2];
            expr_map<expr>            m_whnf_core;
            expr_map<expr>            m_whnf;
            /* Positive and negative caches for `is_def_eq`. Since kernel expressions contain no
               metavariables and free variables are globally unique with fixed types, the result of
               `is_def_eq` is a function of its two arguments (and the restriction), so both results can
               be cached and shared across calls. We intentionally use plain pair sets (not an
               equivalence-closure/union-find structure): `is_def_eq` is a sound but incomplete
               semi-decision procedure and is therefore not transitive, so taking a transitive closure of
               successful pairs would make its result depend on evaluation order. */
            expr_pair_set             m_success;
            expr_pair_set             m_failure;
            expr_map<cofib_dnf_ptr>   m_cofib;
        };
        caches                    m_c;
    private:
        environment               m_env;
        name_generator            m_ngen;
        expr_map<expr>            m_unfold;
        friend type_checker;
    public:
        state(environment const & env);
        environment & env() { return m_env; }
        environment const & env() const { return m_env; }
        name_generator & ngen() { return m_ngen; }
    };
private:
    bool                      m_st_owner;
    state *                   m_st;
    diagnostics *             m_diag;
    local_ctx                 m_lctx;
    definition_safety         m_definition_safety;
    /*
    `m_eager_reduce` is set to true whenever we are type checking an application argument that has been
    wrapped with `eagerReduce`.
    */
    bool                      m_eager_reduce = false;
    /* When `m_lparams != nullptr, the `check` method makes sure all level parameters
       are in `m_lparams`. */
    names const *             m_lparams;
    /* Cubical mode (`env.is_cubical()`), fixed at construction. */
    bool                      m_cubical;
    /* `!m_restr.empty()` */
    bool                      m_restricted = false;
    cubical_restriction       m_restr;
    /* Cubical mode: `Sort l` with `l` equal to this level is accepted by `check` (used to check the
       kernel-generated recursor types, whose motive lives in `Sort u`). */
    optional<level>           m_allowed_sort;
    class restriction_scope;

    expr ensure_sort_core(expr e, expr const & s);
    expr whnf_core_cached(expr const & e, bool cheap_rec, bool cheap_proj, bool cache);
    expr ensure_pi_core(expr e, expr const & s);
    void check_level(level const & l);
    expr infer_fvar(expr const & e);
    expr infer_lit(expr const & e);
    expr infer_constant(expr const & e, bool infer_only);
    expr infer_lambda(expr const & e, bool infer_only);
    expr infer_pi(expr const & e, bool infer_only);
    expr infer_app(expr const & e, bool infer_only);
    expr infer_proj(expr const & e, bool infer_only);
    expr infer_let(expr const & e, bool infer_only);
    expr infer_type_core(expr const & e, bool infer_only);
    expr infer_type(expr const & e);

    enum class reduction_status { Continue, DefUnknown, DefEqual, DefDiff };
    optional<expr> inductive_reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj);
    optional<expr> reduce_recursor(expr const & e, bool cheap_rec, bool cheap_proj);
    optional<expr> reduce_proj_core(expr c, name const & sname, size_t idx);
    optional<expr> reduce_proj(expr const & e, bool cheap_rec, bool cheap_proj);
    expr whnf_fvar(expr const & e, bool cheap_rec, bool cheap_proj);
    optional<constant_info> is_delta(expr const & e) const;
    optional<expr> unfold_definition_core(expr const & e);

    bool is_def_eq_binding(expr t, expr s);
    bool is_def_eq(level const & l1, level const & l2);
    bool is_def_eq(levels const & ls1, levels const & ls2);
    lbool quick_is_def_eq(expr const & t, expr const & s);
    lbool is_def_eq_offset(expr const & t, expr const & s);
    bool is_def_eq_args(expr t, expr s);
    optional<expr> eta_expand_iota_reduce_recursor(expr const & s);
    bool try_eta_expansion_core(expr const & t, expr const & s);
    bool try_eta_expansion(expr const & t, expr const & s) {
        return try_eta_expansion_core(t, s) || try_eta_expansion_core(s, t);
    }
    bool try_eta_struct_core(expr const & t, expr const & s);
    bool try_eta_struct(expr const & t, expr const & s) {
        return try_eta_struct_core(t, s) || try_eta_struct_core(s, t);
    }
    lbool try_string_lit_expansion_core(expr const & t, expr const & s);
    lbool try_string_lit_expansion(expr const & t, expr const & s);
    bool is_def_eq_app(expr const & t, expr const & s);
    lbool is_def_eq_proof_irrel(expr const & t, expr const & s);
    bool is_unit_like(expr const & t);
    bool is_def_eq_unit_like(expr const & t, expr const & s);
    bool failed_before(expr const & t, expr const & s) const;
    void cache_failure(expr const & t, expr const & s);
    bool succeeded_before(expr const & t, expr const & s) const;
    void cache_success(expr const & t, expr const & s);
    reduction_status lazy_delta_reduction_step(expr & t_n, expr & s_n);
    lbool lazy_delta_reduction(expr & t_n, expr & s_n);
    bool lazy_delta_proj_reduction(expr & t_n, expr & s_n, name const & sname, nat const & idx);
    bool is_def_eq_core(expr const & t, expr const & s);
    /** \brief Like \c check, but ignores undefined universes */
    expr check_ignore_undefined_universes(expr const & e);
    optional<expr> try_unfold_proj_app(expr const & e);

    template<typename F> optional<expr> reduce_bin_nat_op(F const & f, expr const & e, bool check_size = false);
    template<typename F> optional<expr> reduce_bin_nat_pred(F const & f, expr const & e);
    optional<expr> reduce_pow(expr const & e);
    optional<expr> reduce_shiftLeft(expr const & e);
    optional<expr> reduce_nat(expr const & e);

    /* Cubical mode (implemented in cubical.cpp) */
    expr infer_pi_cubical(buffer<expr> const & sorts, expr const & s);
    void check_sort_cubical(expr const & e);
    void check_constant_cubical(constant_info const & info, levels const & ls);
    void check_app_cubical(expr const & e);
    lbool is_def_eq_isone_irrel(expr const & t, expr const & s);
    lbool is_def_eq_cubical_eta(expr const & t, expr const & s);
    optional<expr> cubical_reduce_rec(expr const & e);
    cofib_dnf_ptr cofib_normalize_core(expr const & e);
    void cofib_normalize_rec(expr const & e, cofib_dnf & r);
    optional<expr> coe_typed(levels const & ls, expr const & line, expr const & r, expr const & s, expr const & a);
    optional<expr> hcom_typed(levels const & ls, expr const & A, expr const & r, expr const & s, expr const & phi,
                              expr const & tube, expr const & cap);
    optional<expr> coe_inductive(level const & u, expr const & line, expr const & x, expr const & line_x,
                                 expr const & r, expr const & s, expr const & a);
    optional<expr> hcom_inductive(level const & u, expr const & A, expr const & A_whnf, expr const & r, expr const & s,
                                  expr const & phi, expr const & tube, expr const & cap);
    optional<expr> to_cnstr_app(expr const & e, name const & I, buffer<expr> & args, name & cnstr);
public:
    type_checker(environment const & env, local_ctx const & lctx, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe);
    type_checker(environment const & env, diagnostics * diag = nullptr, definition_safety ds = definition_safety::safe):type_checker(env, local_ctx(), diag, ds) {}
    type_checker(type_checker const &) = delete;
    ~type_checker();

    environment const & env() const { return m_st->m_env; }

    /** \brief Return the type of \c t.
        It does not check whether the input expression is type correct or not.
        The contract is: IF the input expression is type correct, then the inferred
        type is correct.
        Throw an exception if a type error is found. */
    expr infer(expr const & t) { return infer_type(t); }

    /** \brief Type check the given expression, and return the type of \c t.
        Throw an exception if a type error is found.  */
    expr check(expr const & t, names const & ps);
    /** \brief Like \c check, but ignores undefined universes */
    expr check(expr const & t) { return check_ignore_undefined_universes(t); }

    /** \brief Return true iff t is definitionally equal to s. */
    bool is_def_eq(expr const & t, expr const & s);
    /** \brief Return true iff t is a proposition. */
    bool is_prop(expr const & t);
    /** \brief Return the weak head normal form of \c t. */
    expr whnf(expr const & t);
    /** \brief Return a Sort if \c t is convertible to Sort. Throw an exception otherwise.
        The argument \c s is used when reporting errors. */
    expr ensure_sort(expr const & t, expr const & s);
    /** \brief Return a Sort if \c t is convertible to Sort. Throw an exception otherwise. */
    expr ensure_sort(expr const & t) { return ensure_sort(t, t); }
    /** \brief Mare sure type of \c e is a sort, and return it. Throw an exception otherwise. */
    expr ensure_type(expr const & e) { return ensure_sort(infer(e), e); }

    /**
       \brief Helper function for computing the weak head normal form.
       It applies all reductions but delta-reduction (unfolding definitions).
       If `cheap_rec = true`, then it uses `whnf_core` at the major premise of recursors instead of `whnf`.
       If `cheap_proj = true`, then it uses `whnf_core` at `s` when trying to reduce projections `s.i` instead of `whnf`.
    */
    expr whnf_core(expr const & e, bool cheap_rec = false, bool cheap_proj = false);
    expr whnf_core_cheap(expr const & e) {
        return whnf_core(e, true, true);
    }
    optional<expr> unfold_definition(expr const & e);

    /* ------------------------------------------------------------------------------------------
       Cubical mode API (DESIGN Sect. 2; implemented in cubical.cpp). Also used by the extensions
       registered with `register_cubical_extension`.
       ------------------------------------------------------------------------------------------ */
    bool is_cubical() const { return m_cubical; }
    /* Accept `Sort l` in `check` although `l` may be zero (recursor motives, see `check_constant_cubical`
       for the instantiation check). */
    void allow_sort(level const & l) { m_allowed_sort = l; }
    local_ctx & lctx() { return m_lctx; }
    name_generator & ngen() { return m_st->m_ngen; }
    /* Declare a fresh local in `lctx()` (the caller restores the local context). */
    expr mk_fresh_local(name const & n, expr const & type, binder_info bi = mk_binder_info()) {
        return m_lctx.mk_local_decl(m_st->m_ngen, n, type, bi);
    }
    /* Like `ensure_sort`, but also accepts `Cubical.SSet.{l}` in cubical mode. */
    expr ensure_sort_or_sset(expr const & t, expr const & s);
    /* Universe `u` such that `infer A` is `Type u`, if any. */
    optional<level> kan_level(expr const & A);
    /* Interval terms: whnf under the restriction, and equality under the restriction. */
    expr interval_whnf(expr const & r) { return whnf(r); }
    bool interval_eq(expr const & r, expr const & s);
    /* Cofibrations, all under the current restriction. */
    cofib_dnf_ptr cofib_normalize(expr const & phi);
    bool cofib_is_top(expr const & phi) { return cofib_normalize(phi)->is_top(); }
    bool cofib_is_bot(expr const & phi) { return cofib_normalize(phi)->is_bot(); }
    bool cofib_entails(expr const & phi, expr const & psi);
    bool cofib_equiv(expr const & phi, expr const & psi) { return cofib_entails(phi, psi) && cofib_entails(psi, phi); }
    /* Run `fn` once for each DNF clause of `phi`, with the restriction extended by that clause
       (and fresh restriction-dependent caches); stops and returns false as soon as `fn` does.
       `fn` receives the clause as a cofibration term. */
    bool for_each_clause(expr const & phi, std::function<bool(expr const &)> const & fn);
    /* `t ≡ s` under each clause of `phi`. */
    bool is_def_eq_under(expr const & phi, expr const & t, expr const & s);
    /* One step of the cubical reduction rules (primitives and extension hooks) at the head of `e`.
       Returns `none` if no rule applies. */
    optional<expr> cubical_whnf_core_step(expr const & e);
};

void initialize_type_checker();
void finalize_type_checker();
}
