/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Cartesian cubical type theory (ABCFHL) in the kernel. See `doc/cubical/DESIGN.md`, Sects. 2 and 3.
*/
#include <algorithm>
#include <unordered_map>
#include <utility>
#include <vector>
#include "runtime/flet.h"
#include "runtime/sstream.h"
#include "util/name_generator.h"
#include "kernel/cubical.h"
#include "kernel/type_checker.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"
#include "kernel/abstract.h"
#include "kernel/replace_fn.h"
#include "kernel/find_fn.h"
#include "kernel/inductive.h"
#include "kernel/local_ctx.h"

namespace lean {
/* ---------------------------------------------------------------------------------------------
   Primitive names
   --------------------------------------------------------------------------------------------- */
static constexpr unsigned g_num_prims = static_cast<unsigned>(cubical_prim::Hcom) + 1;
static std::vector<name> * g_prim_names = nullptr;
static std::vector<expr> * g_prim_consts = nullptr;
static std::unordered_map<name, cubical_prim, name_hash_fn, name_eq_fn> * g_prim_map = nullptr;
static std::vector<cubical_extension> * g_extensions = nullptr;
static name * g_cubical_ns = nullptr;
static name * g_nat = nullptr;
static name * g_string = nullptr;

static unsigned idx(cubical_prim p) { return static_cast<unsigned>(p); }

cubical_prim get_cubical_prim(name const & n) {
    auto it = g_prim_map->find(n);
    return it == g_prim_map->end() ? cubical_prim::None : it->second;
}

name const & get_cubical_prim_name(cubical_prim p) { return (*g_prim_names)[idx(p)]; }

cubical_prim get_cubical_prim_head(expr const & e) {
    expr const & f = get_app_fn(e);
    if (!is_constant(f)) return cubical_prim::None;
    return get_cubical_prim(const_name(f));
}

bool is_sset(expr const & e) {
    return is_constant(e) && const_name(e) == get_cubical_prim_name(cubical_prim::SSet) && !is_nil(const_levels(e));
}

level const & sset_level(expr const & e) {
    lean_assert(is_sset(e));
    return head(const_levels(e));
}

expr mk_cubical_const(cubical_prim p, levels const & ls) {
    if (is_nil(ls)) return (*g_prim_consts)[idx(p)];
    return mk_const(get_cubical_prim_name(p), ls);
}
static expr mk_prim(cubical_prim p, level const & u) { return mk_const(get_cubical_prim_name(p), levels(u)); }

expr mk_sset(level const & l) { return mk_prim(cubical_prim::SSet, l); }
expr mk_interval_type() { return mk_cubical_const(cubical_prim::I); }
expr mk_i0() { return mk_cubical_const(cubical_prim::I0); }
expr mk_i1() { return mk_cubical_const(cubical_prim::I1); }
expr mk_cofib_type() { return mk_cubical_const(cubical_prim::F); }
expr mk_cof_eq(expr const & r, expr const & s) { return mk_app(mk_cubical_const(cubical_prim::FEq), r, s); }
expr mk_cof_top() { return mk_cubical_const(cubical_prim::FTop); }
expr mk_cof_bot() { return mk_cubical_const(cubical_prim::FBot); }
expr mk_cof_and(expr const & a, expr const & b) { return mk_app(mk_cubical_const(cubical_prim::FAnd), a, b); }
expr mk_cof_or(expr const & a, expr const & b) { return mk_app(mk_cubical_const(cubical_prim::FOr), a, b); }
expr mk_isone(expr const & phi) { return mk_app(mk_cubical_const(cubical_prim::IsOne), phi); }
expr mk_isone_one() { return mk_cubical_const(cubical_prim::IsOneOne); }
expr mk_const_partial(expr const & phi, expr const & a) { return mk_lambda("o", mk_isone(phi), a); }

expr mk_coe(level const & u, expr const & line, expr const & r, expr const & s, expr const & a) {
    return mk_app({mk_prim(cubical_prim::Coe, u), line, r, s, a});
}
expr mk_hcom(level const & u, expr const & A, expr const & r, expr const & s, expr const & phi,
             expr const & tube, expr const & cap) {
    return mk_app({mk_prim(cubical_prim::Hcom, u), A, r, s, phi, tube, cap});
}
expr mk_inS(level const & u, expr const & A, expr const & phi, expr const & a) {
    return mk_app(mk_prim(cubical_prim::InS, u), A, phi, a);
}
expr mk_outS(level const & u, expr const & A, expr const & phi, expr const & partial, expr const & x) {
    return mk_app({mk_prim(cubical_prim::OutS, u), A, phi, partial, x});
}
expr mk_sys(level const & u, expr const & phi, expr const & psi, expr const & A, expr const & a, expr const & b) {
    return mk_app({mk_prim(cubical_prim::Sys, u), phi, psi, A, a, b});
}
expr mk_absurd(level const & u, expr const & A) { return mk_app(mk_prim(cubical_prim::Absurd, u), A); }
expr mk_pathp(level const & u, expr const & A, expr const & a, expr const & b) {
    return mk_app(mk_prim(cubical_prim::PathP, u), A, a, b);
}
expr mk_path_lam(level const & u, expr const & A, expr const & f) {
    return mk_app(mk_prim(cubical_prim::PathPLam, u), A, f);
}
expr mk_path_app(level const & u, expr const & A, expr const & a, expr const & b, expr const & p, expr const & r) {
    return mk_app({mk_prim(cubical_prim::PathPApp, u), A, a, b, p, r});
}

expr app_line(expr const & line, expr const & t) {
    if (is_lambda(line)) return instantiate(binding_body(line), t);
    return mk_app(line, t);
}

expr mk_interval_lambda(expr const & x, expr const & e, name const & n) {
    return mk_lambda(n, mk_interval_type(), abstract(e, x));
}

expr mk_com(level const & u, expr const & line, expr const & r, expr const & s, expr const & phi,
            expr const & tube, expr const & cap) {
    expr line_s = app_line(line, s);
    /* fun (i : I) (o : IsOne phi) => coe line i s (tube i o) */
    expr body   = mk_coe(u, line, mk_bvar(1), s, mk_app(tube, mk_bvar(1), mk_bvar(0)));
    expr tube2  = mk_lambda("i", mk_interval_type(), mk_lambda("o", mk_isone(phi), body));
    return mk_hcom(u, line_s, r, s, phi, tube2, mk_inS(u, line_s, phi, mk_coe(u, line, r, s, cap)));
}

optional<level> dec_level(level const & l) {
    switch (kind(l)) {
    case level_kind::Succ:
        return optional<level>(succ_of(l));
    case level_kind::Max: case level_kind::IMax: {
        /* `imax a b = max a b` once `b` is a successor-like level */
        optional<level> a = dec_level(level_lhs(l));
        if (!a) return optional<level>();
        optional<level> b = dec_level(level_rhs(l));
        if (!b) return optional<level>();
        return optional<level>(mk_max(*a, *b));
    }
    default:
        return optional<level>();
    }
}

/* ---------------------------------------------------------------------------------------------
   Interval substitutions and cofibration normal forms
   --------------------------------------------------------------------------------------------- */
static bool is_endpoint(expr const & e) {
    return is_constant(e) && (const_name(e) == get_cubical_prim_name(cubical_prim::I0) ||
                              const_name(e) == get_cubical_prim_name(cubical_prim::I1));
}

static bool is_same_fvar(expr const & a, expr const & b) {
    return is_fvar(a) && is_fvar(b) && fvar_name(a) == fvar_name(b);
}

optional<expr> interval_subst::find(expr const & fvar) const {
    for (auto const & p : m_map)
        if (fvar_name(p.first) == fvar_name(fvar))
            return some_expr(p.second);
    return none_expr();
}

expr interval_subst::resolve(expr const & e) const {
    if (is_fvar(e)) {
        if (auto v = find(e)) return *v;
    }
    return e;
}

bool interval_subst::add(expr const & r0, expr const & s0) {
    expr r = resolve(r0);
    expr s = resolve(s0);
    if (r == s) return true;
    expr v, t;
    if (is_fvar(r)) { v = r; t = s; }
    else if (is_fvar(s)) { v = s; t = r; }
    else return false;
    for (auto & p : m_map)
        if (is_same_fvar(p.second, v))
            p.second = t;
    m_map.emplace_back(v, t);
    return true;
}

expr interval_subst::apply(expr const & e) const {
    if (m_map.empty() || !has_fvar(e)) return e;
    return replace(e, [&](expr const & x, unsigned) {
            if (!has_fvar(x)) return some_expr(x);
            if (is_fvar(x)) {
                if (auto v = find(x)) return v;
                return some_expr(x);
            }
            return none_expr();
        });
}

bool interval_subst::mentions(expr const & x) const {
    for (auto const & p : m_map)
        if (is_same_fvar(p.first, x) || is_same_fvar(p.second, x))
            return true;
    return false;
}

static bool occurs_fvar(expr const & x, expr const & e) {
    if (!has_fvar(e)) return false;
    return static_cast<bool>(find(e, [&](expr const & y, unsigned) { return is_same_fvar(x, y); }));
}

expr clause_to_expr(cofib_clause const & c) {
    optional<expr> r;
    auto add = [&](expr const & a) { r = r ? mk_cof_and(*r, a) : a; };
    for (auto const & p : c.m_eqs.entries()) add(mk_cof_eq(p.first, p.second));
    for (expr const & a : c.m_atoms) add(a);
    return r ? *r : mk_cof_top();
}

expr dnf_to_expr(cofib_dnf const & d) {
    if (d.m_clauses.empty()) return mk_cof_bot();
    expr r = clause_to_expr(d.m_clauses.back());
    for (size_t i = d.m_clauses.size() - 1; i > 0; i--)
        r = mk_cof_or(clause_to_expr(d.m_clauses[i - 1]), r);
    return r;
}

static void set_top(cofib_dnf & d) {
    d.m_clauses.clear();
    d.m_clauses.emplace_back();
}

/* Collapse to `top` if some clause is trivial. */
static void normalize_top(cofib_dnf & d) {
    for (auto const & c : d.m_clauses)
        if (c.is_trivial()) { set_top(d); return; }
}

/* ---------------------------------------------------------------------------------------------
   Extensions
   --------------------------------------------------------------------------------------------- */
void register_cubical_extension(cubical_extension const & ext) {
    g_extensions->push_back(ext);
}

std::vector<cubical_extension> const & get_cubical_extensions() { return *g_extensions; }

/* ---------------------------------------------------------------------------------------------
   Installation (`init_cubical`)
   --------------------------------------------------------------------------------------------- */
environment environment::add_cubical() const {
    if (is_cubical())
        throw kernel_exception(*this, "cubical primitives have already been installed");
    if (is_quot_initialized())
        throw kernel_exception(*this, "cubical mode is incompatible with `Quot` (`init_quot` has been executed)");
    for (unsigned i = 1; i < g_num_prims; i++)
        check_name((*g_prim_names)[i]);
    environment new_env = *this;
    name u_name("u");
    names us(u_name);
    level u      = mk_univ_param(u_name);
    level u1     = mk_succ(u);
    expr type_u  = mk_sort(u1);
    expr I       = mk_interval_type();
    expr F       = mk_cofib_type();
    expr i0      = mk_i0();
    expr i1      = mk_i1();
    auto C       = [](cubical_prim p) { return mk_cubical_const(p); };
    auto CU      = [&](cubical_prim p, level const & l) { return mk_prim(p, l); };
    auto nm      = [](cubical_prim p) { return get_cubical_prim_name(p); };
    buffer<name> added;
    auto ax = [&](cubical_prim p, names const & ps, expr const & type) {
        new_env.add_core(constant_info(axiom_val(nm(p), ps, type, false)));
        added.push_back(nm(p));
    };
    auto df = [&](cubical_prim p, names const & ps, expr const & type, expr const & value) {
        new_env.add_core(constant_info(definition_val(nm(p), ps, type, value, reducibility_hints::mk_abbreviation(),
                                                      definition_safety::safe, names(nm(p)))));
        added.push_back(nm(p));
    };
    local_ctx lctx;
    name_generator g;
    auto local  = [&](char const * n, expr const & t) { return lctx.mk_local_decl(g, n, t); };
    auto ilocal = [&](char const * n, expr const & t) { return lctx.mk_local_decl(g, n, t, mk_implicit_binder_info()); };
    auto pi     = [&](std::initializer_list<expr> const & xs, expr const & b) {
        buffer<expr> bs; for (expr const & x : xs) bs.push_back(x); return lctx.mk_pi(bs, b); };
    auto lam    = [&](std::initializer_list<expr> const & xs, expr const & b) {
        buffer<expr> bs; for (expr const & x : xs) bs.push_back(x); return lctx.mk_lambda(bs, b); };

    ax(cubical_prim::SSet, us, mk_sset(u1));
    ax(cubical_prim::I, names(), mk_sset(mk_level_zero()));
    ax(cubical_prim::I0, names(), I);
    ax(cubical_prim::I1, names(), I);
    ax(cubical_prim::F, names(), mk_sset(mk_level_zero()));
    ax(cubical_prim::FEq, names(), mk_arrow(I, mk_arrow(I, F)));
    ax(cubical_prim::FTop, names(), F);
    ax(cubical_prim::FBot, names(), F);
    ax(cubical_prim::FAnd, names(), mk_arrow(F, mk_arrow(F, F)));
    ax(cubical_prim::FOr, names(), mk_arrow(F, mk_arrow(F, F)));
    ax(cubical_prim::FForall, names(), mk_arrow(mk_arrow(I, F), F));
    ax(cubical_prim::IsOne, names(), mk_arrow(F, mk_sset(mk_level_zero())));
    ax(cubical_prim::IsOneOne, names(), mk_isone(mk_cof_top()));
    {
        expr phi = ilocal("φ", F), psi = ilocal("ψ", F);
        ax(cubical_prim::IsOneInl, names(), pi({phi, psi}, mk_arrow(mk_isone(phi), mk_isone(mk_cof_or(phi, psi)))));
        ax(cubical_prim::IsOneInr, names(), pi({phi, psi}, mk_arrow(mk_isone(psi), mk_isone(mk_cof_or(phi, psi)))));
        ax(cubical_prim::IsOneFst, names(), pi({phi, psi}, mk_arrow(mk_isone(mk_cof_and(phi, psi)), mk_isone(phi))));
        ax(cubical_prim::IsOneSnd, names(), pi({phi, psi}, mk_arrow(mk_isone(mk_cof_and(phi, psi)), mk_isone(psi))));
        ax(cubical_prim::IsOnePair, names(),
           pi({phi, psi}, mk_arrow(mk_isone(phi), mk_arrow(mk_isone(psi), mk_isone(mk_cof_and(phi, psi))))));
    }
    /* Partial.{u} : F → Type u → SSet.{u} := fun φ A => IsOne φ → A */
    {
        expr phi = local("φ", F), A = local("A", type_u);
        df(cubical_prim::Partial, us, mk_arrow(F, mk_arrow(type_u, mk_sset(u))),
           lam({phi, A}, mk_arrow(mk_isone(phi), A)));
    }
    auto partial = [&](level const & l, expr const & phi, expr const & A) {
        return mk_app(CU(cubical_prim::Partial, l), phi, A); };
    auto partialP = [&](level const & l, expr const & phi, expr const & A) {
        return mk_app(CU(cubical_prim::PartialP, l), phi, A); };
    /* PartialP.{u} : (φ : F) → Partial.{u+1} φ (Type u) → SSet.{u} := fun φ A => (o : IsOne φ) → A o */
    {
        expr phi = local("φ", F), A = local("A", partial(u1, phi, type_u));
        expr o   = local("o", mk_isone(phi));
        df(cubical_prim::PartialP, us, pi({phi, A}, mk_sset(u)), lam({phi, A}, pi({o}, mk_app(A, o))));
    }
    /* sys.{u} : {φ ψ : F} → {A : Partial (F.or φ ψ) (Type u)} → PartialP φ (fun o => A (inl o)) →
                 PartialP ψ (fun o => A (inr o)) → PartialP (F.or φ ψ) A */
    {
        expr phi = ilocal("φ", F), psi = ilocal("ψ", F);
        expr A   = ilocal("A", partial(u1, mk_cof_or(phi, psi), type_u));
        expr o1  = local("o", mk_isone(phi));
        expr o2  = local("o", mk_isone(psi));
        expr Al  = lam({o1}, mk_app(A, mk_app(C(cubical_prim::IsOneInl), phi, psi, o1)));
        expr Ar  = lam({o2}, mk_app(A, mk_app(C(cubical_prim::IsOneInr), phi, psi, o2)));
        ax(cubical_prim::Sys, us,
           pi({phi, psi, A}, mk_arrow(partialP(u, phi, Al), mk_arrow(partialP(u, psi, Ar), partialP(u, mk_cof_or(phi, psi), A)))));
    }
    /* absurd.{u} : {A : Partial F.bot (Type u)} → PartialP F.bot A */
    {
        expr A = ilocal("A", partial(u1, mk_cof_bot(), type_u));
        ax(cubical_prim::Absurd, us, pi({A}, partialP(u, mk_cof_bot(), A)));
    }
    /* Sub.{u} : (A : Type u) → (φ : F) → Partial φ A → SSet.{u} */
    {
        expr A = local("A", type_u), phi = local("φ", F);
        ax(cubical_prim::Sub, us, pi({A, phi}, mk_arrow(partial(u, phi, A), mk_sset(u))));
    }
    auto sub = [&](expr const & A, expr const & phi, expr const & p) { return mk_app(CU(cubical_prim::Sub, u), A, phi, p); };
    /* inS.{u} : {A : Type u} → {φ : F} → (a : A) → Sub A φ (fun _ => a) */
    {
        expr A = ilocal("A", type_u), phi = ilocal("φ", F), a = local("a", A);
        ax(cubical_prim::InS, us, pi({A, phi, a}, sub(A, phi, mk_const_partial(phi, a))));
    }
    /* outS.{u} : {A : Type u} → {φ : F} → {u : Partial φ A} → Sub A φ u → A */
    {
        expr A = ilocal("A", type_u), phi = ilocal("φ", F), p = ilocal("u", partial(u, phi, A));
        ax(cubical_prim::OutS, us, pi({A, phi, p}, mk_arrow(sub(A, phi, p), A)));
    }
    expr line_ty = mk_arrow(I, type_u);
    /* PathP.{u} : (A : I → Type u) → A i0 → A i1 → Type u */
    {
        expr A = local("A", line_ty);
        ax(cubical_prim::PathP, us, pi({A}, mk_arrow(mk_app(A, i0), mk_arrow(mk_app(A, i1), type_u))));
    }
    /* PathP.lam.{u} : {A : I → Type u} → (f : (i : I) → A i) → PathP A (f i0) (f i1) */
    {
        expr A = ilocal("A", line_ty), i = local("i", I);
        expr f = local("f", pi({i}, mk_app(A, i)));
        ax(cubical_prim::PathPLam, us, pi({A, f}, mk_pathp(u, A, mk_app(f, i0), mk_app(f, i1))));
    }
    /* PathP.app.{u} : {A : I → Type u} → {a : A i0} → {b : A i1} → PathP A a b → (r : I) → A r */
    {
        expr A = ilocal("A", line_ty), a = ilocal("a", mk_app(A, i0)), b = ilocal("b", mk_app(A, i1));
        expr p = local("p", mk_pathp(u, A, a, b)), r = local("r", I);
        ax(cubical_prim::PathPApp, us, pi({A, a, b, p, r}, mk_app(A, r)));
    }
    /* coe.{u} : (A : I → Type u) → (r s : I) → A r → A s */
    {
        expr A = local("A", line_ty), r = local("r", I), s = local("s", I);
        ax(cubical_prim::Coe, us, pi({A, r, s}, mk_arrow(mk_app(A, r), mk_app(A, s))));
    }
    /* hcom.{u} : {A : Type u} → (r s : I) → {φ : F} → (u : (i : I) → Partial φ A) → Sub A φ (u r) → A */
    {
        expr A = ilocal("A", type_u), r = local("r", I), s = local("s", I), phi = ilocal("φ", F);
        expr i = local("i", I);
        expr p = local("u", pi({i}, partial(u, phi, A)));
        ax(cubical_prim::Hcom, us, pi({A, r, s, phi, p}, mk_arrow(sub(A, phi, mk_app(p, r)), A)));
    }
    lean_assert(added.size() + 1 == g_num_prims);
    new_env.mark_cubical_initialized();
    /* Self-check: the primitives' types (and the abbreviations' values) are well formed. */
    type_checker tc(new_env);
    for (name const & n : added) {
        constant_info info = new_env.get(n);
        expr s = tc.check(info.get_type(), info.get_lparams());
        tc.ensure_sort_or_sset(s, info.get_type());
        if (info.is_definition()) {
            expr t = tc.check(info.get_value(), info.get_lparams());
            if (!tc.is_def_eq(t, info.get_type()))
                throw kernel_exception(new_env, sstream() << "cubical: ill-typed primitive '" << n << "'");
        }
    }
    return new_env;
}

/* ---------------------------------------------------------------------------------------------
   Type checker: sorts, gating, side conditions
   --------------------------------------------------------------------------------------------- */
class type_checker::restriction_scope {
    type_checker &       m_tc;
    cubical_restriction  m_old;
    bool                 m_old_restricted;
    state::caches        m_old_caches;
public:
    restriction_scope(type_checker & tc, cofib_clause const & c):
        m_tc(tc), m_old(tc.m_restr), m_old_restricted(tc.m_restricted) {
        for (auto const & p : c.m_eqs.entries())
            tc.m_restr.m_subst.add(p.first, p.second);
        for (expr const & a : c.m_atoms)
            tc.m_restr.m_atoms.push_back(a);
        tc.m_restricted = !tc.m_restr.empty();
        std::swap(m_old_caches, tc.m_st->m_c);
    }
    ~restriction_scope() {
        m_tc.m_restr       = std::move(m_old);
        m_tc.m_restricted  = m_old_restricted;
        std::swap(m_old_caches, m_tc.m_st->m_c);
    }
};

expr type_checker::infer_pi_cubical(buffer<expr> const & sorts, expr const & s) {
    bool any_sset = is_sset(s);
    for (expr const & t : sorts) any_sset = any_sset || is_sset(t);
    if (!any_sset) {
        level r = sort_level(s);
        for (size_t i = sorts.size(); i > 0; i--)
            r = mk_imax(sort_level(sorts[i - 1]), r);
        return mk_sort(r);
    }
    auto comp = [&](expr const & t) {
        if (is_sset(t)) return sset_level(t);
        if (optional<level> l = dec_level(sort_level(t))) return *l;
        throw kernel_exception(env(), "cubical mode: cannot form a function type between a pretype (`SSet`) and a type "
                               "whose universe level is not of the form `Type u`");
    };
    level r = comp(s);
    for (size_t i = sorts.size(); i > 0; i--)
        r = mk_max(comp(sorts[i - 1]), r);
    return mk_sset(r);
}

void type_checker::check_sort_cubical(expr const & e) {
    if (!is_not_zero(sort_level(e)))
        throw kernel_exception(env(), "cubical mode: `Prop` and universes `Sort u` that may be `Prop` are not allowed, "
                               "use `Type u`");
}

void type_checker::check_constant_cubical(constant_info const & info, levels const & ls) {
    if (!info.is_recursor()) return;
    /* The motive's universe must not be `Prop` after instantiation. */
    recursor_val rv = info.to_recursor_val();
    expr t = instantiate_type_lparams(info, ls);
    for (size_t k = 0; k < rv.get_nparams() && is_pi(t); k++)
        t = binding_body(t);
    if (!is_pi(t)) return;
    expr m = binding_domain(t);
    while (is_pi(m))
        m = binding_body(m);
    if (is_sort(m) && !is_not_zero(sort_level(m)))
        throw kernel_exception(env(), sstream() << "cubical mode: the motive of '" << info.get_name()
                               << "' must live in `Type u`, not in a universe that may be `Prop`");
}

void type_checker::check_app_cubical(expr const & e) {
    expr const & f = get_app_fn(e);
    if (!is_constant(f)) return;
    if (const_name(f) == get_cubical_prim_name(cubical_prim::Sys) && get_app_num_args(e) == 5) {
        buffer<expr> args;
        get_app_args(e, args);
        expr const & phi = args[0];
        expr const & psi = args[1];
        expr conj = mk_cof_and(phi, psi);
        flet<local_ctx> save(m_lctx, m_lctx);
        expr o  = mk_fresh_local("o", mk_isone(conj));
        expr ta = mk_app(args[3], mk_app(mk_cubical_const(cubical_prim::IsOneFst), phi, psi, o));
        expr tb = mk_app(args[4], mk_app(mk_cubical_const(cubical_prim::IsOneSnd), phi, psi, o));
        if (!is_def_eq_under(conj, ta, tb))
            throw kernel_exception(env(), "cubical: the branches of `sys` do not agree where both cofibrations hold");
    }
    for (cubical_extension const & ext : *g_extensions)
        if (ext.m_check_app) ext.m_check_app(*this, e);
}

optional<level> type_checker::kan_level(expr const & A) {
    expr t = whnf(infer_type(A));
    if (!is_sort(t)) return optional<level>();
    return dec_level(sort_level(t));
}

/* ---------------------------------------------------------------------------------------------
   Cofibrations
   --------------------------------------------------------------------------------------------- */
cofib_dnf_ptr type_checker::cofib_normalize(expr const & phi) {
    auto it = m_st->m_c.m_cofib.find(phi);
    if (it != m_st->m_c.m_cofib.end())
        return it->second;
    cofib_dnf_ptr r = cofib_normalize_core(phi);
    m_st->m_c.m_cofib.insert(mk_pair(phi, r));
    return r;
}

cofib_dnf_ptr type_checker::cofib_normalize_core(expr const & e) {
    auto r = std::make_shared<cofib_dnf>();
    cofib_normalize_rec(e, *r);
    return r;
}

void type_checker::cofib_normalize_rec(expr const & e0, cofib_dnf & out) {
    expr e = whnf(e0);
    auto atom = [&]() {
        expr a = m_restr.m_subst.apply(e);
        for (expr const & b : m_restr.m_atoms) {
            if (m_restr.m_subst.apply(b) == a) { set_top(out); return; }
        }
        out.m_clauses.clear();
        out.m_clauses.emplace_back();
        out.m_clauses[0].m_atoms.push_back(a);
    };
    cubical_prim p = get_cubical_prim_head(e);
    size_t nargs = get_app_num_args(e);
    switch (p) {
    case cubical_prim::FTop:
        if (nargs != 0) break;
        set_top(out);
        return;
    case cubical_prim::FBot:
        if (nargs != 0) break;
        out.m_clauses.clear();
        return;
    case cubical_prim::FEq: {
        if (nargs != 2) break;
        expr r = whnf(app_arg(app_fn(e)));
        expr s = whnf(app_arg(e));
        if (r == s) { set_top(out); return; }
        if (is_endpoint(r) && is_endpoint(s)) { out.m_clauses.clear(); return; }
        if ((is_endpoint(r) || is_fvar(r)) && (is_endpoint(s) || is_fvar(s))) {
            out.m_clauses.clear();
            out.m_clauses.emplace_back();
            out.m_clauses[0].m_eqs.add(r, s);
            return;
        }
        atom();
        return;
    }
    case cubical_prim::FAnd: {
        if (nargs != 2) break;
        cofib_dnf a, b;
        cofib_normalize_rec(app_arg(app_fn(e)), a);
        if (a.is_bot()) { out.m_clauses.clear(); return; }
        cofib_normalize_rec(app_arg(e), b);
        out.m_clauses.clear();
        for (auto const & c1 : a.m_clauses) {
            for (auto const & c2 : b.m_clauses) {
                cofib_clause c = c1;
                bool ok = true;
                for (auto const & q : c2.m_eqs.entries())
                    if (!c.m_eqs.add(q.first, q.second)) { ok = false; break; }
                if (!ok) continue;
                for (expr const & x : c2.m_atoms)
                    if (std::find(c.m_atoms.begin(), c.m_atoms.end(), x) == c.m_atoms.end())
                        c.m_atoms.push_back(x);
                out.m_clauses.push_back(std::move(c));
            }
        }
        normalize_top(out);
        return;
    }
    case cubical_prim::FOr: {
        if (nargs != 2) break;
        cofib_dnf a, b;
        cofib_normalize_rec(app_arg(app_fn(e)), a);
        if (a.is_top()) { set_top(out); return; }
        cofib_normalize_rec(app_arg(e), b);
        out.m_clauses = std::move(a.m_clauses);
        for (auto & c : b.m_clauses) out.m_clauses.push_back(std::move(c));
        normalize_top(out);
        return;
    }
    case cubical_prim::FForall: {
        if (nargs != 1) break;
        flet<local_ctx> save(m_lctx, m_lctx);
        expr x = mk_fresh_local("i", mk_interval_type());
        cofib_dnf d;
        cofib_normalize_rec(app_line(app_arg(e), x), d);
        for (auto const & c : d.m_clauses)
            for (expr const & a : c.m_atoms)
                if (occurs_fvar(x, a)) { atom(); return; }
        out.m_clauses.clear();
        for (auto & c : d.m_clauses)
            if (!c.m_eqs.mentions(x))
                out.m_clauses.push_back(std::move(c));
        normalize_top(out);
        return;
    }
    default:
        break;
    }
    atom();
}

bool type_checker::for_each_clause(expr const & phi, std::function<bool(expr const &)> const & fn) {
    cofib_dnf_ptr d = cofib_normalize(phi);
    if (d->is_top())
        return fn(mk_cof_top());
    for (cofib_clause const & c : d->m_clauses) {
        restriction_scope scope(*this, c);
        if (!fn(clause_to_expr(c)))
            return false;
    }
    return true;
}

bool type_checker::cofib_entails(expr const & phi, expr const & psi) {
    return for_each_clause(phi, [&](expr const &) { return cofib_is_top(psi); });
}

bool type_checker::is_def_eq_under(expr const & phi, expr const & t, expr const & s) {
    return for_each_clause(phi, [&](expr const &) { return is_def_eq(t, s); });
}

bool type_checker::interval_eq(expr const & r, expr const & s) {
    if (r == s) return true;
    return whnf(r) == whnf(s);
}

/* ---------------------------------------------------------------------------------------------
   Conversion
   --------------------------------------------------------------------------------------------- */
lbool type_checker::is_def_eq_isone_irrel(expr const & t, expr const & s) {
    expr t_type = whnf(infer_type(t));
    if (!is_cubical_prim_head(t_type, cubical_prim::IsOne))
        return l_undef;
    return to_lbool(is_def_eq(t_type, infer_type(s)));
}

lbool type_checker::is_def_eq_cubical_eta(expr const & t, expr const & s) {
    expr ty = whnf(infer_type(t));
    if (is_pi(ty)) {
        expr d = whnf(binding_domain(ty));
        if (!is_cubical_prim_head(d, cubical_prim::IsOne) || get_app_num_args(d) != 1)
            return l_undef;
        /* Partial elements: compare the applications under each clause of the cofibration. */
        flet<local_ctx> save(m_lctx, m_lctx);
        expr o  = mk_fresh_local("o", binding_domain(ty));
        expr to = mk_app(t, o), so = mk_app(s, o);
        bool r = for_each_clause(app_arg(d), [&](expr const &) {
                expr to_n = whnf_core(to), so_n = whnf_core(so);
                if (is_eqp(to_n, to) && is_eqp(so_n, so))
                    return false; // both stuck: nothing more than `t ≡ s` itself
                return is_def_eq(to_n, so_n);
            });
        return r ? l_true : l_undef;
    }
    buffer<expr> args;
    expr const & f = get_app_args(ty, args);
    cubical_prim p = is_constant(f) ? get_cubical_prim(const_name(f)) : cubical_prim::None;
    if (p == cubical_prim::Sub && args.size() == 3) {
        level u = head(const_levels(f));
        bool t_in = is_cubical_prim_head(t, cubical_prim::InS) && get_app_num_args(t) == 3;
        bool s_in = is_cubical_prim_head(s, cubical_prim::InS) && get_app_num_args(s) == 3;
        if (t_in != s_in) {
            return to_lbool(is_def_eq(mk_outS(u, args[0], args[1], args[2], t), mk_outS(u, args[0], args[1], args[2], s)));
        } else if (!t_in && cofib_is_top(args[1])) {
            return to_lbool(is_def_eq(ty, infer_type(s)));
        }
    } else if (p == cubical_prim::PathP && args.size() == 3) {
        bool t_lam = is_cubical_prim_head(t, cubical_prim::PathPLam) && get_app_num_args(t) == 2;
        bool s_lam = is_cubical_prim_head(s, cubical_prim::PathPLam) && get_app_num_args(s) == 2;
        if (t_lam != s_lam) {
            level u = head(const_levels(f));
            flet<local_ctx> save(m_lctx, m_lctx);
            expr i = mk_fresh_local("i", mk_interval_type());
            return to_lbool(is_def_eq(mk_path_app(u, args[0], args[1], args[2], t, i),
                                      mk_path_app(u, args[0], args[1], args[2], s, i)));
        }
    }
    for (cubical_extension const & ext : *g_extensions) {
        if (ext.m_is_def_eq) {
            lbool r = ext.m_is_def_eq(*this, t, s);
            if (r != l_undef) return r;
        }
    }
    return l_undef;
}

/* ---------------------------------------------------------------------------------------------
   Reduction
   --------------------------------------------------------------------------------------------- */
optional<expr> type_checker::cubical_reduce_rec(expr const & e) {
    for (cubical_extension const & ext : *g_extensions) {
        if (ext.m_reduce_rec) {
            if (auto r = ext.m_reduce_rec(*this, e)) return r;
        }
    }
    return none_expr();
}

optional<expr> type_checker::cubical_whnf_core_step(expr const & e) {
    expr const & f = get_app_fn(e);
    if (!is_constant(f)) return none_expr();
    cubical_prim p = get_cubical_prim(const_name(f));
    if (p == cubical_prim::None) {
        for (cubical_extension const & ext : *g_extensions) {
            if (ext.m_whnf_core_step) {
                if (auto r = ext.m_whnf_core_step(*this, e)) return r;
            }
        }
        return none_expr();
    }
    buffer<expr> args;
    get_app_args(e, args);
    levels const & ls = const_levels(f);
    auto rest = [&](expr const & r, size_t n) { return some_expr(mk_app(r, args.size() - n, args.data() + n)); };
    switch (p) {
    case cubical_prim::Sys:
        if (args.size() < 6) return none_expr();
        if (cofib_is_top(args[0])) return rest(mk_app(args[3], mk_isone_one()), 6);
        if (cofib_is_top(args[1])) return rest(mk_app(args[4], mk_isone_one()), 6);
        return none_expr();
    case cubical_prim::OutS: {
        if (args.size() < 4) return none_expr();
        expr x = whnf(args[3]);
        if (is_cubical_prim_head(x, cubical_prim::InS) && get_app_num_args(x) == 3)
            return rest(app_arg(x), 4);
        if (cofib_is_top(args[1])) return rest(mk_app(args[2], mk_isone_one()), 4);
        return none_expr();
    }
    case cubical_prim::PathPApp: {
        if (args.size() < 5) return none_expr();
        expr r = whnf(args[4]);
        if (r == mk_i0()) return rest(args[1], 5);
        if (r == mk_i1()) return rest(args[2], 5);
        expr q = whnf(args[3]);
        if (is_cubical_prim_head(q, cubical_prim::PathPLam) && get_app_num_args(q) == 2)
            return rest(app_line(app_arg(q), args[4]), 5);
        return none_expr();
    }
    case cubical_prim::Coe: {
        if (args.size() < 4 || is_nil(ls)) return none_expr();
        if (interval_eq(args[1], args[2])) return rest(args[3], 4);
        if (auto r = coe_typed(ls, args[0], args[1], args[2], args[3])) return rest(*r, 4);
        return none_expr();
    }
    case cubical_prim::Hcom: {
        if (args.size() < 6 || is_nil(ls)) return none_expr();
        if (interval_eq(args[1], args[2]))
            return rest(mk_outS(head(ls), args[0], args[3], mk_app(args[4], args[1]), args[5]), 6);
        if (cofib_is_top(args[3]))
            return rest(mk_app(args[4], args[2], mk_isone_one()), 6);
        if (auto r = hcom_typed(ls, args[0], args[1], args[2], args[3], args[4], args[5])) return rest(*r, 6);
        return none_expr();
    }
    default:
        return none_expr();
    }
}

/* If `e` (in whnf) is a constructor application of the inductive `I` (literals are expanded),
   store its arguments and constructor name. */
optional<expr> type_checker::to_cnstr_app(expr const & e0, name const & I, buffer<expr> & args, name & cnstr) {
    expr e = e0;
    if (is_nat_lit(e) && I == *g_nat) e = nat_lit_to_constructor(e);
    if (is_string_lit(e) && I == *g_string) e = whnf(string_lit_to_constructor(e));
    expr const & f = get_app_args(e, args);
    if (!is_constant(f)) return none_expr();
    optional<constant_info> info = env().find(const_name(f));
    if (!info || !info->is_constructor()) return none_expr();
    constructor_val cv = info->to_constructor_val();
    if (cv.get_induct() != I || args.size() != cv.get_nparams() + cv.get_nfields()) return none_expr();
    cnstr = const_name(f);
    return some_expr(e);
}

static bool is_structure_like(inductive_val const & v) {
    return v.get_ncnstrs() == 1 && v.get_nindices() == 0 && !v.is_rec() && v.has_projections();
}

static bool claimed_by_extension(environment const & env, name const & I) {
    for (cubical_extension const & ext : *g_extensions)
        if (ext.m_claims_inductive && ext.m_claims_inductive(env, I)) return true;
    return false;
}

optional<expr> type_checker::coe_typed(levels const & ls, expr const & line, expr const & r, expr const & s, expr const & a) {
    level u = head(ls);
    flet<local_ctx> save(m_lctx, m_lctx);
    expr x  = mk_fresh_local("x", mk_interval_type());
    expr Ax = whnf(app_line(line, x));
    if (!g_extensions->empty()) {
        cubical_coe_args args{u, line, x, Ax, r, s, a};
        for (cubical_extension const & ext : *g_extensions) {
            if (ext.m_coe) {
                if (auto res = ext.m_coe(*this, args)) return res;
            }
        }
    }
    if (is_pi(Ax)) {
        /* coe (x. (y : D) → E) r s f = fun y => coe (x. E[coe D s x y]) r s (f (coe D s r y)) */
        expr D = binding_domain(Ax);
        optional<level> lD = kan_level(D);
        if (!lD) return none_expr();
        expr lineD = mk_interval_lambda(x, D);
        expr y     = mk_fresh_local(binding_name(Ax), app_line(lineD, s), binding_info(Ax));
        expr E     = instantiate(binding_body(Ax), mk_coe(*lD, lineD, s, x, y));
        optional<level> lE = kan_level(E);
        if (!lE) return none_expr();
        expr body  = mk_coe(*lE, mk_interval_lambda(x, E), r, s, mk_app(a, mk_coe(*lD, lineD, s, r, y)));
        return some_expr(m_lctx.mk_lambda(1, &y, body));
    }
    if (is_sort(Ax))
        return some_expr(a);
    buffer<expr> Aargs;
    expr const & H = get_app_args(Ax, Aargs);
    if (!is_constant(H)) return none_expr();
    if (const_name(H) == get_cubical_prim_name(cubical_prim::PathP) && Aargs.size() == 3 && !is_nil(const_levels(H))) {
        /* coe (x. PathP (P x) (a0 x) (a1 x)) r s p
           = fun j => com (x. P x j) r s [j=0 ↦ x. a0 x, j=1 ↦ x. a1 x] (p @ j) */
        level v = head(const_levels(H));
        expr P = Aargs[0], a0 = Aargs[1], a1 = Aargs[2];
        expr j    = mk_fresh_local("j", mk_interval_type());
        expr cj0  = mk_cof_eq(j, mk_i0());
        expr cj1  = mk_cof_eq(j, mk_i1());
        expr phij = mk_cof_or(cj0, cj1);
        expr Pj   = app_line(P, j);
        expr sysx = mk_sys(v, cj0, cj1, mk_const_partial(phij, Pj), mk_const_partial(cj0, a0), mk_const_partial(cj1, a1));
        expr tube = mk_interval_lambda(x, sysx);
        expr lineP  = mk_interval_lambda(x, P);
        expr lineA0 = mk_interval_lambda(x, a0);
        expr lineA1 = mk_interval_lambda(x, a1);
        expr cap  = mk_path_app(v, app_line(lineP, r), app_line(lineA0, r), app_line(lineA1, r), a, j);
        expr body = mk_com(v, mk_interval_lambda(x, Pj), r, s, phij, tube, cap);
        return some_expr(mk_path_lam(v, app_line(lineP, s), m_lctx.mk_lambda(1, &j, body)));
    }
    optional<constant_info> info = env().find(const_name(H));
    if (info && info->is_inductive())
        return coe_inductive(u, line, x, Ax, r, s, a);
    return none_expr();
}

optional<expr> type_checker::coe_inductive(level const &, expr const &, expr const & x, expr const & Ax,
                                           expr const & r, expr const & s, expr const & a) {
    buffer<expr> Iargs;
    expr const & I = get_app_args(Ax, Iargs);
    name const & Iname = const_name(I);
    if (claimed_by_extension(env(), Iname)) return none_expr();
    inductive_val ival = env().get(Iname).to_inductive_val();
    if (ival.get_nindices() != 0 || Iargs.size() != ival.get_nparams()) return none_expr();
    buffer<expr> fields;
    name cname;
    if (is_structure_like(ival)) {
        cname = head(ival.get_cnstrs());
        size_t nfields = env().get(cname).to_constructor_val().get_nfields();
        for (size_t k = 0; k < nfields; k++)
            fields.push_back(mk_proj(Iname, k, a));
    } else {
        buffer<expr> cargs;
        if (!to_cnstr_app(whnf(a), Iname, cargs, cname)) return none_expr();
        for (size_t k = ival.get_nparams(); k < cargs.size(); k++)
            fields.push_back(cargs[k]);
    }
    constant_info cinfo = env().get(cname);
    expr cty = instantiate_type_lparams(cinfo, const_levels(I));
    for (expr const & p : Iargs) {
        if (!is_pi(cty)) cty = whnf(cty);
        if (!is_pi(cty)) return none_expr();
        cty = instantiate(binding_body(cty), p);
    }
    buffer<expr> results;
    for (expr const & fk : fields) {
        if (!is_pi(cty)) cty = whnf(cty);
        if (!is_pi(cty)) return none_expr();
        expr dom = binding_domain(cty);
        optional<level> lv = kan_level(dom);
        if (!lv) return none_expr();
        expr line_k = mk_interval_lambda(x, dom);
        results.push_back(mk_coe(*lv, line_k, r, s, fk));
        cty = instantiate(binding_body(cty), mk_coe(*lv, line_k, r, x, fk));
    }
    expr res = mk_const(cname, const_levels(I));
    for (expr const & p : Iargs)
        res = mk_app(res, app_line(mk_interval_lambda(x, p), s));
    return some_expr(mk_app(res, results));
}

optional<expr> type_checker::hcom_typed(levels const & ls, expr const & A, expr const & r, expr const & s,
                                        expr const & phi, expr const & tube, expr const & cap) {
    level u = head(ls);
    expr Aw = whnf(A);
    if (!g_extensions->empty()) {
        cubical_hcom_args args{u, A, Aw, r, s, phi, tube, cap};
        for (cubical_extension const & ext : *g_extensions) {
            if (ext.m_hcom) {
                if (auto res = ext.m_hcom(*this, args)) return res;
            }
        }
    }
    flet<local_ctx> save(m_lctx, m_lctx);
    if (is_pi(Aw)) {
        /* pointwise: fun y => hcom r s (fun i o => tube i o y) (inS (outS cap y)) */
        expr y = mk_fresh_local(binding_name(Aw), binding_domain(Aw), binding_info(Aw));
        expr E = instantiate(binding_body(Aw), y);
        optional<level> lE = kan_level(E);
        if (!lE) return none_expr();
        expr tube2 = mk_lambda("i", mk_interval_type(),
                               mk_lambda("o", mk_isone(phi), mk_app(mk_app(tube, mk_bvar(1), mk_bvar(0)), y)));
        expr capv  = mk_app(mk_outS(u, A, phi, mk_app(tube, r), cap), y);
        expr body  = mk_hcom(*lE, E, r, s, phi, tube2, mk_inS(*lE, E, phi, capv));
        return some_expr(m_lctx.mk_lambda(1, &y, body));
    }
    if (is_sort(Aw))
        return none_expr();
    buffer<expr> Aargs;
    expr const & H = get_app_args(Aw, Aargs);
    if (!is_constant(H)) return none_expr();
    if (const_name(H) == get_cubical_prim_name(cubical_prim::PathP) && Aargs.size() == 3 && !is_nil(const_levels(H))) {
        /* fun j => hcom (P j) r s [phi ↦ i. tube i @ j, j=0 ↦ a0, j=1 ↦ a1] (outS cap @ j) */
        level v = head(const_levels(H));
        expr P = Aargs[0], a0 = Aargs[1], a1 = Aargs[2];
        expr j    = mk_fresh_local("j", mk_interval_type());
        expr i    = mk_fresh_local("i", mk_interval_type());
        expr o    = mk_fresh_local("o", mk_isone(phi));
        expr Pj   = app_line(P, j);
        expr cj0  = mk_cof_eq(j, mk_i0());
        expr cj1  = mk_cof_eq(j, mk_i1());
        expr phi1 = mk_cof_or(phi, cj0);
        expr phi2 = mk_cof_or(phi1, cj1);
        expr f1    = m_lctx.mk_lambda(1, &o, mk_path_app(v, P, a0, a1, mk_app(tube, i, o), j));
        expr inner = mk_sys(v, phi, cj0, mk_const_partial(phi1, Pj), f1, mk_const_partial(cj0, a0));
        expr outer = mk_sys(v, phi1, cj1, mk_const_partial(phi2, Pj), inner, mk_const_partial(cj1, a1));
        expr tube2 = m_lctx.mk_lambda(1, &i, outer);
        expr capv  = mk_path_app(v, P, a0, a1, mk_outS(u, A, phi, mk_app(tube, r), cap), j);
        expr body  = mk_hcom(v, Pj, r, s, phi2, tube2, mk_inS(v, Pj, phi2, capv));
        return some_expr(mk_path_lam(v, P, m_lctx.mk_lambda(1, &j, body)));
    }
    optional<constant_info> info = env().find(const_name(H));
    if (info && info->is_inductive())
        return hcom_inductive(u, A, Aw, r, s, phi, tube, cap);
    return none_expr();
}

optional<expr> type_checker::hcom_inductive(level const & u, expr const & A, expr const & Aw, expr const & r,
                                            expr const & s, expr const & phi, expr const & tube, expr const & cap) {
    buffer<expr> Iargs;
    expr const & I = get_app_args(Aw, Iargs);
    name const & Iname = const_name(I);
    if (claimed_by_extension(env(), Iname)) return none_expr();
    inductive_val ival = env().get(Iname).to_inductive_val();
    if (ival.get_nindices() != 0 || Iargs.size() != ival.get_nparams()) return none_expr();
    bool is_struct = is_structure_like(ival);
    expr capv = mk_outS(u, A, phi, mk_app(tube, r), cap);
    expr i = mk_fresh_local("i", mk_interval_type());
    expr o = mk_fresh_local("o", mk_isone(phi));
    name cname;
    buffer<expr> cap_fields;
    std::vector<expr> clause_cofs;
    std::vector<std::vector<expr>> clause_fields;
    size_t nparams = ival.get_nparams();
    if (is_struct) {
        cname = head(ival.get_cnstrs());
        size_t nfields = env().get(cname).to_constructor_val().get_nfields();
        for (size_t k = 0; k < nfields; k++)
            cap_fields.push_back(mk_proj(Iname, k, capv));
    } else {
        buffer<expr> cargs;
        if (!to_cnstr_app(whnf(capv), Iname, cargs, cname)) return none_expr();
        for (size_t k = nparams; k < cargs.size(); k++)
            cap_fields.push_back(cargs[k]);
        /* Under each clause of `phi`, the tube must be the same constructor. */
        bool ok = for_each_clause(phi, [&](expr const & cof) {
                buffer<expr> targs;
                name tname;
                if (!to_cnstr_app(whnf(mk_app(tube, i, mk_isone_one())), Iname, targs, tname) || tname != cname)
                    return false;
                clause_cofs.push_back(cof);
                clause_fields.emplace_back(targs.begin() + nparams, targs.end());
                return true;
            });
        if (!ok) return none_expr();
    }
    constant_info cinfo = env().get(cname);
    expr cty = instantiate_type_lparams(cinfo, const_levels(I));
    for (expr const & p : Iargs) {
        if (!is_pi(cty)) cty = whnf(cty);
        if (!is_pi(cty)) return none_expr();
        cty = instantiate(binding_body(cty), p);
    }
    expr j = mk_fresh_local("j", mk_interval_type());
    buffer<expr> results;
    for (size_t k = 0; k < cap_fields.size(); k++) {
        if (!is_pi(cty)) cty = whnf(cty);
        if (!is_pi(cty)) return none_expr();
        expr dom = binding_domain(cty);         // may mention `j` through the fillers of earlier fields
        optional<level> lv = kan_level(dom);
        if (!lv) return none_expr();
        expr tube_k;
        expr io[2] = {i, o};
        if (is_struct) {
            tube_k = m_lctx.mk_lambda(2, io, mk_proj(Iname, k, mk_app(tube, i, o)));
        } else {
            expr dom_i = instantiate(abstract(dom, j), i);
            size_t n   = clause_cofs.size();
            expr acc;
            if (n == 0) {
                acc = mk_absurd(*lv, mk_const_partial(mk_cof_bot(), dom_i));
            } else {
                acc = mk_const_partial(clause_cofs[n - 1], clause_fields[n - 1][k]);
                expr acc_cof = clause_cofs[n - 1];
                for (size_t c = n - 1; c > 0; c--) {
                    expr cof = clause_cofs[c - 1];
                    expr new_cof = mk_cof_or(cof, acc_cof);
                    acc = mk_sys(*lv, cof, acc_cof, mk_const_partial(new_cof, dom_i),
                                 mk_const_partial(cof, clause_fields[c - 1][k]), acc);
                    acc_cof = new_cof;
                }
            }
            tube_k = m_lctx.mk_lambda(2, io, mk_app(acc, o));
        }
        expr filler;
        if (!occurs_fvar(j, dom)) {
            results.push_back(mk_hcom(*lv, dom, r, s, phi, tube_k, mk_inS(*lv, dom, phi, cap_fields[k])));
            filler = mk_hcom(*lv, dom, r, j, phi, tube_k, mk_inS(*lv, dom, phi, cap_fields[k]));
        } else {
            expr line_k = mk_interval_lambda(j, dom);
            results.push_back(mk_com(*lv, line_k, r, s, phi, tube_k, cap_fields[k]));
            filler = mk_com(*lv, line_k, r, j, phi, tube_k, cap_fields[k]);
        }
        cty = instantiate(binding_body(cty), filler);
    }
    return some_expr(mk_app(mk_app(mk_const(cname, const_levels(I)), Iargs), results));
}

/* ---------------------------------------------------------------------------------------------
   Exports
   --------------------------------------------------------------------------------------------- */
extern "C" LEAN_EXPORT object * lean_kernel_init_cubical(object * env) {
    return catch_kernel_exceptions<environment>([&]() { return environment(env).add_cubical(); });
}

/* cubicalWhnfCoreStep (env : Kernel.Environment) (lctx : LocalContext) (e : Expr) : Option Expr */
extern "C" LEAN_EXPORT object * lean_cubical_whnf_core_step(object * env, object * lctx, object * e) {
    environment kenv(env);
    local_ctx lc(lctx);
    expr ee(e);
    if (!kenv.is_cubical() || has_mvar(ee)) return mk_option_none();
    try {
        type_checker tc(kenv, lc);
        if (optional<expr> r = tc.cubical_whnf_core_step(ee))
            return mk_option_some(r->steal());
    } catch (throwable &) {
    }
    return mk_option_none();
}

/* cubicalCofibNormalize (env : Kernel.Environment) (lctx : LocalContext) (φ : Expr) : Option Expr */
extern "C" LEAN_EXPORT object * lean_cubical_cofib_normalize(object * env, object * lctx, object * phi) {
    environment kenv(env);
    local_ctx lc(lctx);
    expr e(phi);
    if (!kenv.is_cubical() || has_mvar(e)) return mk_option_none();
    try {
        type_checker tc(kenv, lc);
        return mk_option_some(dnf_to_expr(*tc.cofib_normalize(e)).steal());
    } catch (throwable &) {
    }
    return mk_option_none();
}

/* cubicalCofibEntails (env : Kernel.Environment) (lctx : LocalContext) (φ ψ : Expr) : Bool */
extern "C" LEAN_EXPORT uint8 lean_cubical_cofib_entails(object * env, object * lctx, object * phi, object * psi) {
    environment kenv(env);
    local_ctx lc(lctx);
    expr e1(phi), e2(psi);
    if (!kenv.is_cubical() || has_mvar(e1) || has_mvar(e2)) return false;
    try {
        type_checker tc(kenv, lc);
        return tc.cofib_entails(e1, e2);
    } catch (throwable &) {
    }
    return false;
}

void initialize_cubical() {
    g_cubical_ns  = new name("Cubical");
    mark_persistent(g_cubical_ns->raw());
    g_nat         = new name("Nat");
    mark_persistent(g_nat->raw());
    g_string      = new name("String");
    mark_persistent(g_string->raw());
    g_extensions  = new std::vector<cubical_extension>();
    g_prim_names  = new std::vector<name>(g_num_prims);
    g_prim_consts = new std::vector<expr>(g_num_prims);
    g_prim_map    = new std::unordered_map<name, cubical_prim, name_hash_fn, name_eq_fn>();
    auto reg = [&](cubical_prim p, std::initializer_list<char const *> const & cs) {
        name n = *g_cubical_ns;
        for (char const * c : cs) n = name(n, c);
        mark_persistent(n.raw());
        (*g_prim_names)[idx(p)] = n;
        expr c = mk_const(n);
        mark_persistent(c.raw());
        (*g_prim_consts)[idx(p)] = c;
        g_prim_map->insert(mk_pair(n, p));
    };
    reg(cubical_prim::SSet, {"SSet"});
    reg(cubical_prim::I, {"I"});
    reg(cubical_prim::I0, {"i0"});
    reg(cubical_prim::I1, {"i1"});
    reg(cubical_prim::F, {"F"});
    reg(cubical_prim::FEq, {"F", "eq"});
    reg(cubical_prim::FTop, {"F", "top"});
    reg(cubical_prim::FBot, {"F", "bot"});
    reg(cubical_prim::FAnd, {"F", "and"});
    reg(cubical_prim::FOr, {"F", "or"});
    reg(cubical_prim::FForall, {"F", "forall"});
    reg(cubical_prim::IsOne, {"IsOne"});
    reg(cubical_prim::IsOneOne, {"IsOne", "one"});
    reg(cubical_prim::IsOneInl, {"IsOne", "inl"});
    reg(cubical_prim::IsOneInr, {"IsOne", "inr"});
    reg(cubical_prim::IsOneFst, {"IsOne", "fst"});
    reg(cubical_prim::IsOneSnd, {"IsOne", "snd"});
    reg(cubical_prim::IsOnePair, {"IsOne", "pair"});
    reg(cubical_prim::Partial, {"Partial"});
    reg(cubical_prim::PartialP, {"PartialP"});
    reg(cubical_prim::Sys, {"sys"});
    reg(cubical_prim::Absurd, {"absurd"});
    reg(cubical_prim::Sub, {"Sub"});
    reg(cubical_prim::InS, {"inS"});
    reg(cubical_prim::OutS, {"outS"});
    reg(cubical_prim::PathP, {"PathP"});
    reg(cubical_prim::PathPLam, {"PathP", "lam"});
    reg(cubical_prim::PathPApp, {"PathP", "app"});
    reg(cubical_prim::Coe, {"coe"});
    reg(cubical_prim::Hcom, {"hcom"});
}

void finalize_cubical() {
    delete g_prim_map;
    delete g_prim_consts;
    delete g_prim_names;
    delete g_extensions;
    delete g_string;
    delete g_nat;
    delete g_cubical_ns;
}
}
