/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Higher inductive types and inductive families in cubical mode (doc/cubical/DESIGN.md, Sect. 4):
the path-constructor registry, boundary reduction, formal `T.hcom`/`T.transpX` reduction, and the
Kan operations `hcom`/`coe` on these types. Recursor generation is in `inductive.cpp`.
*/
#include "runtime/sstream.h"
#include "runtime/thread.h"
#include "util/name_generator.h"
#include "kernel/cubical_hit.h"
#include "kernel/inductive.h"
#include "kernel/instantiate.h"
#include "kernel/abstract.h"
#include "kernel/find_fn.h"
#include "kernel/kernel_exception.h"

namespace lean {
static name * g_hit_fresh = nullptr;

name mk_hit_hcom_name(name const & T) { return name(T, "hcom"); }
name mk_hit_transpX_name(name const & T) { return name(T, "transpX"); }
name mk_boundary_name(name const & c) { return name(c, "boundary"); }

static bool is_prim_app(expr const & e, cubical_prim p, size_t nargs) {
    if (get_cubical_prim_head(e) != p) return false;
    return get_app_num_args(e) == nargs;
}

/* Generator of placeholder free variables. They never escape, and are never given to the type
   checker: every term built with them is abstracted over them before it is used. */
class hit_fresh {
    name_generator m_ngen;
public:
    hit_fresh():m_ngen(*g_hit_fresh) {}
    expr next() { return mk_fvar(m_ngen.next()); }
};

static expr subst(expr const & e, expr const & x, expr const & t) {
    return instantiate(abstract(e, x), t);
}

static expr lam(char const * n, expr const & x, expr const & ty, expr const & body) {
    return mk_lambda(name(n), ty, abstract(body, x));
}

/* Beta-reduce `f a₁ … aₙ` as far as `f` is a lambda. The `aᵢ` must not have loose bound variables. */
static expr beta(expr f, std::initializer_list<expr> const & args) {
    auto it = args.begin();
    while (it != args.end() && is_lambda(f)) {
        f = instantiate(binding_body(f), *it);
        ++it;
    }
    for (; it != args.end(); ++it)
        f = mk_app(f, *it);
    return f;
}

static bool occurs_fvar(expr const & x, expr const & e) {
    if (!has_fvar(e)) return false;
    return static_cast<bool>(find(e, [&](expr const & t, unsigned) { return is_fvar(t) && fvar_name(t) == fvar_name(x); }));
}

/* ---------------------------------------------------------------------------------------------
   Registry
   --------------------------------------------------------------------------------------------- */

LEAN_THREAD_PTR(name_map<name>, g_pending_path_ctors);

pending_path_ctors_scope::pending_path_ctors_scope():m_saved(g_pending_path_ctors) {
    g_pending_path_ctors = &m_map;
}

pending_path_ctors_scope::~pending_path_ctors_scope() {
    g_pending_path_ctors = m_saved;
}

optional<inductive_val> get_formal_kan_inductive(environment const & env, name const & T) {
    optional<constant_info> hc = env.find(mk_hit_hcom_name(T));
    if (!hc || !hc->is_axiom()) return optional<inductive_val>();
    optional<constant_info> ti = env.find(T);
    if (!ti || !ti->is_inductive()) return optional<inductive_val>();
    return optional<inductive_val>(ti->to_inductive_val());
}

optional<name> get_path_ctor_boundary(environment const & env, name const & c) {
    if (g_pending_path_ctors) {
        if (name const * b = g_pending_path_ctors->find(c))
            return optional<name>(*b);
    }
    optional<constant_info> ci = env.find(c);
    if (!ci || !ci->is_constructor()) return optional<name>();
    optional<constant_info> ri = env.find(mk_rec_name(ci->to_constructor_val().get_induct()));
    if (!ri || !ri->is_recursor()) return optional<name>();
    for (recursor_rule const & rule : ri->to_recursor_val().get_rules()) {
        if (rule.get_cnstr() != c) continue;
        expr rhs = rule.get_rhs();
        while (is_lambda(rhs)) rhs = binding_body(rhs);
        expr const & fn = get_app_fn(rhs);
        if (!is_constant(fn) || const_name(fn) != get_cubical_prim_name(cubical_prim::OutS)) return optional<name>();
        name b = mk_boundary_name(c);
        optional<constant_info> bi = env.find(b);
        if (!bi || !bi->is_definition()) return optional<name>();
        return optional<name>(b);
    }
    return optional<name>();
}

/* The level `v` such that `T ps ix : Type v`, read from the `Sub.{v}` of the last binder of `T.hcom`. */
static optional<level> get_formal_level(environment const & env, name const & T, levels const & ls) {
    constant_info hc = env.get(mk_hit_hcom_name(T));
    if (length(hc.get_lparams()) != length(ls)) return none_level();
    expr t = instantiate_type_lparams(hc, ls);
    expr last;
    while (is_pi(t)) { last = binding_domain(t); t = binding_body(t); }
    if (!is_app(last)) return none_level();
    expr const & fn = get_app_fn(last);
    if (!is_constant(fn) || const_name(fn) != get_cubical_prim_name(cubical_prim::Sub) || !const_levels(fn)) return none_level();
    return some_level(head(const_levels(fn)));
}

/* Instantiate the first `args.size()` Pi binders of `t` with `args`. */
static optional<expr> instantiate_pis(expr t, size_t n, expr const * args) {
    for (size_t i = 0; i < n; i++) {
        if (!is_pi(t)) return none_expr();
        t = binding_body(t);
    }
    return some_expr(instantiate_rev(t, n, args));
}

/* ---------------------------------------------------------------------------------------------
   whnf_core step
   --------------------------------------------------------------------------------------------- */

static bool is_top(type_checker & tc, expr const & phi) {
    return tc.cofib_is_top(phi);
}

optional<expr> hit_whnf_core_step(type_checker & tc, expr const & e) {
    if (!is_app(e)) return none_expr();
    expr const & fn = get_app_fn(e);
    if (!is_constant(fn)) return none_expr();
    environment const & env = tc.env();
    name const & n = const_name(fn);
    buffer<expr> args;
    get_app_args(e, args);
    if (optional<name> b = get_path_ctor_boundary(env, n)) {
        constant_info bi = env.get(*b);
        if (length(bi.get_lparams()) != length(const_levels(fn))) return none_expr();
        expr t = instantiate_type_lparams(bi, const_levels(fn));
        optional<expr> body = instantiate_pis(t, args.size(), args.data());
        if (!body || !is_prim_app(*body, cubical_prim::Partial, 2)) return none_expr();
        expr phi = app_arg(app_fn(*body));
        if (is_top(tc, phi))
            return some_expr(mk_app(mk_app(mk_constant(*b, const_levels(fn)), args), mk_isone_one()));
        return none_expr();
    }
    if (n.is_atomic() || !n.is_string()) return none_expr();
    name T = n.get_prefix();
    std::string suffix = n.get_string().to_std_string();
    if (suffix == "hcom") {
        optional<inductive_val> ind = get_formal_kan_inductive(env, T);
        if (!ind) return none_expr();
        size_t k = ind->get_nparams() + ind->get_nindices();
        if (args.size() != k + 5) return none_expr();
        expr const & r = args[k], & s = args[k+1], & phi = args[k+2], & u = args[k+3], & cap = args[k+4];
        if (tc.interval_eq(r, s)) {
            optional<level> v = get_formal_level(env, T, const_levels(fn));
            if (!v) return none_expr();
            expr A = mk_app(mk_constant(T, const_levels(fn)), k, args.data());
            return some_expr(mk_outS(*v, A, phi, beta(u, {r}), cap));
        }
        if (is_top(tc, phi))
            return some_expr(beta(u, {s, mk_isone_one()}));
        return none_expr();
    }
    if (suffix == "transpX") {
        optional<inductive_val> ind = get_formal_kan_inductive(env, T);
        if (!ind || !env.find(n) || !env.get(n).is_axiom()) return none_expr();
        size_t k = ind->get_nparams() + ind->get_nindices();
        if (args.size() != k + 3) return none_expr();
        if (tc.interval_eq(args[k], args[k+1]))
            return some_expr(args[k+2]);
        return none_expr();
    }
    return none_expr();
}

optional<expr> hit_hcom(type_checker & tc, expr const & A, expr const & r, expr const & s, expr const & phi,
                        expr const & u, expr const & cap) {
    expr const & fn = get_app_fn(A);
    if (!is_constant(fn)) return none_expr();
    optional<inductive_val> ind = get_formal_kan_inductive(tc.env(), const_name(fn));
    if (!ind) return none_expr();
    buffer<expr> args;
    get_app_args(A, args);
    if (args.size() != ind->get_nparams() + ind->get_nindices()) return none_expr();
    expr r_ = mk_app(mk_constant(mk_hit_hcom_name(const_name(fn)), const_levels(fn)), args);
    return some_expr(mk_app({r_, r, s, phi, u, cap}));
}

/* ---------------------------------------------------------------------------------------------
   coe
   --------------------------------------------------------------------------------------------- */

class hit_coe_fn {
    type_checker &  m_tc;
    environment     m_env;
    expr            m_x;
    expr            m_Ax;
    expr            m_r;
    expr            m_s;
    name            m_T;
    levels          m_ls;
    inductive_val   m_ind;
    size_t          m_np;
    size_t          m_ni;
    buffer<expr>    m_ps;   /* parameters, as functions of `m_x` */
    buffer<expr>    m_ix;   /* indices, as functions of `m_x` */
    level           m_v;
    hit_fresh       m_fresh;

    expr line(expr const & e) { return lam("i", m_x, mk_interval_type(), e); }
    expr at(expr const & e, expr const & t) { return subst(e, m_x, t); }

    void at_all(buffer<expr> const & es, expr const & t, buffer<expr> & out) {
        for (expr const & e : es) out.push_back(at(e, t));
    }

    /* `v` with `e : Type v`, if `e` is a fibrant type. */
    optional<level> fibrant_level(expr const & e) {
        return m_tc.kan_level(e);
    }

    expr mk_T(buffer<expr> const & ps, buffer<expr> const & ix) {
        return mk_app(mk_app(mk_constant(m_T, m_ls), ps), ix);
    }

    /* `coe` pushed inside a formal composition. */
    optional<expr> coe_hcom(expr const & a) {
        buffer<expr> args;
        get_app_args(a, args);
        if (args.size() != m_np + m_ni + 5) return none_expr();
        expr const & r1 = args[m_np + m_ni], & s1 = args[m_np + m_ni + 1], & phi = args[m_np + m_ni + 2];
        expr const & u = args[m_np + m_ni + 3], & cap = args[m_np + m_ni + 4];
        expr L = line(m_Ax);
        expr j = m_fresh.next(), o = m_fresh.next();
        expr tube = lam("j", j, mk_interval_type(), lam("o", o, mk_isone(phi),
                        mk_coe(m_v, L, m_r, m_s, beta(u, {j, o}))));
        expr A_r = mk_app(mk_constant(m_T, m_ls), m_np + m_ni, args.data());
        expr cap_val = mk_outS(m_v, A_r, phi, beta(u, {r1}), cap);
        buffer<expr> ps_s, ix_s;
        at_all(m_ps, m_s, ps_s);
        at_all(m_ix, m_s, ix_s);
        expr new_cap = mk_inS(m_v, at(m_Ax, m_s), phi, mk_coe(m_v, L, m_r, m_s, cap_val));
        expr r_ = mk_app(mk_app(mk_constant(mk_hit_hcom_name(m_T), m_ls), ps_s), ix_s);
        return some_expr(mk_app({r_, r1, s1, phi, tube, new_cap}));
    }

    /* Path in the index telescope at `s` from `as(s)` to `bs(s)`, for index lines `as`, `bs` (functions
       of `m_x`) that agree at `r`: componentwise composition [CH, Sect. 5]. Returns one line per index. */
    optional<bool> mk_index_path(buffer<expr> const & ps, buffer<expr> const & as, buffer<expr> const & bs,
                                 buffer<expr> & qs) {
        constant_info Ti = m_env.get(m_T);
        expr t = instantiate_type_lparams(Ti, m_ls);
        optional<expr> ot = instantiate_pis(t, m_np, ps.data());
        if (!ot) return optional<bool>();
        t = *ot;
        expr J  = m_fresh.next();
        expr Iv = m_fresh.next();
        expr psi = mk_cof_or(mk_cof_eq(J, mk_i0()), mk_cof_eq(J, mk_i1()));
        buffer<expr> ys;   /* placeholders for the earlier indices */
        buffer<expr> Qs;   /* Q_k(J, Iv) */
        for (size_t k = 0; k < m_ni; k++) {
            if (!is_pi(t)) return optional<bool>();
            expr X = binding_domain(t);
            expr y = m_fresh.next();
            ys.push_back(y);
            t = instantiate(binding_body(t), y);
            /* level of the index type */
            expr Xa = X;
            for (size_t m = 0; m < k; m++) Xa = subst(Xa, ys[m], as[m]);
            optional<level> w = fibrant_level(Xa);
            if (!w) return optional<bool>();
            /* A_k = fun i' => X[x := i', y_m := Q_m(J, i')] */
            expr ip = m_fresh.next();
            expr Xi = at(X, ip);
            for (size_t m = 0; m < k; m++) Xi = subst(Xi, ys[m], subst(Qs[m], Iv, ip));
            expr Ak = lam("i", ip, mk_interval_type(), Xi);
            expr ip2 = m_fresh.next(), o = m_fresh.next(), o2 = m_fresh.next();
            expr sysA = lam("o", o2, mk_isone(psi), beta(Ak, {ip2}));
            expr fa = lam("o", o2, mk_isone(mk_cof_eq(J, mk_i0())), at(as[k], ip2));
            expr fb = lam("o", o2, mk_isone(mk_cof_eq(J, mk_i1())), at(bs[k], ip2));
            expr sys = mk_sys(*w, mk_cof_eq(J, mk_i0()), mk_cof_eq(J, mk_i1()), sysA, fa, fb);
            expr tube = lam("i", ip2, mk_interval_type(), lam("o", o, mk_isone(psi), mk_app(sys, o)));
            Qs.push_back(mk_com(*w, Ak, m_r, Iv, psi, tube, at(as[k], m_r)));
        }
        for (expr const & Q : Qs)
            qs.push_back(lam("j", J, mk_interval_type(), subst(Q, Iv, m_s)));
        return optional<bool>(true);
    }

    /* `coe` pushed through a constructor, with the boundary correction for path constructors and the
       index correction for inductive families. */
    optional<expr> coe_ctor(expr const & a, constructor_val const & cv) {
        buffer<expr> args;
        get_app_args(a, args);
        size_t nfields = cv.get_nfields();
        if (args.size() != m_np + nfields) return none_expr();
        name const & c = cv.to_constant_val().get_name();
        optional<name> bnd = get_path_ctor_boundary(m_env, c);
        constant_info ci = m_env.get(c);
        expr t = instantiate_type_lparams(ci, m_ls);
        optional<expr> ot = instantiate_pis(t, m_np, m_ps.data());
        if (!ot) return none_expr();
        t = *ot;
        size_t ndims = 0;
        if (bnd) {
            /* the interval arguments are the trailing binders of type `I` */
            expr it = t;
            buffer<bool> is_dim;
            while (is_pi(it)) { is_dim.push_back(binding_domain(it) == mk_interval_type()); it = binding_body(it); }
            size_t k = is_dim.size();
            while (k > 0 && is_dim[k-1]) { k--; ndims++; }
        }
        buffer<expr> fields;  /* as functions of m_x */
        for (size_t k = 0; k < nfields; k++) {
            if (!is_pi(t)) return none_expr();
            expr field = args[m_np + k];
            expr f;
            if (k >= nfields - ndims) {
                f = field;
            } else {
                expr D = binding_domain(t);
                optional<level> w = fibrant_level(D);
                if (!w) return none_expr();
                f = mk_coe(*w, line(D), m_r, m_x, field);
            }
            fields.push_back(f);
            t = instantiate(binding_body(t), f);
        }
        /* `t` is now `T ps(x) ix_c(x)` */
        buffer<expr> targs;
        get_app_args(t, targs);
        if (targs.size() != m_np + m_ni) return none_expr();
        buffer<expr> ps_s, fields_s, ixc_s;
        at_all(m_ps, m_s, ps_s);
        at_all(fields, m_s, fields_s);
        for (size_t k = m_np; k < targs.size(); k++) ixc_s.push_back(at(targs[k], m_s));
        expr res = mk_app(mk_app(mk_constant(c, m_ls), ps_s), fields_s);
        if (bnd) {
            expr bapp = mk_app(mk_app(mk_constant(*bnd, m_ls), m_ps), fields);
            expr bty  = m_tc.whnf_core(m_tc.infer(bapp));
            /* `Partial φ A` may already be unfolded to `IsOne φ → A` */
            expr phi;
            if (is_prim_app(bty, cubical_prim::Partial, 2)) {
                phi = app_arg(app_fn(bty));
            } else if (is_pi(bty) && is_prim_app(binding_domain(bty), cubical_prim::IsOne, 1)) {
                phi = app_arg(binding_domain(bty));
            } else {
                return none_expr();
            }
            if (occurs_fvar(m_x, phi)) return none_expr();
            expr Lc = line(t);
            expr j = m_fresh.next(), o = m_fresh.next();
            expr bnd_j = at(mk_app(bapp, o), j);
            expr tube  = lam("j", j, mk_interval_type(), lam("o", o, mk_isone(phi), mk_coe(m_v, Lc, j, m_s, bnd_j)));
            expr cap   = mk_inS(m_v, at(t, m_s), phi, res);
            expr hc    = mk_app(mk_app(mk_constant(mk_hit_hcom_name(m_T), m_ls), ps_s), ixc_s);
            res = mk_app({hc, m_s, m_r, phi, tube, cap});
        }
        if (m_ni == 0)
            return some_expr(res);
        buffer<expr> as, qs;
        for (size_t k = m_np; k < targs.size(); k++) as.push_back(targs[k]);
        if (!mk_index_path(m_ps, as, m_ix, qs)) return none_expr();
        expr tx = mk_app(mk_app(mk_constant(mk_hit_transpX_name(m_T), m_ls), ps_s), qs);
        return some_expr(mk_app({tx, mk_i0(), mk_i1(), res}));
    }

    /* `coe` with varying parameters pushed through `T.transpX {ps r} q⃗ r' s' y`: the index lines and `y`
       are coerced along the parameter line, then the index is corrected as for constructors. */
    optional<expr> coe_transpX(expr const & a) {
        buffer<expr> args;
        get_app_args(a, args);
        if (args.size() != m_np + m_ni + 3) return none_expr();
        expr const & r1 = args[m_np + m_ni], & s1 = args[m_np + m_ni + 1], & y = args[m_np + m_ni + 2];
        constant_info Ti = m_env.get(m_T);
        optional<expr> ot = instantiate_pis(instantiate_type_lparams(Ti, m_ls), m_np, m_ps.data());
        if (!ot) return none_expr();
        expr t = *ot;
        expr kp = m_fresh.next();
        buffer<expr> ys, Qx;   /* Qx[k]: the k-th index line coerced to `ps x`, as a function of `x` and `kp` */
        for (size_t k = 0; k < m_ni; k++) {
            if (!is_pi(t)) return none_expr();
            expr X = binding_domain(t);
            expr yk = m_fresh.next();
            ys.push_back(yk);
            t = instantiate(binding_body(t), yk);
            for (size_t m = 0; m < k; m++) X = subst(X, ys[m], Qx[m]);
            optional<level> w = fibrant_level(subst(X, kp, r1));
            if (!w) return none_expr();
            Qx.push_back(mk_coe(*w, line(X), m_r, m_x, beta(args[m_np + k], {kp})));
        }
        buffer<expr> ix_r1, qs_s, as, ps_s, qs;
        for (expr const & Q : Qx) {
            ix_r1.push_back(subst(Q, kp, r1));
            qs_s.push_back(lam("k", kp, mk_interval_type(), at(Q, m_s)));
            as.push_back(subst(Q, kp, s1));
        }
        at_all(m_ps, m_s, ps_s);
        expr y_x = mk_coe(m_v, line(mk_T(m_ps, ix_r1)), m_r, m_x, y);
        expr pushed = mk_app(mk_app(mk_constant(mk_hit_transpX_name(m_T), m_ls), ps_s), qs_s);
        pushed = mk_app({pushed, r1, s1, at(y_x, m_s)});
        if (!mk_index_path(m_ps, as, m_ix, qs)) return none_expr();
        expr tx = mk_app(mk_app(mk_constant(mk_hit_transpX_name(m_T), m_ls), ps_s), qs);
        return some_expr(mk_app({tx, mk_i0(), mk_i1(), pushed}));
    }

public:
    hit_coe_fn(type_checker & tc, expr const & x, expr const & Ax, expr const & r, expr const & s, name const & T,
               inductive_val const & ind, level const & v):
        m_tc(tc), m_env(tc.env()), m_x(x), m_Ax(Ax), m_r(r), m_s(s), m_T(T), m_ls(const_levels(get_app_fn(Ax))),
        m_ind(ind), m_np(ind.get_nparams()), m_ni(ind.get_nindices()), m_v(v) {
        buffer<expr> args;
        get_app_args(Ax, args);
        for (size_t k = 0; k < m_np; k++) m_ps.push_back(args[k]);
        for (size_t k = m_np; k < args.size(); k++) m_ix.push_back(args[k]);
    }

    optional<expr> operator()(expr const & a) {
        bool params_vary = false;
        for (expr const & p : m_ps)
            if (occurs_fvar(m_x, p)) params_vary = true;
        if (m_ni > 0 && !params_vary) {
            /* fixed parameters: `coe` in an inductive family is `transpX` along the index line */
            expr tx = mk_app(mk_constant(mk_hit_transpX_name(m_T), m_ls), m_ps);
            for (expr const & ix : m_ix) tx = mk_app(tx, line(ix));
            return some_expr(mk_app({tx, m_r, m_s, a}));
        }
        expr a1 = m_tc.whnf(a);
        expr const & fn = get_app_fn(a1);
        if (!is_constant(fn)) return none_expr();
        if (const_name(fn) == mk_hit_hcom_name(m_T))
            return coe_hcom(a1);
        if (m_ni > 0 && const_name(fn) == mk_hit_transpX_name(m_T))
            return coe_transpX(a1);
        optional<constant_info> ci = m_env.find(const_name(fn));
        if (ci && ci->is_constructor() && ci->to_constructor_val().get_induct() == m_T)
            return coe_ctor(a1, ci->to_constructor_val());
        return none_expr();
    }
};

optional<expr> hit_coe(type_checker & tc, expr const & x, expr const & Ax, expr const & r, expr const & s,
                       expr const & a) {
    expr const & fn = get_app_fn(Ax);
    if (!is_constant(fn) || !is_fvar(x)) return none_expr();
    optional<inductive_val> ind = get_formal_kan_inductive(tc.env(), const_name(fn));
    if (!ind) return none_expr();
    buffer<expr> args;
    get_app_args(Ax, args);
    if (args.size() != ind->get_nparams() + ind->get_nindices()) return none_expr();
    optional<level> v = get_formal_level(tc.env(), const_name(fn), const_levels(fn));
    if (!v) return none_expr();
    return hit_coe_fn(tc, x, Ax, r, s, const_name(fn), *ind, *v)(a);
}

static bool claims_inductive(environment const & env, name const & I) {
    return static_cast<bool>(get_formal_kan_inductive(env, I));
}

static optional<expr> ext_coe(type_checker & tc, cubical_coe_args const & a) {
    return hit_coe(tc, a.x, a.line_x, a.r, a.s, a.a);
}

static optional<expr> ext_hcom(type_checker & tc, cubical_hcom_args const & a) {
    return hit_hcom(tc, a.A_whnf, a.r, a.s, a.phi, a.tube, a.cap);
}

void initialize_cubical_hit() {
    g_hit_fresh = new name("_hit_fresh");
    mark_persistent(g_hit_fresh->raw());
    register_name_generator_prefix(*g_hit_fresh);
    cubical_extension ext;
    ext.m_name             = "hit";
    ext.m_claims_inductive = claims_inductive;
    ext.m_whnf_core_step   = hit_whnf_core_step;
    ext.m_coe              = ext_coe;
    ext.m_hcom             = ext_hcom;
    register_cubical_extension(ext);
}

void finalize_cubical_hit() {
    delete g_hit_fresh;
}
}
