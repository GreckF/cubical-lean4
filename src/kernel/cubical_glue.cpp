/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Glue types and composition in the universe (doc/cubical/DESIGN.md, Sect. 5): the command
`init_cubical_glue` (prelude shape check and installation of `Glue`, `glue`, `unglue`, `box`, `cap`),
their reduction and eta rules, and the Cartesian Kan operations ([ABCFHL] Sect. 2) on `Glue` types and
on the formal compositions `hcom {Type u} r s B A` in the universe.
*/
#include "runtime/flet.h"
#include "runtime/sstream.h"
#include "kernel/cubical.h"
#include "kernel/cubical_glue.h"
#include "kernel/type_checker.h"
#include "kernel/kernel_exception.h"
#include "kernel/instantiate.h"
#include "kernel/abstract.h"

namespace lean {
static name * g_Glue = nullptr;
static name * g_glue = nullptr;
static name * g_unglue = nullptr;
static name * g_box = nullptr;
static name * g_cap = nullptr;
static name * g_sigma = nullptr;
static name * g_sigma_mk = nullptr;
static name * g_isContr = nullptr;
static name * g_fiber = nullptr;
static name * g_isEquiv = nullptr;
static name * g_equiv = nullptr;
static name * g_equiv_mk = nullptr;
static name * g_coeIsEquiv = nullptr;

enum class glue_prim { None, Glue, glue, unglue, box, cap };

/* Number of explicit and implicit arguments of a saturated application. */
static size_t glue_prim_arity(glue_prim p) {
    switch (p) {
    case glue_prim::Glue:   return 4;
    case glue_prim::glue:   return 6;
    case glue_prim::unglue: return 5;
    case glue_prim::box:    return 7;
    case glue_prim::cap:    return 6;
    default:                return 0;
    }
}

/* The installed constants are axioms: users cannot add axioms in cubical mode, so a constant with one
   of these names that is an axiom was installed by `init_cubical_glue`. */
static glue_prim get_glue_prim(environment const & env, expr const & f) {
    if (!is_constant(f) || is_nil(const_levels(f))) return glue_prim::None;
    name const & n = const_name(f);
    glue_prim p;
    if (n == *g_Glue) p = glue_prim::Glue;
    else if (n == *g_glue) p = glue_prim::glue;
    else if (n == *g_unglue) p = glue_prim::unglue;
    else if (n == *g_box) p = glue_prim::box;
    else if (n == *g_cap) p = glue_prim::cap;
    else return glue_prim::None;
    optional<constant_info> info = env.find(n);
    if (!info || !info->is_axiom()) return glue_prim::None;
    return p;
}

/* `e` is a saturated application of `p`; stores its arguments. */
static bool is_glue_app(environment const & env, expr const & e, glue_prim p, buffer<expr> & args) {
    if (get_glue_prim(env, get_app_fn(e)) != p) return false;
    if (get_app_num_args(e) != glue_prim_arity(p)) return false;
    get_app_args(e, args);
    return true;
}

/* `e` is `@hcom.{l} (Sort (u+1)) r s φ B A` (a formal composition in the universe); stores `u` and
   the arguments `r s φ B A`. */
static bool is_hcomU(type_checker & tc, expr const & e, level & u, buffer<expr> & args) {
    if (!is_cubical_prim_head(e, cubical_prim::Hcom) || get_app_num_args(e) != 6) return false;
    buffer<expr> as;
    get_app_args(e, as);
    /* The type is not necessarily in whnf, e.g. `motive (T.hcom …)` in a HIT recursor's `com`. */
    expr U = is_sort(as[0]) ? as[0] : tc.whnf(as[0]);
    if (!is_sort(U)) return false;
    optional<level> l = dec_level(sort_level(U));
    if (!l) return false;
    u = *l;
    for (size_t k = 1; k < 6; k++) args.push_back(as[k]);
    return true;
}

/* ---------------------------------------------------------------------------------------------
   Builders
   --------------------------------------------------------------------------------------------- */
static expr mk_c(name const & n, level const & u) { return mk_const(n, levels(u)); }
static expr mk_c2(name const & n, level const & u) { return mk_const(n, levels(u, levels(u))); }

static expr mk_Glue(level const & u, expr const & A, expr const & phi, expr const & T, expr const & e) {
    return mk_app({mk_c(*g_Glue, u), A, phi, T, e});
}
static expr mk_glue(level const & u, expr const & A, expr const & phi, expr const & T, expr const & e,
                    expr const & t, expr const & a) {
    return mk_app({mk_c(*g_glue, u), A, phi, T, e, t, a});
}
static expr mk_unglue(level const & u, expr const & A, expr const & phi, expr const & T, expr const & e,
                      expr const & m) {
    return mk_app({mk_c(*g_unglue, u), A, phi, T, e, m});
}
static expr mk_box(level const & u, buffer<expr> const & h, expr const & b, expr const & a) {
    return mk_app({mk_c(*g_box, u), h[0], h[1], h[2], h[3], h[4], b, a});
}
static expr mk_cap(level const & u, buffer<expr> const & h, expr const & m) {
    return mk_app({mk_c(*g_cap, u), h[0], h[1], h[2], h[3], h[4], m});
}
static expr mk_type(level const & u) { return mk_sort(mk_succ(u)); }
/* `outS A : Type u` for the base `A : Sub (Type u) φ (B r)` of a formal composition `h = r s φ B A`. */
static expr mk_hcomU_base(level const & u, buffer<expr> const & h) {
    return mk_outS(mk_succ(u), mk_type(u), h[2], mk_app(h[3], h[0]), h[4]);
}
static expr mk_hcomU(level const & u, buffer<expr> const & h) {
    return mk_hcom(mk_succ(u), mk_type(u), h[0], h[1], h[2], h[3], h[4]);
}
static expr mk_toFun(expr const & e) { return mk_proj(*g_equiv, 0, e); }
static expr mk_isEquivOf(expr const & e) { return mk_proj(*g_equiv, 1, e); }
static expr mk_fst(expr const & e) { return mk_proj(*g_sigma, 0, e); }
static expr mk_snd(expr const & e) { return mk_proj(*g_sigma, 1, e); }
static expr mk_fiber(level const & u, expr const & T, expr const & A, expr const & f, expr const & y) {
    return mk_app({mk_c2(*g_fiber, u), T, A, f, y});
}
static expr mk_sigma_mk(level const & u, expr const & T, expr const & B, expr const & a, expr const & b) {
    return mk_app({mk_c2(*g_sigma_mk, u), T, B, a, b});
}
static expr mk_cof_forall(expr const & f) { return mk_app(mk_cubical_const(cubical_prim::FForall), f); }
/* constant line `fun _ => A` (`A` closed) */
static expr mk_cline(expr const & A) { return mk_lambda("_", mk_interval_type(), A); }
static expr mk_refl(level const & u, expr const & A, expr const & a) {
    return mk_path_lam(u, mk_cline(A), mk_lambda("j", mk_interval_type(), a));
}
static expr subst(expr const & e, expr const & x, expr const & t) { return instantiate(abstract(e, x), t); }

/* Fresh locals and abstraction over them, restoring the local context on destruction. */
class builder {
    type_checker &  m_tc;
    flet<local_ctx> m_save;
public:
    builder(type_checker & tc):m_tc(tc), m_save(tc.lctx(), tc.lctx()) {}
    expr local(char const * n, expr const & ty) { return m_tc.mk_fresh_local(name(n), ty); }
    expr ivar(char const * n) { return local(n, mk_interval_type()); }
    expr isone(char const * n, expr const & phi) { return local(n, mk_isone(phi)); }
    expr lam(expr const & x, expr const & b) { return m_tc.lctx().mk_lambda(x, b); }
    expr lam(expr const & x, expr const & y, expr const & b) { return m_tc.lctx().mk_lambda({x, y}, b); }
};

/* `sys φ ψ a b` for constant type `A` */
static expr mk_csys(level const & u, expr const & phi, expr const & psi, expr const & A, expr const & a, expr const & b) {
    return mk_sys(u, phi, psi, mk_const_partial(mk_cof_or(phi, psi), A), a, b);
}

/* ---------------------------------------------------------------------------------------------
   Reduction
   --------------------------------------------------------------------------------------------- */
static optional<expr> glue_whnf_core_step(type_checker & tc, expr const & e) {
    expr const & f = get_app_fn(e);
    glue_prim p = get_glue_prim(tc.env(), f);
    if (p == glue_prim::None) return none_expr();
    size_t n = glue_prim_arity(p);
    buffer<expr> args;
    get_app_args(e, args);
    if (args.size() < n) return none_expr();
    level u = head(const_levels(f));
    auto rest = [&](expr const & r) { return some_expr(mk_app(r, args.size() - n, args.data() + n)); };
    expr one = mk_isone_one();
    /* `fun o => coe (fun k => B k o) s r (b o)`, the boundary of `box b a` (`h = r s φ B A`). */
    auto box_partial = [&](buffer<expr> const & h, expr const & b) {
        expr line = mk_lambda("k", mk_interval_type(), mk_app(h[3], mk_bvar(0), mk_bvar(1)));
        return mk_lambda("o", mk_isone(h[2]), mk_coe(u, line, h[1], h[0], mk_app(b, mk_bvar(0))));
    };
    switch (p) {
    case glue_prim::Glue:
        if (tc.cofib_is_top(args[1])) return rest(mk_app(args[2], one));
        return none_expr();
    case glue_prim::glue:
        if (tc.cofib_is_top(args[1])) return rest(mk_app(args[4], one));
        return none_expr();
    case glue_prim::unglue: {
        buffer<expr> g;
        expr m = tc.whnf(args[4]);
        if (is_glue_app(tc.env(), m, glue_prim::glue, g)) {
            /* fun o => (e o).toFun (t o) */
            expr pe = mk_lambda("o", mk_isone(g[1]), mk_app(mk_toFun(mk_app(g[3], mk_bvar(0))), mk_app(g[4], mk_bvar(0))));
            return rest(mk_outS(u, g[0], g[1], pe, g[5]));
        }
        if (tc.cofib_is_top(args[1])) return rest(mk_app(mk_toFun(mk_app(args[3], one)), args[4]));
        return none_expr();
    }
    case glue_prim::box: {
        buffer<expr> h;
        h.append(5, args.data());
        if (tc.interval_eq(args[0], args[1]))
            return rest(mk_outS(u, mk_hcomU_base(u, h), args[2], box_partial(h, args[5]), args[6]));
        if (tc.cofib_is_top(args[2])) return rest(mk_app(args[5], one));
        return none_expr();
    }
    case glue_prim::cap: {
        buffer<expr> b;
        expr m = tc.whnf(args[5]);
        if (is_glue_app(tc.env(), m, glue_prim::box, b)) {
            buffer<expr> h;
            h.append(5, b.data());
            return rest(mk_outS(u, mk_hcomU_base(u, h), b[2], box_partial(h, b[5]), b[6]));
        }
        if (tc.interval_eq(args[0], args[1])) return rest(args[5]);
        if (tc.cofib_is_top(args[2])) {
            expr line = mk_lambda("k", mk_interval_type(), mk_app(args[3], mk_bvar(0), one));
            return rest(mk_coe(u, line, args[1], args[0], args[5]));
        }
        return none_expr();
    }
    default:
        return none_expr();
    }
}

/* ---------------------------------------------------------------------------------------------
   hcom
   --------------------------------------------------------------------------------------------- */

/* hcom {Glue A T e} r s ψ tube cap
   = glue (fun o => hcom {T o} r s tube cap)
          (inS (hcom {A} r s [ψ ↦ i. unglue (tube i), φ ↦ i. (e o).toFun (hcom {T o} r i tube cap)] (unglue cap))) */
static expr glue_hcom(type_checker & tc, cubical_hcom_args const & h, level const & u, buffer<expr> const & g) {
    builder b(tc);
    expr const & A = g[0], & phi = g[1], & T = g[2], & E = g[3];
    expr const & psi = h.phi;
    expr M0 = mk_outS(h.u, h.A, psi, mk_app(h.tube, h.r), h.cap);
    expr i    = b.ivar("i");
    expr o    = b.isone("o", phi);
    expr opsi = b.isone("o", psi);
    expr To   = mk_app(T, o);
    auto tT = [&](expr const & t) { return mk_hcom(u, To, h.r, t, psi, h.tube, h.cap); };
    expr br1  = b.lam(opsi, mk_unglue(u, A, phi, T, E, mk_app(h.tube, i, opsi)));
    expr br2  = b.lam(o, mk_app(mk_toFun(mk_app(E, o)), tT(i)));
    expr phi2 = mk_cof_or(psi, phi);
    expr tube = b.lam(i, mk_csys(u, psi, phi, A, br1, br2));
    expr a    = mk_hcom(u, A, h.r, h.s, phi2, tube, mk_inS(u, A, phi2, mk_unglue(u, A, phi, T, E, M0)));
    return mk_glue(u, A, phi, T, E, b.lam(o, tT(h.s)), mk_inS(u, A, phi, a));
}

/* hcom {hcom {Type u} r s φ B A} r' s' ψ tube cap
   = box (fun o => hcom {B s o} r' s' tube cap)
         (inS (hcom {outS A} r' s' [ψ ↦ i. cap (tube i), φ ↦ i. coe (B · o) s r (hcom {B s o} r' i tube cap),
                                    r = s ↦ i. hcom {outS A} r' i tube cap] (cap cap))) */
static expr hcomU_hcom(type_checker & tc, cubical_hcom_args const & c, level const & u, buffer<expr> const & h) {
    builder b(tc);
    expr const & r = h[0], & s = h[1], & phi = h[2], & B = h[3];
    expr Ab   = mk_hcomU_base(u, h);
    expr const & psi = c.phi;
    expr M0   = mk_outS(c.u, c.A, psi, mk_app(c.tube, c.r), c.cap);
    expr rho  = mk_cof_eq(r, s);
    expr i    = b.ivar("i");
    expr k    = b.ivar("k");
    expr o    = b.isone("o", phi);
    expr opsi = b.isone("o", psi);
    expr orho = b.isone("o", rho);
    expr Bso  = mk_app(B, s, o);
    auto tB = [&](expr const & t) { return mk_hcom(u, Bso, c.r, t, psi, c.tube, c.cap); };
    expr lineBo = b.lam(k, mk_app(B, k, o));
    expr br_psi = b.lam(opsi, mk_cap(u, h, mk_app(c.tube, i, opsi)));
    expr br_phi = b.lam(o, mk_coe(u, lineBo, s, r, tB(i)));
    expr br_rho = b.lam(orho, mk_hcom(u, Ab, c.r, i, psi, c.tube, c.cap));
    expr c1   = mk_cof_or(psi, phi);
    expr c2   = mk_cof_or(c1, rho);
    expr tube = b.lam(i, mk_csys(u, c1, rho, Ab, mk_csys(u, psi, phi, Ab, br_psi, br_phi), br_rho));
    expr a    = mk_hcom(u, Ab, c.r, c.s, c2, tube, mk_inS(u, Ab, c2, mk_cap(u, h, M0)));
    return mk_box(u, h, b.lam(o, tB(c.s)), mk_inS(u, Ab, phi, a));
}

static optional<expr> glue_hcom_hook(type_checker & tc, cubical_hcom_args const & h) {
    buffer<expr> args;
    if (is_glue_app(tc.env(), h.A_whnf, glue_prim::Glue, args))
        return some_expr(glue_hcom(tc, h, head(const_levels(get_app_fn(h.A_whnf))), args));
    level u;
    if (is_hcomU(tc, h.A_whnf, u, args) && tc.env().find(*g_cap))
        return some_expr(hcomU_hcom(tc, h, u, args));
    return none_expr();
}

/* ---------------------------------------------------------------------------------------------
   coe
   --------------------------------------------------------------------------------------------- */

/* coe (x. Glue A_x T_x e_x) r s M, see DESIGN 5.3. */
static expr glue_coe(type_checker & tc, cubical_coe_args const & c, level const & u, buffer<expr> const & g) {
    builder b(tc);
    expr const & x = c.x;
    expr const & Ax = g[0], & phix = g[1], & Tx = g[2], & Ex = g[3];
    expr const & r = c.r, & s = c.s, & M = c.a;
    expr one = mk_isone_one();
    expr psi   = mk_cof_forall(mk_interval_lambda(x, phix));
    expr lineT = mk_interval_lambda(x, mk_app(Tx, one));
    auto PhiT  = [&](expr const & t) { return mk_coe(u, lineT, r, t, M); };
    auto unglue_at = [&](expr const & t, expr const & m) {
        return mk_unglue(u, subst(Ax, x, t), subst(phix, x, t), subst(Tx, x, t), subst(Ex, x, t), m);
    };
    expr i    = b.ivar("i");
    expr j    = b.ivar("j");
    expr opsi = b.isone("o", psi);
    expr P    = mk_com(u, mk_interval_lambda(x, Ax), r, s, psi, b.lam(i, opsi, unglue_at(i, PhiT(i))), unglue_at(r, M));
    expr As = subst(Ax, x, s), phis = subst(phix, x, s), Ts = subst(Tx, x, s), Es = subst(Ex, x, s);
    expr rho  = mk_cof_eq(r, s);
    expr o    = b.isone("o", phis);
    expr To   = mk_app(Ts, o);
    expr f    = mk_toFun(mk_app(Es, o));
    expr fib  = mk_fiber(u, To, As, f, P);
    expr y    = b.local("y", To);
    expr beta = b.lam(y, mk_pathp(u, mk_cline(As), mk_app(f, y), P));
    expr reflP = mk_refl(u, As, P);
    expr C      = mk_app(mk_isEquivOf(mk_app(Es, o)), P);
    expr center = mk_fst(C), contr = mk_snd(C);
    expr chi  = mk_cof_or(psi, rho);
    expr Y    = mk_csys(u, psi, rho, fib, mk_const_partial(psi, mk_sigma_mk(u, To, beta, PhiT(s), reflP)),
                        mk_const_partial(rho, mk_sigma_mk(u, To, beta, M, reflP)));
    expr oc   = b.isone("o", chi);
    expr Yo   = mk_app(Y, oc);
    expr R    = mk_hcom(u, fib, mk_i0(), mk_i1(), chi,
                        b.lam(j, oc, mk_path_app(u, mk_cline(fib), center, Yo, mk_app(contr, Yo), j)),
                        mk_inS(u, fib, chi, center));
    expr R1 = mk_fst(R), R2 = mk_snd(R);
    expr d    = mk_cof_or(phis, rho);
    expr br   = b.lam(o, mk_path_app(u, mk_cline(As), mk_app(f, R1), P, R2, j));
    expr a    = mk_hcom(u, As, mk_i1(), mk_i0(), d, b.lam(j, mk_csys(u, phis, rho, As, br, mk_const_partial(rho, P))),
                        mk_inS(u, As, d, P));
    return mk_glue(u, As, phis, Ts, Es, b.lam(o, R1), mk_inS(u, As, phis, a));
}

/* coe (x. hcom {Type u} r_x s_x φ_x B_x A_x) r' s' M, see DESIGN 5.3. */
static optional<expr> hcomU_coe(type_checker & tc, cubical_coe_args const & c, level const & u, buffer<expr> const & hx) {
    optional<constant_info> cie = tc.env().find(*g_coeIsEquiv);
    if (!cie) return none_expr();
    builder b(tc);
    expr const & x = c.x;
    expr const & r = c.r, & s = c.s, & M = c.a;
    auto h_at = [&](expr const & t, buffer<expr> & h) {
        for (expr const & e : hx) h.push_back(subst(e, x, t));
    };
    expr Abx  = mk_hcomU_base(u, hx);
    auto cap_at = [&](expr const & t, expr const & m) {
        buffer<expr> h;
        h_at(t, h);
        return mk_cap(u, h, m);
    };
    expr psi  = mk_cof_forall(mk_interval_lambda(x, mk_cof_or(hx[2], mk_cof_eq(hx[0], hx[1]))));
    auto PhiT = [&](expr const & t) { return mk_coe(u, c.line, r, t, M); };
    expr i    = b.ivar("i");
    expr j    = b.ivar("j");
    expr k    = b.ivar("k");
    expr opsi = b.isone("o", psi);
    expr P    = mk_com(u, mk_interval_lambda(x, Abx), r, s, psi, b.lam(i, opsi, cap_at(i, PhiT(i))), cap_at(r, M));
    buffer<expr> h;
    h_at(s, h);
    expr const & rh = h[0], & sh = h[1], & phih = h[2], & Bh = h[3];
    expr Ah   = mk_hcomU_base(u, h);
    expr rho  = mk_cof_eq(rh, sh);
    expr eps  = mk_cof_eq(r, s);
    expr o    = b.isone("o", phih);
    expr lineBo = b.lam(k, mk_app(Bh, k, o));
    expr Bs   = mk_app(Bh, sh, o);
    expr y    = b.local("y", Bs);
    expr fn   = b.lam(y, mk_coe(u, lineBo, sh, rh, y));
    expr fib  = mk_fiber(u, Bs, Ah, fn, P);
    expr z    = b.local("z", Bs);
    expr beta = b.lam(z, mk_pathp(u, mk_cline(Ah), mk_coe(u, lineBo, sh, rh, z), P));
    expr reflP = mk_refl(u, Ah, P);
    expr C    = mk_app(mk_app(mk_c(*g_coeIsEquiv, u), lineBo, sh, rh), P);
    expr center = mk_fst(C), contr = mk_snd(C);
    expr c1   = mk_cof_or(psi, rho);
    expr chi  = mk_cof_or(c1, eps);
    auto pt   = [&](expr const & v) { return mk_sigma_mk(u, Bs, beta, v, reflP); };
    expr Y    = mk_csys(u, c1, eps, fib,
                        mk_csys(u, psi, rho, fib, mk_const_partial(psi, pt(PhiT(s))), mk_const_partial(rho, pt(P))),
                        mk_const_partial(eps, pt(M)));
    expr oc   = b.isone("o", chi);
    expr Yo   = mk_app(Y, oc);
    expr R    = mk_hcom(u, fib, mk_i0(), mk_i1(), chi,
                        b.lam(j, oc, mk_path_app(u, mk_cline(fib), center, Yo, mk_app(contr, Yo), j)),
                        mk_inS(u, fib, chi, center));
    expr R1 = mk_fst(R), R2 = mk_snd(R);
    expr d1   = mk_cof_or(phih, rho);
    expr d2   = mk_cof_or(d1, eps);
    expr br   = b.lam(o, mk_path_app(u, mk_cline(Ah), mk_coe(u, lineBo, sh, rh, R1), P, R2, j));
    expr tube = b.lam(j, mk_csys(u, d1, eps, Ah, mk_csys(u, phih, rho, Ah, br, mk_const_partial(rho, P)),
                                 mk_const_partial(eps, P)));
    expr a    = mk_hcom(u, Ah, mk_i1(), mk_i0(), d2, tube, mk_inS(u, Ah, d2, P));
    return some_expr(mk_box(u, h, b.lam(o, R1), mk_inS(u, Ah, phih, a)));
}

static optional<expr> glue_coe_hook(type_checker & tc, cubical_coe_args const & c) {
    buffer<expr> args;
    if (is_glue_app(tc.env(), c.line_x, glue_prim::Glue, args))
        return some_expr(glue_coe(tc, c, head(const_levels(get_app_fn(c.line_x))), args));
    level u;
    if (is_hcomU(tc, c.line_x, u, args) && tc.env().find(*g_cap))
        return hcomU_coe(tc, c, u, args);
    return none_expr();
}

/* ---------------------------------------------------------------------------------------------
   Eta: at `Glue A T e` (resp. a formal composition), if one side is `glue` (resp. `box`), compare
   `unglue` (resp. `cap`) and, under `φ`, the terms themselves.
   --------------------------------------------------------------------------------------------- */
static lbool glue_is_def_eq(type_checker & tc, expr const & t, expr const & s) {
    environment const & env = tc.env();
    glue_prim pt = get_glue_prim(env, get_app_fn(t));
    glue_prim ps = get_glue_prim(env, get_app_fn(s));
    bool is_glue = pt == glue_prim::glue || ps == glue_prim::glue;
    bool is_box  = pt == glue_prim::box || ps == glue_prim::box;
    if (!is_glue && !is_box) return l_undef;
    expr ty = tc.whnf(tc.infer(t));
    buffer<expr> args;
    level u;
    if (is_glue && is_glue_app(env, ty, glue_prim::Glue, args)) {
        level ul = head(const_levels(get_app_fn(ty)));
        if (!tc.is_def_eq(mk_unglue(ul, args[0], args[1], args[2], args[3], t),
                          mk_unglue(ul, args[0], args[1], args[2], args[3], s)))
            return l_undef;
        return tc.is_def_eq_under(args[1], t, s) ? l_true : l_undef;
    }
    if (is_box && is_hcomU(tc, ty, u, args)) {
        if (!tc.is_def_eq(mk_cap(u, args, t), mk_cap(u, args, s)))
            return l_undef;
        return tc.is_def_eq_under(args[2], t, s) ? l_true : l_undef;
    }
    return l_undef;
}

/* ---------------------------------------------------------------------------------------------
   `init_cubical_glue`
   --------------------------------------------------------------------------------------------- */
environment environment::add_cubical_glue() const {
    if (!is_cubical())
        throw kernel_exception(*this, "`init_cubical_glue` requires a cubical environment");
    for (name const * n : {g_Glue, g_glue, g_unglue, g_box, g_cap})
        check_name(*n);
    type_checker tc(*this);
    name un("u"), vn("v");
    level u = mk_univ_param(un), v = mk_univ_param(vn);
    level uv = mk_max(u, v);
    auto fail = [&](sstream const & msg) {
        throw kernel_exception(*this, sstream() << "`init_cubical_glue`: " << msg.str());
    };
    auto get = [&](name const & n, unsigned nlps) {
        optional<constant_info> info = find(n);
        if (!info) fail(sstream() << "the prelude must define '" << n << "'");
        if (length(info->get_lparams()) != nlps)
            fail(sstream() << "'" << n << "' must have " << nlps << " universe parameter(s)");
        return *info;
    };
    levels lu(u), luv(u, levels(v));
    auto check_type = [&](constant_info const & info, levels const & ls, expr const & expected) {
        if (!tc.is_def_eq(instantiate_type_lparams(info, ls), expected))
            fail(sstream() << "'" << info.get_name() << "' does not have the expected type");
    };
    auto check_def = [&](name const & n, levels const & ls, expr const & ty, expr const & val) {
        constant_info info = get(n, static_cast<unsigned>(length(ls)));
        if (!info.is_definition())
            fail(sstream() << "'" << n << "' must be a definition");
        check_type(info, ls, ty);
        if (!tc.is_def_eq(instantiate_value_lparams(info, ls), val))
            fail(sstream() << "'" << n << "' does not have the expected definition");
    };
    auto check_struct = [&](name const & n, name const & mk, expr const & ty, expr const & mk_ty) {
        constant_info info = get(n, 2);
        if (!info.is_inductive())
            fail(sstream() << "'" << n << "' must be a structure");
        inductive_val iv = info.to_inductive_val();
        if (iv.get_nparams() != 2 || iv.get_nindices() != 0 || iv.is_rec() || length(iv.get_cnstrs()) != 1 ||
            head(iv.get_cnstrs()) != mk || length(iv.get_all()) != 1)
            fail(sstream() << "'" << n << "' must be a non-recursive structure with two parameters and constructor '"
                 << mk << "'");
        check_type(info, luv, ty);
        check_type(get(mk, 2), luv, mk_ty);
    };
    local_ctx lctx;
    name_generator ngen;
    auto loc = [&](char const * n, expr const & t) { return lctx.mk_local_decl(ngen, n, t); };
    auto ploc = [&](char const * n, expr const & t) { return lctx.mk_local_decl(ngen, n, t, mk_implicit_binder_info()); };
    auto pi = [&](std::initializer_list<expr> const & xs, expr const & bd) { return lctx.mk_pi(xs.size(), xs.begin(), bd); };
    auto lam = [&](std::initializer_list<expr> const & xs, expr const & bd) { return lctx.mk_lambda(xs.size(), xs.begin(), bd); };
    expr I = mk_interval_type();
    auto path = [&](level const & l, expr const & A, expr const & a, expr const & b) {
        return mk_pathp(l, mk_cline(A), a, b);
    };
    auto sigma = [&](level const & l1, level const & l2, expr const & A, expr const & B) {
        return mk_app(mk_const(*g_sigma, levels(l1, levels(l2))), A, B);
    };
    /* Sigma */
    {
        expr al = ploc("α", mk_type(u));
        expr be = ploc("β", mk_arrow(al, mk_type(v)));
        expr x  = loc("fst", al);
        check_struct(*g_sigma, *g_sigma_mk, pi({al}, mk_arrow(mk_arrow(al, mk_type(v)), mk_type(uv))),
                     pi({al, be, x}, mk_arrow(mk_app(be, x), sigma(u, v, al, be))));
    }
    /* isContr */
    {
        expr A = loc("A", mk_type(u));
        expr x = loc("x", A), y = loc("y", A);
        check_def(*g_isContr, lu, mk_arrow(mk_type(u), mk_type(u)),
                  lam({A}, sigma(u, u, A, lam({x}, pi({y}, path(u, A, x, y))))));
    }
    /* fiber */
    {
        expr A = ploc("A", mk_type(u)), B = ploc("B", mk_type(v));
        expr f = loc("f", mk_arrow(A, B)), y = loc("y", B), x = loc("x", A);
        check_def(*g_fiber, luv, pi({A, B}, mk_arrow(mk_arrow(A, B), mk_arrow(B, mk_type(uv)))),
                  lam({A, B, f, y}, sigma(u, v, A, lam({x}, path(v, B, mk_app(f, x), y)))));
    }
    /* isEquiv */
    {
        expr A = ploc("A", mk_type(u)), B = ploc("B", mk_type(v));
        expr f = loc("f", mk_arrow(A, B)), y = loc("y", B);
        expr fib = mk_app({mk_const(*g_fiber, luv), A, B, f, y});
        check_def(*g_isEquiv, luv, pi({A, B}, mk_arrow(mk_arrow(A, B), mk_type(uv))),
                  lam({A, B, f}, pi({y}, mk_app(mk_const(*g_isContr, levels(uv)), fib))));
    }
    /* Equiv */
    {
        expr A = ploc("A", mk_type(u)), B = ploc("B", mk_type(v));
        expr f = loc("toFun", mk_arrow(A, B));
        expr ie = mk_app({mk_const(*g_isEquiv, luv), A, B, f});
        check_struct(*g_equiv, *g_equiv_mk, mk_arrow(mk_type(u), mk_arrow(mk_type(v), mk_type(uv))),
                     pi({A, B, f}, mk_arrow(ie, mk_app(mk_const(*g_equiv, luv), A, B))));
    }
    /* coeIsEquiv */
    {
        constant_info info = get(*g_coeIsEquiv, 1);
        if (info.is_axiom())
            fail(sstream() << "'" << *g_coeIsEquiv << "' must not be an axiom");
        expr A = loc("A", mk_arrow(I, mk_type(u)));
        expr r = loc("r", I), s = loc("s", I);
        expr a = loc("a", mk_app(A, r));
        expr fn = lam({a}, mk_coe(u, A, r, s, a));
        check_type(info, lu, pi({A, r, s}, mk_app({mk_const(*g_isEquiv, levels(u, levels(u))), mk_app(A, r), mk_app(A, s), fn})));
    }

    environment new_env = *this;
    names us(un);
    level u1 = mk_succ(u);
    expr F = mk_cofib_type();
    auto partial = [&](level const & l, expr const & phi, expr const & A) {
        return mk_app(mk_cubical_const(cubical_prim::Partial, levels(l)), phi, A);
    };
    auto partialP = [&](expr const & phi, expr const & A) {
        return mk_app(mk_cubical_const(cubical_prim::PartialP, levels(u)), phi, A);
    };
    auto sub = [&](level const & l, expr const & A, expr const & phi, expr const & p) {
        return mk_app(mk_cubical_const(cubical_prim::Sub, levels(l)), A, phi, p);
    };
    auto equiv = [&](expr const & A, expr const & B) { return mk_app(mk_const(*g_equiv, levels(u, levels(u))), A, B); };
    buffer<name> added;
    auto ax = [&](name const & n, expr const & type) {
        new_env.add_core(constant_info(axiom_val(n, us, type, false)));
        added.push_back(n);
    };
    /* Glue */
    {
        expr A   = loc("A", mk_type(u));
        expr phi = ploc("φ", F);
        expr T   = loc("T", partial(u1, phi, mk_type(u)));
        expr o   = loc("o", mk_isone(phi));
        expr E   = loc("e", partialP(phi, lam({o}, equiv(mk_app(T, o), A))));
        ax(*g_Glue, pi({A, phi, T, E}, mk_type(u)));
        expr Ai = ploc("A", mk_type(u)), Ti = ploc("T", partial(u1, phi, mk_type(u)));
        expr Ei = ploc("e", partialP(phi, lam({o}, equiv(mk_app(Ti, o), Ai))));
        expr G  = mk_Glue(u, Ai, phi, Ti, Ei);
        expr t  = loc("t", partialP(phi, Ti));
        expr a  = loc("a", sub(u, Ai, phi, lam({o}, mk_app(mk_toFun(mk_app(Ei, o)), mk_app(t, o)))));
        ax(*g_glue, pi({Ai, phi, Ti, Ei, t, a}, G));
        expr g  = loc("g", G);
        ax(*g_unglue, pi({Ai, phi, Ti, Ei, g}, Ai));
    }
    /* box, cap */
    {
        expr r = ploc("r", I), s = ploc("s", I), phi = ploc("φ", F);
        expr i = loc("i", I);
        expr B = ploc("B", pi({i}, partial(u1, phi, mk_type(u))));
        expr A = ploc("A", sub(u1, mk_type(u), phi, mk_app(B, r)));
        buffer<expr> h;
        h.push_back(r); h.push_back(s); h.push_back(phi); h.push_back(B); h.push_back(A);
        expr H  = mk_hcomU(u, h);
        expr Ab = mk_hcomU_base(u, h);
        expr o  = loc("o", mk_isone(phi));
        expr b  = loc("b", partialP(phi, mk_app(B, s)));
        expr line = lam({i}, mk_app(B, i, o));
        expr a  = loc("a", sub(u, Ab, phi, lam({o}, mk_coe(u, line, s, r, mk_app(b, o)))));
        ax(*g_box, pi({r, s, phi, B, A, b, a}, H));
        expr x  = loc("x", H);
        ax(*g_cap, pi({r, s, phi, B, A, x}, Ab));
    }
    /* Self-check: the installed types are well formed. */
    type_checker tc2(new_env);
    for (name const & n : added) {
        constant_info info = new_env.get(n);
        expr st = tc2.check(info.get_type(), info.get_lparams());
        tc2.ensure_sort_or_sset(st, info.get_type());
    }
    return new_env;
}

extern "C" LEAN_EXPORT object * lean_kernel_init_cubical_glue(object * env) {
    return catch_kernel_exceptions<environment>([&]() { return environment(env).add_cubical_glue(); });
}

void initialize_cubical_glue() {
    auto mk = [](std::initializer_list<char const *> const & cs) {
        name n;
        for (char const * c : cs) n = name(n, c);
        name * r = new name(n);
        mark_persistent(r->raw());
        return r;
    };
    g_Glue       = mk({"Cubical", "Glue"});
    g_glue       = mk({"Cubical", "glue"});
    g_unglue     = mk({"Cubical", "unglue"});
    g_box        = mk({"Cubical", "box"});
    g_cap        = mk({"Cubical", "cap"});
    g_sigma      = mk({"Sigma"});
    g_sigma_mk   = mk({"Sigma", "mk"});
    g_isContr    = mk({"Cubical", "isContr"});
    g_fiber      = mk({"Cubical", "fiber"});
    g_isEquiv    = mk({"Cubical", "isEquiv"});
    g_equiv      = mk({"Cubical", "Equiv"});
    g_equiv_mk   = mk({"Cubical", "Equiv", "mk"});
    g_coeIsEquiv = mk({"Cubical", "coeIsEquiv"});
    cubical_extension ext;
    ext.m_name           = "glue";
    ext.m_whnf_core_step = glue_whnf_core_step;
    ext.m_coe            = glue_coe_hook;
    ext.m_hcom           = glue_hcom_hook;
    ext.m_is_def_eq      = glue_is_def_eq;
    register_cubical_extension(ext);
}

void finalize_cubical_glue() {
    for (name * n : {g_Glue, g_glue, g_unglue, g_box, g_cap, g_sigma, g_sigma_mk, g_isContr, g_fiber, g_isEquiv,
                     g_equiv, g_equiv_mk, g_coeIsEquiv})
        delete n;
}
}
