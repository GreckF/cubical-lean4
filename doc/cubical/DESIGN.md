# Cartesian Cubical Lean — design and interface contract

This document is the contract between the people (and agents) working on the cubical
fork. If you need to change anything in sections 2–6, update this file in the same commit
and say so in the commit message.

References:

* [ABCFHL] Angiuli, Brunerie, Coquand, Favonia, Harper, Licata. *Syntax and models of Cartesian
  cubical type theory*. MSCS 2021. **This is the type theory we implement.**
* [AFH] Angiuli, Favonia, Harper. *Cartesian cubical computational type theory*. CSL 2018.
* [CH] Cavallo, Harper. *Higher inductive types in cubical computational type theory*. POPL 2019.
  (Cartesian `coe`/`hcom` on HITs and indexed families, formal `fcoe`/`fhcom`.)
* [KK] Kaposi, Kovács. *Signatures and induction principles for higher inductive-inductive
  types*. LMCS 2020, arXiv:1902.00297. (Validity of HIT signatures; the displayed-algebra
  translation `–ᴰ` that gives the types of the eliminator's methods.)
* [CAgda] Vezzosi, Mörtberg, Abel. *Cubical Agda*. JFP 2021. Text version:
  `/home/user/papers/cubicalagda.txt` (local copy, not committed). Sect. 3.2.4 (transpX), Sect. 4 (pattern matching).
* [CHM] Coquand, Huber, Mörtberg. *On higher inductive types in cubical type theory*. LICS 2018.

## 1. Global decisions (fixed by the project owner)

1. **The implementation language is unchanged.** The compiler (`src/Lean`, `src/Init`, `src/Std`)
   is still built by `stage0` and still uses `Prop`. Only the *object language* changes.
2. **Cubical mode.** A cubical development is a set of modules that do **not** import `Init`.
   Its root module starts with `prelude` and runs the command `init_cubical`, which asks the
   kernel to install the primitives of Sect. 2 into an environment that **must contain no
   constants**. The kernel environment then has `cubicalInit = true`
   (`Lean.Kernel.Environment.cubicalInit`, C++: `environment::is_cubical()`); importing a module
   whose environment contains `Cubical.I` sets it again (`finalizeImport`).
3. In cubical mode the kernel **rejects**:
   * every `Sort l` in a declaration's type or value unless `l` is provably non-zero
     (`is_not_zero`), i.e. no `Prop`, no `Sort u`; write `Type u`;
   * every universe instantiation of a recursor (or `casesOn`-like) at a motive level that is not
     provably non-zero;
   * `axiomDecl` (all classical axioms, `propext`, `funext` axioms etc. are gone; kernel-installed
     primitives are the only `axiomInfo` constants), `quotDecl` (`Quot` is replaced by HIT
     quotients), and `inductDecl` whose result sort may be `Prop`;
   * `theoremDecl` (theorems are a `Prop` notion; use `def`);
   * `unsafe`/`partial` declarations are *allowed* (they are never trusted anyway).
4. No regularity: only `coe A r r a ≡ a` and `hcom r r … ≡ cap`. Univalence is a theorem.
5. Compilation to IR/C is **out of scope for now**. Cubical definitions are *not* marked
   `noncomputable`; the code generator is simply skipped in cubical mode
   (`compiler.enableNew`/old codegen are not invoked). Evaluation is through kernel / `Meta`
   reduction (`#reduce`, `decide`-free `rfl`-style checking).
6. HITs only (no inductive–inductive types for now). HITs may be indexed and may have recursive
   higher constructors of any dimension.

## 2. Primitives (installed by `init_cubical`)

All in namespace `Cubical`. Universe parameters written `.{u}`. "SSet" is the (non-fibrant)
universe of pretypes, like `SSetω`/`IUniv` in Cubical Agda. Fibrant types are `Type u`.

| Name | Type | Kind |
|---|---|---|
| `SSet.{u}` | `SSet.{u+1}` | axiom |
| `I` | `SSet.{0}` | axiom |
| `i0`, `i1` | `I` | axiom |
| `F` | `SSet.{0}` (cofibrations) | axiom |
| `F.eq` | `I → I → F` | axiom |
| `F.top`, `F.bot` | `F` | axiom |
| `F.and`, `F.or` | `F → F → F` | axiom |
| `F.forall` | `(I → F) → F` | axiom |
| `IsOne` | `F → SSet.{0}` | axiom |
| `IsOne.one` | `IsOne F.top` | axiom |
| `IsOne.inl` / `IsOne.inr` | `{φ ψ : F} → IsOne φ → IsOne (F.or φ ψ)` / `… IsOne ψ → …` | axiom |
| `IsOne.fst` / `IsOne.snd` | `{φ ψ : F} → IsOne (F.and φ ψ) → IsOne φ` / `→ IsOne ψ` | axiom |
| `IsOne.pair` | `{φ ψ : F} → IsOne φ → IsOne ψ → IsOne (F.and φ ψ)` | axiom |
| `Partial.{u}` | `F → Type u → SSet.{u}` := `fun φ A => IsOne φ → A` | definition (abbrev) |
| `PartialP.{u}` | `(φ : F) → Partial φ (Type u) → SSet.{u}` := `fun φ A => (o : IsOne φ) → A o` | definition (abbrev) |
| `sys.{u}` | `{φ ψ : F} → {A : Partial (F.or φ ψ) (Type u)} → PartialP φ (fun o => A (IsOne.inl o)) → PartialP ψ (fun o => A (IsOne.inr o)) → PartialP (F.or φ ψ) A` | axiom, side condition |
| `absurd.{u}` | `{A : Partial F.bot (Type u)} → PartialP F.bot A` | axiom |
| `Sub.{u}` | `(A : Type u) → (φ : F) → Partial φ A → SSet.{u}` | axiom |
| `inS.{u}` | `{A : Type u} → {φ : F} → (a : A) → Sub A φ (fun _ => a)` | axiom |
| `outS.{u}` | `{A : Type u} → {φ : F} → {u : Partial φ A} → Sub A φ u → A` | axiom |
| `PathP.{u}` | `(A : I → Type u) → A i0 → A i1 → Type u` | axiom |
| `PathP.lam.{u}` | `{A : I → Type u} → (f : (i : I) → A i) → PathP A (f i0) (f i1)` | axiom |
| `PathP.app.{u}` | `{A : I → Type u} → {a : A i0} → {b : A i1} → PathP A a b → (r : I) → A r` | axiom |
| `coe.{u}` | `(A : I → Type u) → (r s : I) → A r → A s` | axiom |
| `hcom.{u}` | `{A : Type u} → (r s : I) → {φ : F} → (u : (i : I) → Partial φ A) → Sub A φ (u r) → A` | axiom |

Installed later by `init_cubical_glue` (Sect. 5): `Glue`, `glue`, `unglue`, and `box`/`cap` for the
elements of the formal composition `hcom {Type u}` in the universe.

### 2.1 Sorts and pretypes

* `SSet.{u}` behaves like a sort: it may appear as the type of a binder domain and as the result of
  `infer` on types. Internally (binder domains, declaration types) the type checker accepts `Sort l`
  and `Cubical.SSet.{l}`; the public `type_checker::ensure_sort` still only returns a `Sort` (so
  `sort_level` is safe on its result) and `type_checker::ensure_sort_or_sset` accepts both.
* Pi formation: if the domain or codomain is classified by `SSet.{l}`, the Pi is classified by
  `SSet.{max …}`; otherwise the usual `Sort (imax …)` (which is a `Sort` of non-zero level in
  cubical mode, so `imax = max`).
* There is no cumulativity between `Type u` and `SSet.{u}`. Kan operations (`coe`, `hcom`) only
  exist for lines of `Type u`; `I`, `F`, `IsOne φ`, `Partial`, `Sub` are never Kan.

### 2.2 Interval and cofibrations

* Interval terms in whnf are `i0`, `i1`, or a free variable (`fvar`, or `bvar` under binders).
  Cartesian: no `∧`, `∨`, `~` on `I`.
* Cofibrations are normalised to DNF: a disjunction of clauses, each clause a conjunction of
  atoms `r = s` with `r s ∈ {i0, i1, variable}`. `F.forall (fun i => φ)` normalises to the
  disjunction of the clauses of `φ` that do not mention `i` (after normalising each clause, see
  [ABCFHL]). A clause whose equations are inconsistent (`i0 = i1`) is dropped; a clause whose
  equations are all trivial (`r = r`) makes the cofibration `F.top`.
* Two cofibrations are definitionally equal iff each entails the other. A clause `C` entails `ψ`
  iff, after applying the most general unifier `σ_C` of `C`'s equations, some clause of `ψσ_C`
  is trivial.

### 2.3 Restriction (conversion under a cofibration)

This is the one genuinely new mechanism in the type checker.

* The type checker carries a *restriction*: a substitution `σ` from interval fvars to `i0`, `i1`
  or other interval fvars (idempotent, union–find). It is empty by default.
* When `is_def_eq` compares two lambdas (or two Pis) whose binder type whnf's to `IsOne φ`, or
  compares two terms at a type that whnf's to `PartialP φ A` (eta-expanding as needed), it
  compares the bodies **once per DNF clause of `φσ`** with `σ` extended by that clause's unifier;
  inconsistent clauses are skipped; a `F.bot` cofibration makes the comparison succeed.
* Under a restriction, interval fvars are substituted lazily: `whnf` of an interval term and the
  cofibration normaliser both apply `σ`; `infer_fvar` applies `σ` to the declared type; the
  whnf / infer / def-eq caches are keyed on the restriction (clear or switch caches on entry
  and exit).
* Any two terms of type `IsOne φ` are definitionally equal (definitional proof irrelevance for
  the cofibration "proofs" only).
* Every rule that tests "`φ` is `F.top`" tests it *under the current restriction*.

### 2.4 Reduction and conversion rules (all primitives)

Write `⊤`/`⊥` for `F.top`/`F.bot`, `1` for `IsOne.one`.

* `sys a b o ↦ a 1` if `φ ≡ ⊤`; else `↦ b 1` if `ψ ≡ ⊤`. Side condition checked by `infer`
  (not in `infer_only` mode): `a (IsOne.fst o) ≡ b (IsOne.snd o)` for a fresh
  `o : IsOne (F.and φ ψ)`, i.e. under the restriction `φ ∧ ψ`.
* `outS (inS a) ↦ a`; `outS {A} {φ} {u} x ↦ u 1` if `φ ≡ ⊤`. Eta: `x ≡ inS (outS x)` at type
  `Sub A φ u`. Typing of `inS a` at `Sub A φ u` is checked by conversion of `Sub A φ (fun _ => a)`
  with `Sub A φ u`, which compares the partial elements under `φ` (Sect. 2.3).
* `PathP.app (PathP.lam f) r ↦ f r`; `PathP.app {a} {b} p i0 ↦ a`; `PathP.app {a} {b} p i1 ↦ b`.
  Eta: `p ≡ PathP.lam (fun i => PathP.app p i)`.
* `coe A r r a ↦ a` (`r`, `s` compared under the restriction).
* `hcom r r u cap ↦ outS cap`; `hcom r s u cap ↦ u s 1` if `φ ≡ ⊤`.
* Type-directed rules for `coe` and `hcom`: whnf `A x` (for `coe`, with `x` a fresh interval fvar;
  if the result does not mention `x`, `coe` on non-HIT, non-indexed types is still *not* the
  identity — no regularity — but see the inductive rules below), then dispatch on the head:

| Head of the line | `coe` | `hcom` |
|---|---|---|
| Pi `(x : A) → B` | [ABCFHL] Pi rule: `fun a => coe (fun i => B (coe A s i a)) r s (f (coe A s r a))` | pointwise |
| `PathP A a b` | [ABCFHL] Path rule via `hcom` in `A` with faces `j=0 ↦ coe … a`, `j=1 ↦ coe … b` | pointwise in `j` with faces extended by `j=0`, `j=1` |
| `Type u` (`Sort`) | `coe (fun _ => Type u) r s A ↦ A` | formal (stuck), Sect. 5 |
| structure (incl. `Sigma`, `Prod`, records; one ctor, no indices, eta) | field-wise, dependent fields via `coe` on the filler line | field-wise, dependent fields via `com` |
| non-indexed, non-higher inductive | pushes through the constructor of the whnf'd argument (telescope coercion) | if `cap` and, under each clause of `φ`, `u i 1` whnf to the same constructor `c`: `c (hcom/com of the fields)`; otherwise stuck |
| HIT (has path ctors) | Sect. 4.4 | formal `T.hcom` (Sect. 4.3) |
| indexed family | Sect. 4.5 (`T.transpX`) | formal `T.hcom` (Sect. 4.3) |
| `Glue` | Sect. 5 | Sect. 5 |

`com A r s u cap := hcom (A s) r s (fun i o => coe A i s (u i o)) (inS (coe A r s (outS cap)))`
(with the appropriate `Sub`) is what the kernel uses wherever a heterogeneous composition is
needed. `fill` is a library definition.

All rules are implemented in `src/kernel/cubical.cpp` and called from `whnf_core` /
`is_def_eq_core`. The same reducer is exported to Lean as
`@[extern "lean_cubical_whnf_core_step"] Lean.Kernel.cubicalWhnfCoreStep (env : Kernel.Environment)
(lctx : LocalContext) (e : Expr) : Option Expr` so that `Meta` does not duplicate the Kan rules
(the caller instantiates mvars first; the C++ side returns `none` on anything it cannot handle,
including terms containing mvars in a position it needs to inspect). The restriction stack is
also exported (`lean_cubical_cofib_normalize`, `lean_cubical_cofib_entails`).

## 3. Kernel: gating and installation

* `src/kernel/cubical.{h,cpp}`: primitive names, installation (`environment::add_cubical()` —
  like `add_quot`), cofibration normaliser, restriction, reduction rules, Kan rules.
  Kernel extensions (Glue, HITs) plug in through `register_cubical_extension` (`cubical.h`): hooks
  `m_claims_inductive`, `m_whnf_core_step`, `m_reduce_rec`, `m_coe`, `m_hcom`, `m_is_def_eq`,
  `m_check_app`, and the public cubical API of `type_checker` (`cofib_is_top`, `for_each_clause`,
  `is_def_eq_under`, `kan_level`, `interval_eq`, `mk_fresh_local`, ...).
* `lean_kernel_init_cubical (env : Kernel.Environment) : Except KernelException
  Kernel.Environment` (Lean side: `src/Lean/Cubical/Kernel.lean`, leaf file).
* `environment::add` dispatches as before but in cubical mode applies the checks of
  Sect. 1(3). `type_checker::check` performs the `Sort` check while it traverses.

## 4. Higher inductive types (kernel)

### 4.1 Input format (from the elaborator, unchanged `Declaration.inductDecl`)

A *point constructor* has the usual type `Δ → T ps ix`.
A *path constructor* has type
`Δ → (i₁ … iₙ : I) → Cubical.Sub (T ps ix) φ u`
where `φ : F` only mentions `i₁ … iₙ` (normally the boundary `∂(i⃗)`, but any cofibration
over the `i`'s is accepted) and `u : Partial φ (T ps ix)` is a *constructor term*: built from
variables of `Δ`, the `i`'s, `sys`/`absurd`, earlier constructors of the same declaration
(the order of constructors matters, as in [KK]: a constructor may only mention constructors
that precede it), `hcom`/`coe` in `T` (needed for e.g. truncations with composite boundaries)
and applications of recursive arguments (`Δ` may contain `x : A → T …` as usual). Strict
positivity is checked as for ordinary inductives; `T` may not occur in `φ`, nor inside `Partial`
other than as the codomain.

### 4.2 What the kernel stores and generates

For each path constructor `c` the kernel stores
* the constructor `c : Δ → (i⃗ : I) → T ps ix` (the `Sub` is stripped), and
* the boundary `c.boundary : Δ → (i⃗ : I) → Partial φ (T ps ix)` (kernel-installed definition).

Rule: `c δ r⃗ ↦ c.boundary δ r⃗ 1` when `φ[r⃗] ≡ ⊤` (under the restriction).

**Recursor** `T.rec`: as usual, with one minor premise per constructor, in order. For a path
constructor the minor premise has type
`(δ : Δ) → (ihs) → (i⃗ : I) → Cubical.Sub (motive ix (c δ i⃗)) φ (uᴰ)`
where `uᴰ` is the [KK] displayed translation of `u`: constructors `c'` become their minor
premises applied to the translated arguments and the corresponding ihs, recursive variables
`x` become their ihs, `sys`/`absurd`/`hcom`/`coe` become the same operators in the motive
(`hcom` ↦ `com` over the motive line). The computation rule for `c` is
`T.rec … (c δ r⃗) ↦ outS (m_c δ ihs r⃗)`. Lean's `RecursorRule` mechanism is reused.

### 4.3 Formal composition (HITs and indexed families)

Kernel-installed constant (`axiomInfo`, recognised by name *and* the HIT registry, never
user-definable since axioms are rejected in cubical mode):

`T.hcom : {ps} → {ix} → (r s : I) → {φ : F} → (u : (i : I) → Partial φ (T ps ix)) →
Sub (T ps ix) φ (u r) → T ps ix`

* `hcom {T ps ix} … ↦ T.hcom …` (after the generic `r = s` / `φ = ⊤` rules, which also apply
  to `T.hcom`).
* `T.rec … (T.hcom r s u cap) ↦ com (fun j => motive ix (T.hcom r j u cap)) r s
  (fun j o => T.rec … (u j o)) (inS (T.rec … (outS cap)))`.

### 4.4 `coe` on HITs (parameters varying)

Following [CH] Sect. 4: on point constructors push through like ordinary inductives; on a path
constructor `c δ r⃗` the pushed result `c (coe δ) r⃗` has the wrong boundary in general, so it is
corrected by an `hcom` (`T.hcom`) whose faces are the coerced boundary (`fcoe`/"endpoint
correction", also [CHM] Sect. 3.3.5). On `T.hcom` the coercion goes inside the tube and cap.

### 4.5 Indexed families: `T.transpX`

Kernel-installed formal constructor (Cartesian variant of [CAgda] Sect. 3.2.4 / [CH] `fcoe`):

`T.transpX : {ps} → (p : I → Ix ps) → (r s : I) → T ps (p r) → T ps (p s)`

* `T.transpX p r r x ↦ x`.
* `coe (fun i => T (ps i) (ix i)) r s (c δ)` where `c δ : T (ps r) (ix_c δ)`: coerce the fields
  along the parameter line to get `c δ' : T (ps s) (ix_c δ')`, then
  `T.transpX (fun j => «path from ix_c δ' to ix s») …`. As in [CAgda] the index path is built
  from the filler of the coercion of the fields and `ix`; see [CH] Sect. 5 for the Cartesian
  formula.
* `T.rec … (T.transpX p r s x) ↦ coe (fun j => motive (p j) (T.transpX p r j x)) r s
  (T.rec … x)`.
* `hcom` in an indexed family is the formal `T.hcom` at a fixed index.

Ordinary (non-higher) inductive families get `T.hcom` and `T.transpX` too; non-indexed
non-higher types get neither.

### 4.6 Implementation contract (K3, `src/kernel/cubical_hit.{h,cpp}`, `inductive.cpp`)

Precise data produced by the kernel for an `inductDecl` in cubical mode:

* **Path constructors** are recognised syntactically: the constructor type ends in
  `Cubical.Sub A φ u` (exactly three arguments), and the *maximal run of trailing binders whose
  domain is literally the constant `Cubical.I`* (at least one) are its interval arguments. All other
  fields (of point and path constructors) must be fibrant (`Type _`). `u` must be a constructor term
  in the grammar of 4.1, specifically: a lambda `fun (o : IsOne φ) => t`, `sys φ₁ φ₂ A a b` (with `a`,
  `b` partial elements again) or `absurd`; terms `t : T ps ix` are recursive variables (possibly
  applied), earlier constructors applied to the declaration's own parameters and levels,
  `hcom {T ps ix'} r s ψ tube (inS t)`, `coe (fun j => T ps (ix j)) r s t`, `outS (inS t)`,
  `sys … o`, `PathP.app p r` for a path-typed recursive field `p`. `mdata` and beta-redexes are allowed. Anything else is rejected with "not a
  constructor term". Constructors are checked in declaration order (across a mutual block), each
  one in a scratch environment containing the earlier ones and their boundaries.
* **Recursor**: in cubical mode *every* recursor's motive is `(ix) → T ps ix → Type u`, i.e.
  `Sort (u+1)` for the recursor's first universe parameter `u` (motives must be fibrant so that
  `coe`/`com` exist in them). Consequently `T.rec.{0}` eliminates into `Type`; the check
  "motive level provably non-zero" of Sect. 1(3) is vacuous for kernel-generated recursors (K1:
  `check_constant_cubical` must not reject `T.rec.{0, …}`; see below). Elaborator constructions
  (`casesOn`, `recOn`, `below`, …) must read the motive universe from the recursor type.
* Minor premise of a path constructor `c` with fields `δ` and interval arguments `i⃗`:
  `(δ) → (ihs) → (i⃗ : I) → Sub.{u} (motive ix (c ps δ i⃗)) φ uᴰ`, binder order exactly that
  (ihs for the recursive fields of `δ`, as for point constructors). Computation rule:
  `T.rec ps motives minors ix (c ps δ i⃗) ↦ outS.{u} {…} {φ} {uᴰ[ihs := T.rec …]} (m_c δ ihs i⃗)`.
* A constructor is a path constructor iff the right-hand side of its recursor rule is (under the
  lambdas) an `outS` application and `c.boundary` is a definition. This *is* the registry: no
  extra state. `c.boundary : (ps) → Δ → (i⃗ : I) → Partial.{v} φ (T ps ix) := fun ps Δ i⃗ => u`
  (abbreviation; binder infos copied from the constructor).
* **Formal operations** exist iff the declaration has a path constructor or an index, has no nested
  occurrences, and has large elimination; the result sort must be `Sort (v+1)` (or a `max` of
  successors). For each `T` of the mutual block:
  * `T.hcom.{ls} : {ps} → {ix} → (r s : I) → {φ : F} → (u : (i : I) → Partial.{v} φ (T ps ix)) →
    Sub.{v} (T ps ix) φ (u r) → T ps ix` (axiom);
  * if `T` has indices `ix₁ … ixₙ`: `T.transpX.{ls} : {ps} → (q₁ : (i : I) → X₁) → … →
    (qₙ : (i : I) → Xₙ[ixₖ := qₖ i]) → (r s : I) → T ps (q⃗ r) → T ps (q⃗ s)` (axiom; one line per
    index, dependent indices substituted).
  * `T.rec` has two extra `RecursorRule`s *after* the constructor rules, with `ctor` = `T.hcom`
    (`nfields` = #indices + 5) and `T.transpX` (`nfields` = #indices + 3). `RecursorVal.numMinors`
    is unchanged (no minor premises for formal constructors). Code iterating over `rules`
    assuming one per constructor must skip these.
* **Reduction hooks** (registered as the `"hit"` `cubical_extension`): `m_whnf_core_step` =
  boundary rule of path constructors, `T.hcom r r … ↦ outS cap`, `T.hcom … ↦ u s 1` if `φ ≡ ⊤`,
  `T.transpX q r r x ↦ x`; `m_hcom`: `hcom {T ps ix} ↦ T.hcom`; `m_coe`: with constant parameters
  and indices, `coe (fun i => T ps (ix i)) r s a ↦ T.transpX ps (fun i => ix i) r s a` (no
  inspection of `a`); otherwise `a` is put in whnf and the coercion is pushed through constructors
  (fields coerced telescopically along the parameter line; path constructors corrected by
  `T.hcom s r φ (fun j o => coe (line of c's index) j s (c.boundary … o)) (inS (c …))`; for families
  the result is then `T.transpX (ps s) q⃗ 0 1 _` where `q⃗` is the componentwise composition
  `Qₖ(j, i) = com Xₖ r i [j=0 ↦ ix_c, j=1 ↦ ix] (ix_c r)`, `qₖ j = Qₖ(j, s)`) and into `T.hcom`
  (tube and cap); on `T.transpX {ps r} q⃗ r' s' y` the index lines and `y` are coerced along the
  parameter line and the index is corrected in the same way.
  `m_claims_inductive(T)` iff `T.hcom` exists.
* **Path-typed recursive fields** `p : PathP (fun _ => T ps ix) a b` (constant line, `T` not
  occurring in `ix`, `a`, `b`) are strictly positive. Their inductive hypothesis is
  `p_ih : PathP (fun j => motive ix (PathP.app p j)) aᴰ bᴰ` (in the same position as other ihs), the
  recursor rule supplies `PathP.lam (fun j => T.rec … (PathP.app p j))`, and boundaries may use
  `PathP.app p r` (translated to `PathP.app p_ih r`). A constructor argument of path type in a
  boundary must be such a field or a `PathP.lam`.
* Not supported yet: HITs with nested occurrences, formal operations for nested inductive families.

## 5. Glue and the universe

Implemented in `src/kernel/cubical_glue.{h,cpp}` (registered as the `"glue"` `cubical_extension`).

### 5.1 Prelude shapes checked by `init_cubical_glue`

`init_cubical_glue` (`lean_kernel_init_cubical_glue`, Lean: `Lean.Kernel.Environment.initCubicalGlue`
in `src/Lean/Cubical/Kernel.lean`) is a second kernel command. It requires the following constants
(exact number of universe parameters; types and values are compared with the expected ones by
definitional equality, so notation such as `Cubical.Path` may be used; binder infos are ignored):

* `Sigma.{u,v}`: structure (1 constructor `Sigma.mk`, 2 parameters, no indices, not recursive),
  `Sigma : {α : Type u} → (α → Type v) → Type (max u v)`,
  `Sigma.mk : {α : Type u} → {β : α → Type v} → (fst : α) → β fst → Sigma β`;
* `Cubical.isContr.{u} : Type u → Type u := fun A => Sigma (fun (x : A) => (y : A) → PathP (fun _ => A) x y)`
  (definition);
* `Cubical.fiber.{u,v} : {A : Type u} → {B : Type v} → (A → B) → B → Type (max u v) :=
  fun f y => Sigma (fun x => PathP (fun _ => B) (f x) y)` (definition);
* `Cubical.isEquiv.{u,v} : {A : Type u} → {B : Type v} → (A → B) → Type (max u v) :=
  fun f => (y : B) → isContr (fiber f y)` (definition);
* `Cubical.Equiv.{u,v}`: structure, `Equiv : Type u → Type v → Type (max u v)`,
  `Equiv.mk : {A : Type u} → {B : Type v} → (toFun : A → B) → isEquiv toFun → Equiv A B`
  (parameters explicit or implicit);
* `Cubical.coeIsEquiv.{u} : (A : I → Type u) → (r s : I) → isEquiv (fun (a : A r) => coe A r s a)`
  (any non-axiom constant; only its type is checked).

The prelude (`cubical/Cubical/Prelude.lean`, `cubical/Cubical/Glue.lean`) defines them, proves
`idIsEquiv` and `coeIsEquiv := coe (fun i => isEquiv (coe A i s)) s r (idIsEquiv (A s))`, then runs
`init_cubical_glue`.

### 5.2 Installed constants (axioms, recognised by name; users cannot add axioms)

* `Glue.{u} : (A : Type u) → {φ : F} → (T : Partial φ (Type u)) →
  (e : PartialP φ (fun o => Equiv (T o) A)) → Type u`; `Glue A T e ↦ T 1` if `φ ≡ ⊤`.
* `glue.{u} : {A φ T e} → (t : PartialP φ T) → Sub A φ (fun o => (e o).toFun (t o)) → Glue A T e`;
  `glue t a ↦ t 1` if `φ ≡ ⊤`.
* `unglue.{u} : {A φ T e} → Glue A T e → A`; `unglue (glue t a) ↦ outS a`;
  `unglue x ↦ (e 1).toFun x` if `φ ≡ ⊤`.
* Eta: at type `Glue A T e`, if one side is a `glue`, `x ≡ y` iff `unglue x ≡ unglue y` and
  `x ≡ y` under `φ`.

**Universe: formal composition.** `hcom {Type u} r s {φ} B A` is *not* reduced to a `Glue` type: it
stays a (stuck) type former, as in [ABCFHL] / redtt / cooltt. Reason: a `Glue` presentation needs
the face `r = s ↦ (A, id)` to be stable under substitution, and then the equivalence proofs on
`φ ∧ r = s` (`coeIsEquiv B s s` vs. a proof for the identity) would have to agree strictly, which
they do not without regularity. Its elements are given by
* `box.{u} : {r s : I} → {φ : F} → {B : (i : I) → Partial φ (Type u)} → {A : Sub (Type u) φ (B r)} →
  (b : PartialP φ (B s)) → Sub (outS A) φ (fun o => coe (fun i => B i o) s r (b o)) →
  hcom {Type u} r s B A`; `box b a ↦ outS a` if `r ≡ s`, `↦ b 1` if `φ ≡ ⊤`;
* `cap.{u} : {r s φ B A} → hcom {Type u} r s B A → outS A`; `cap (box b a) ↦ outS a`,
  `cap x ↦ x` if `r ≡ s`, `cap x ↦ coe (fun i => B i 1) s r x` if `φ ≡ ⊤`;
* eta as for `Glue` (`cap` for `unglue`, `box` for `glue`).

### 5.3 Kan operations ([ABCFHL] Sect. 2, Cartesian, no regularity)

Faces `r = s` are added to the tubes wherever needed so that every reduct is stable under a later
restriction (no rule relies on `coe r r` being reduced *before* it is applied).

* `hcom` in `Glue A T e` (fixed `φ`): `glue (fun o => hcom {T o} r s tube cap)
  (inS (hcom {A} r s [ψ ↦ unglue (tube i), φ ↦ (e o).toFun (hcom {T o} r i tube cap)] (unglue cap)))`.
* `hcom` in `hcom {Type u} r s B A` (formal): the same with `cap`/`box`, `f = coe (B · o) s r`, and an
  extra face `r = s ↦ hcom {outS A} r' i tube cap`.
* `coe` along `x. Glue A_x T_x e_x` from `r` to `s` on `M`: with `ψ = ∀x. φ_x`,
  `P = com (x. A_x) r s [ψ ↦ x. unglue (coe (y. T_y 1) r x M)] (unglue M)`, and under `φ_s`, `R` the
  extension in the (contractible) fiber of `(e_s 1).toFun` over `P` of the partial fiber element
  `[ψ ↦ (coe (y. T_y 1) r s M, refl), r = s ↦ (M, refl)]` (an `hcom` 0→1 in the fiber whose tube is
  the contraction); result `glue (fun _ => R.1) (inS (hcom {A_s} 1 0 [φ_s ↦ R.2, r = s ↦ P] P))`.
* `coe` along `x. hcom {Type u} r_x s_x {φ_x} B_x A_x`: the same with `ψ = ∀x. φ_x ∨ r_x = s_x`,
  `cap`/`box`, `coe` along the original line under `ψ`, equivalence `coeIsEquiv (B_s · o) s r`, and
  extra faces `r_s = s_s` in the fiber extension and in the final `hcom`.
* `coe` along the constant line `Type u` is the identity (K1).

`ua`, `univalence` are library theorems.

## 6. Elaborator

* `init_cubical` / `init_cubical_glue` commands (`src/Lean/Elab/Cubical/*.lean`).
* `Lean.Environment.isCubical`. In cubical mode the elaborator must not generate any declaration
  mentioning `Prop`: `injEq`, `inj`, `sizeOf` / `_sizeOf_*` specs, equation lemmas (`.eq_1`,
  `.eq_def`, `.unfold`), `Decidable`-based deriving, `noConfusion` (replaced later by a
  path-based `noConfusion`), well-founded recursion. Code generation is skipped.
* `Meta` support: `whnfCore` calls `Kernel.cubicalWhnfCoreStep` for terms whose head is a cubical
  primitive or a HIT-generated constant; `isDefEq` implements restriction (Sect. 2.3) for
  `IsOne`-binders and `Partial`, cofibration equivalence, `IsOne` irrelevance, `Sub`/`PathP`
  eta; `inferType`/`getLevel` understand `SSet`.
* Surface syntax lives in the cubical library (`cubical/Cubical/Prelude.lean`) as
  `syntax`/`macro`/`notation`, not as builtin parsers, except where impossible: path
  abstraction is ordinary `fun i => …` checked against an expected `PathP` (the elaborator
  inserts `PathP.lam`), path application is ordinary application (the elaborator inserts
  `PathP.app`), systems `[ φ ↦ u, ψ ↦ v ]` elaborate to nested `sys`.
* Inductive command: constructors may have a result type `Sub (T …) φ u` (written by users as
  `| loop (i : I) : S¹ [ i = 0 ↦ base, i = 1 ↦ base ]`, and `| loop : base ≡ base` /
  `PathP …` sugar which the elaborator curries into interval binders).
* Pattern matching (both `match` and top-level equations): Sect. 7.

## 7. Pattern matching → eliminators

Goal: `match`/equations over HITs and inductive families elaborate to `T.rec`
applications, **never** to Prop-based machinery.

**Implementation (P).** `Lean.Meta.Match` is not used in cubical mode (it needs `Eq`, `HEq`,
`PProd`, `Prop`-valued `noConfusion`). A dedicated clause compiler,
`src/Lean/Elab/Cubical/Match.lean` (helpers in `src/Lean/Meta/Match/Cubical/Basic.lean`), is
registered as an additional `builtin_term_elab` for `match` and `nomatch` (tried first, throws
`unsupportedSyntax` outside cubical mode). Definitions by equations, `fun | …` and `nomatch` reach
it through the usual macro expansion into `match`. It builds a case tree in the style of [CAgda]
Sect. 4.3 directly as a term:

1. Every split on `y : T ps ixs` is a `T.rec` application (not `casesOn`: minor premises bind the
   inductive hypotheses, needed for recursion and for boundaries mentioning recursive arguments).
   The motive is `fun ixs' y' => IxCase(ixs', Π gens → goal)` where `gens` are the variables whose
   types depend on `y` or its index variables (generalisation; they are re-introduced in each minor
   premise). Patterns are matched against the case tree's left-hand side as in [CAgda]/Cockx–Abel;
   to make boundary conditions definitional, splitting is *uniform*: a variable is split in every
   branch as soon as some clause has a constructor pattern at its position.
2. A path constructor `c δ i⃗` gives the minor premise `fun δ ihs i⃗ => inS t`. Before the term is
   built, `t` is compared with the boundary `uᴰ` on each clause of `φ` (restriction by
   substitution); on failure the error names the clause, the face and the constructor of the
   other side ("the case for `S1.loop i` does not agree with the case for `S1.base` on the face
   `i = i0`", with the differing subterms). If the case itself splits further (e.g. `merid true i`,
   `merid false i`) and `φ` is the boundary `∂ i⃗`, the case is compiled in *path mode*: the subtree
   computes a nested `PathP` whose endpoints are the faces of `uᴰ`, each leaf is checked against the
   (substituted) boundary and abstracted with `PathP.lam`, and the minor premise is
   `inS (PathP.app … i⃗)`, which agrees with `uᴰ` definitionally by the endpoint rule of `PathP.app`.
3. **No clauses for `T.hcom` / `T.transpX` are generated**: the recursor's computation rules
   (4.3, 4.5) already give `f (T.hcom …)` and `f (T.transpX …)` the behaviour of the clauses
   that [CAgda] Sect. 4.2 generates.
4. Recursion: if the `match` is the body of a definition `f` (its local context is `f`'s auxiliary
   declaration followed by `f`'s arguments and its expected type is `f`'s result type) and the
   right-hand sides mention `f`, each discriminant that is an argument of `f` is tried as the
   recursive argument: the first split is on it, the motive generalises every other argument of `f`
   that the recursive argument's type does not depend on, and recursive calls whose recursive
   argument is a recursive field `x`, `x a⃗` (function-typed field) or `PathP.app p r` (path-typed
   field) become `ih`, `ih a⃗`, `PathP.app ih r` applied to the generalised arguments; the remaining
   arguments must be unchanged. The result is marked with `mdata`, and `addPreDefinitions` checks
   (hook `Lean.Elab.cubicalCheckPreDefValue`) that a marked `match` is the whole body of its
   definition. Each argument is first tried with *primitive* recursion (straight to `T.rec`, as
   above: canonical and cheapest); only if no argument works, with *course-of-values* recursion, using the memo-table
   construction of Giménez (*Codifying guarded definitions with recursive schemes*, TYPES 1994) and
   Goguen–McBride–McKinna (*Eliminating dependent pattern matching*, 2006) — the construction that
   Lean's `below`/`brecOn` also implements:
   the split on the recursive argument uses `T.rec` with motive
   `fun ixs y => Prod (Mot ixs y) (Below ixs y)` where `Mot` is the motive above and
   `Below ixs y : Type w'` is defined inline by `T.rec` into the universe (no `Prop`): for `c δ` it
   is the product `(Mot f × Below f) × … × PUnit` over the recursive fields `f` (`Π a⃗, …` for
   function-typed fields; `w'` is the maximum of `w` and their domains' levels). The minor premise
   returns `(clause tree, (ih₁, (ih₂, … PUnit.unit)))`, and the split is `Prod.fst (T.rec …)`. Every
   structural subterm has an entry: the recursive fields get the inductive hypotheses (pairs); when
   a later split refines a subterm `s` with an entry `p` into `c δ`, the type of `p` reduces to
   `Mot (c δ) × Below (c δ)` (the entry is generalised by the split) and the fields of `c δ` get the
   projections of `Prod.snd p`. A recursive call whose recursive argument is (definitionally) an
   entry's subterm becomes `Prod.fst entry`. Since everything is `T.rec` on constructors, functions
   still compute (`#reduce fib 10` gives `55`). Course-of-values recursion is not supported for
   higher inductive types: the memo table would have to be defined on the path constructors as a
   *type* agreeing on the boundary with the tables of the point cases (`Below (c δ i)` must restrict
   to `Below (uᴰ)`), which in general needs a composition in the universe (Glue) rather than a
   product; the clause compiler reports an error for them (primitive recursion on HITs works).
   No mutual recursion, no well-founded recursion (e.g. Ackermann needs a lexicographic order and
   is rejected, as structural recursion in Lean would).
5. Inductive families: index unification is **definitional first, path-based for the rest**.
   Each index of the scrutinee is viewed as a pattern: variables (distinct, not occurring in the
   parameters) and constructor applications of index types without indices and path constructors
   are analysed by the motive (`IxCase`, a `rec` into `Type w` of the index type): constructors
   whose indices conflict get `PUnit` (their minor premise is `PUnit.unit`; no clause needed), and
   pattern variables are bound to the subterms of the constructor's indices (injectivity and
   solution, definitionally). Every other index subterm `t` (stuck terms such as `n + m`, repeated
   variables, parameter variables, elements of inductive families or HITs, and indices that some
   constructor's index cannot be matched against) becomes an *equation*: the motive is
   `fun ixs' y' => IxCase(ixs', Π (e : t ≡ ixᵢ) … → Π gens → goal)` and the split applies it to
   `refl t`. In each minor premise the equations are solved by the proof-relevant unifier of
   [CAgda] Sect. 4.3.1 (`solveEqs`):
   * *deletion*: `t ≡ u` with `t` and `u` definitionally equal is dropped;
   * *solution*: `x ≡ u` / `t ≡ x` for a variable `x` (a field of the constructor or a variable of
     the context) not occurring on the other side: the variables depending on `x` are
     re-introduced with `x` replaced, the rest of the case is elaborated there (`x` is renamed to
     its value for the right-hand sides), and the result is transported back by
     `coe (fun i => Π deps(e i) → B(e i))` (this is `J` for a motive not depending on the path);
     if the result uses neither `x` nor its dependents, no transport is inserted;
   * *injectivity* and *conflict*: `c a⃗ ≡ c b⃗` / `c a⃗ ≡ d b⃗` use `T.noConfusion` (Sect. 7.8)
     into the type of the case; the homogeneous field paths become new equations (paths over other
     paths, for dependent fields, are dropped);
   * equations that are stuck (e.g. `n + m ≡ succ k`) are dropped: both cases stay possible and
     need clauses, whose right-hand sides cannot use the relation.
   Rationale for doing as much as possible definitionally: transport has no computation rule on
   reflexivity (Cartesian `coe` has no regularity), so a solution by transport does not compute to
   the clause's right-hand side (`Vec.tail` on `Vec A (succ (n + m))` returns a `transpX` of the
   tail), whereas `IxCase` solutions do. Structural recursion on a scrutinee whose indices need
   equations is not supported (the inductive hypotheses would need proofs of the equations), nor
   are index equations for path constructors (indexed HITs).
   For HITs (as index types), disjointness and injectivity are unavailable: a constructor clash in
   an equation is dropped, and if the case has no clause the "missing cases" error explains that
   ruling it out needs the disjointness of the two constructors, which a HIT does not have.
6. `T.casesOn` for HITs is derived from `T.rec` (`mkCasesOnHIT`) when no boundary mentions an
   inductive hypothesis (it is not expressible otherwise, e.g. for truncations); the clause compiler
   does not need it.
7. Interval patterns are just variables; `i0`/`i1` patterns are not supported (use the
   boundary). Clauses on `I` (e.g. `f : I → A`) and results in `SSet` are not supported. Not
   supported either: `match (motive := …)`, `h : e` discriminants, `x@p` patterns, mutual and
   nested inductive types.
8. `noConfusion` over paths (`src/Lean/Meta/Match/Cubical/NoConfusion.lean`, called by the
   cubical inductive command for every type **without** path constructors; nothing is generated
   for HITs, for which disjointness and injectivity fail in general, e.g. `merid a : north ≡ south`
   in `Susp A`). Encode–decode:
   * `T.noConfusionType.{w} (P : Type w) (x y : T ps ixs) : Type (max w lT)` by case analysis on
     `x` and `y`: for `c a⃗`, `c b⃗` it is `((h₁ : a₁ ≡ b₁) → … → (hₙ : PathP (fun i => Bₙ (h₁ i) …)
     aₙ bₙ) → P) → P` (paths over the earlier paths for dependent fields), for different
     constructors `P`. If `lT ≠ 0` the final `P` is `PUnit.{lT} → P` (no cumulativity: the code
     must land in `Type (max w lT)` for every `w`), so applications pass `PUnit.unit`;
   * `T.noConfusion (h : x ≡ y) : T.noConfusionType P x y` is `coe` of the reflexive code
     (`fun k => k refl…`) along `fun i => T.noConfusionType P x (h i)` — the encode map; for
     different constructors it is an eliminator into any `P` (disjointness: `P := Empty`);
   * `T.c.inj (h : c a⃗ ≡ c b⃗)`: the field paths as nested `Sigma`s (one path for one field); the
     fields of `b⃗` determined by the indices of `c a⃗` (e.g. the length in `Vec.cons`) are shared.
   Like `J`, these compute on reflexivity only up to a path (no regularity).
   A sound restricted disjointness for HITs (e.g. between point constructors of a HIT whose path
   constructors' boundaries never relate them, proved by a map into `Bool`) is possible but not
   implemented.

## 8. Engineering protocol

* Branch `claude/cartesian-cubical`. Commit only the files you own; never `git add -A`.
* Build: `flock /home/user/lean4/.build.lock make -j4 -C /home/user/lean4/build/release`.
  Kernel-only changes rebuild `leancpp` and relink; changes in `src/Lean` recompile dependents
  with stage0. Do not touch root-level Lean files (`Lean/Expr.lean`, `Lean/Declaration.lean`,
  `Lean/Environment.lean`, `Init/*`) without asking the lead: they trigger multi-hour rebuilds.
* Cubical library: `cubical/` (repository root), built with `cubical/build.sh` by the stage1
  `lean` binary. Tests: `tests/cubical/*.lean` (each runs with the cubical library on
  `LEAN_PATH`), `tests/cubical/run.sh`. Every new rule needs a positive and a negative test.
* File ownership:
  * kernel core (K1): `src/kernel/cubical.{h,cpp}`, `type_checker.*`, `environment.*`,
    `declaration.*`, `src/Lean/Cubical/Kernel.lean`.
  * kernel Glue (K2): `src/kernel/cubical_glue.{h,cpp}` (+ agreed hooks in `cubical.cpp`).
  * kernel HIT (K3): `src/kernel/cubical_hit.{h,cpp}`, `inductive.cpp`.
  * elaborator (E): `src/Lean/Elab/Cubical/**`, `src/Lean/Meta/Cubical/**`, hooks in
    existing elaborator files, `cubical/**`.
  * pattern matching (P): `src/Lean/Meta/Match/Cubical/**`, `src/Lean/Elab/Cubical/Match*`.
