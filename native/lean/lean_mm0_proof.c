/* A consumer of the typing and conversion graph. The diagonal of typed equality is typing. Each recursive result states
 * a complete judgment in the caller's named scope. */
#include "lean_mm0.h"
#include "lean_operations.h"

static Proof conversion(LeanClaim *, Form, LeanProof);

static Form read_in(LeanClaim *c, LeanTerm ctx, Form g, LeanTerm e) {
    /* A type annotation in a surrounding scope can contain unrelated
     * binders. Only the variables in scope need a slot in this term. */
    uint64_t vars = 0;
    for (Form it = g; it && it != c->empty; it = operand(c, it, 0))
        vars |= receipt_names(c, operand(c, it, 1));
    return receipt_expr(c, receipt_zeta(c, ctx, e), c->k->parameters, g, vars);
}

static Form field(LeanClaim *c, Proof p, uint32_t i) {
    return operand(c, claim_of(c, p), i);
}

static Proof at_type(LeanClaim *c, Proof p, Form type) {
    if (!p || !type) return 0;
    if (field(c, p, 5) == type) return p;
    return receipt_fit(c, p, equality(c, field(c, p, 2), field(c, p, 3), field(c, p, 4), type));
}

static Proof irrelevant(LeanClaim *c, Proof prop, Proof lhs, Proof rhs) {
    prop = at_type(c, prop, FORM(c, "univ", c->base));
    Form type = field(c, prop, 3);
    return USE(c, "proofIrrel", 0, prop, at_type(c, lhs, type), at_type(c, rhs, type));
}

static Proof expose(LeanClaim *c, Proof p, const char *want) {
    if (!p) return 0;
    Form type = field(c, p, 5);
    if (named(c, type, want)) return p;
    Form g = field(c, p, 2);
    LeanKernel *k = c->k;
    LeanTerm ctx = receipt_context(c, g), t = receipt_read(c, g, type);
    LeanProof h = lean_whnf(k, ctx, t);
    if (!h || t == result(k, h)) return outside(c, "MMB type exposure");
    Form target = read_in(c, ctx, g, result(k, h));
    if (!named(c, target, want)) return outside(c, "MMB type exposure");
    return at_type(c, p, target);
}

/* Transitivity and beta demand the same type on both sides. A difference
 * in spelling alone needs only eqAlpha. A real conversion is a new edge
 * of the current declaration's graph, checked by the usual consumer. */
Proof receipt_cast(LeanClaim *c, Proof p, Form target) {
    Form g = field(c, p, 2), type = field(c, p, 5);
    LeanTerm a = receipt_read(c, g, type), b = receipt_read(c, g, target);
    if (!a || !b) return 0;
    if (a == b) return p;
    LeanTerm ctx = receipt_context(c, g);
    LeanProof h = lean_compare(c->k, ctx, a, b);
    if (!h) return outside(c, "MMB type conversion");
    Proof eq = expose(c, conversion(c, g, h), "univ");
    if (!eq) return 0;
    eq = receipt_fit(c, eq, equality(c, g, type, target, field(c, eq, 5)));
    return USE(c, "conv", 0, eq, p);
}

static Proof compose(LeanClaim *c, Proof p, Proof q) {
    if (!p || !q) return 0;
    q = receipt_fit(c, q, equality(c, field(c, p, 2), field(c, p, 4), field(c, q, 4), field(c, p, 5)));
    return USE(c, "trans", 0, p, q);
}

static Proof by_sort(LeanClaim *c, Form g, Form lhs, Form rhs) {
    Form u = operand(c, lhs, 0), v = operand(c, rhs, 0);
    Form type = FORM(c, "univ", FORM(c, "succ", u));
    return USE(c, "sortEq", equality(c, g, lhs, rhs, type), receipt_universes(c, u, v));
}

/* A variable is licensed only at its binder, with exactly that domain.
 * Definitions in the local context have already been substituted. */
static Proof by_lookup(LeanClaim *c, Form g, Form x) {
    if (!receipt_tick(c)) return 0;
    if (!g || g == c->empty) return outside(c, "MMB local hypothesis");
    if (operand(c, g, 1) == x)
        return AX(c, "here", FORM(c, "lookup", g, x, operand(c, g, 2)));
    Proof p = by_lookup(c, operand(c, g, 0), x);
    Form a = operand(c, claim_of(c, p), 2);
    return USE(c, "there", FORM(c, "lookup", g, x, a), p);
}

static Proof by_var(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    uint32_t i = index_of(k, first(k, s->a));
    LeanTerm it = s->context;
    for (uint32_t j = 0; j < i; ++j) it = first(k, it);
    if (third(k, it)) {
        /* The let has its own obligation at the written annotation.
         * Its uses in this statement have already been substituted.
         * Preserve the value's inferred type up to its next use. */
        LeanTerm val = lean_lookup(k, s->context, i, true);
        return receipt_typing(c, g, lean_infer(k, s->context, val));
    }
    Form x = read_in(c, s->context, g, s->a);
    Proof p = by_lookup(c, g, x);
    return USE(c, "var", equality(c, g, x, x, operand(c, claim_of(c, p), 2)), p);
}

static Proof by_const(LeanClaim *c, Form g, LeanTerm a, LeanTerm b) {
    LeanKernel *k = c->k;
    const LeanDecl *d = lean_find(k, first(k, a));
    if (!d) return outside(c, "MMB undeclared constant");
    Form lhs = read_in(c, k->nil, g, a), rhs = read_in(c, k->nil, g, b);
    Form name = operand(c, lhs, 0), ls = operand(c, lhs, 1), ms = operand(c, rhs, 1);
    Form fact = tc_memo_get(&c->declarations, name);
    if (!fact) return outside(c, "MMB undeclared dependency");
    Form type = operand(c, fact, 3);
    Proof inst = receipt_instance(c, ls, type);
    Form goal = equality(c, g, lhs, rhs, operand(c, claim_of(c, inst), 2));
    return USE(c, "constEq", goal, receipt_world(c, fact), receipt_levels_eq(c, ls, ms), inst);
}

static Proof application(LeanClaim *c, Proof f, Proof arg) {
    if (!f || !arg || !receipt_tick(c)) return 0;
    f = expose(c, f, "pi");
    Form g = field(c, f, 2), a = field(c, arg, 3), b = field(c, arg, 4);
    Form type = field(c, f, 5);
    if (!named(c, type, "pi")) return outside(c, "MMB function exposure");
    Form fn = receipt_family(c, type, g, a, b);
    Form x = operand(c, fn, 0), domain = operand(c, fn, 1), body = operand(c, fn, 2);
    Proof sub = receipt_subst(c, x, a, body);
    return USE(c, "appEq", 0, at_type(c, f, fn), at_type(c, arg, domain), sub);
}

static Proof abstraction(LeanClaim *c, Form g, const LeanStep *s, bool equality_step) {
    Proof dom = equality_step ? conversion(c, g, s->premise[0]) : receipt_typing(c, g, s->premise[0]);
    dom = expose(c, dom, "univ");
    if (!dom) return 0;
    Form a = field(c, dom, 3), b = field(c, dom, 4);
    Form x = receipt_fresh(c, receipt_names(c, g) | receipt_names(c, a) | receipt_names(c, b));
    Form next = FORM(c, "push", g, x, a);
    Proof body = equality_step ? conversion(c, next, s->premise[1]) : receipt_typing(c, next, s->premise[1]);
    if (tag(c->k, s->a) == L_PI) return USE(c, "piEq", 0, dom, expose(c, body, "univ"));
    return USE(c, "lamEq", 0, dom, body);
}

static Proof beta(LeanClaim *c, LeanTerm ctx, Form g, LeanTerm f, LeanTerm arg) {
    LeanKernel *k = c->k;
    LeanProof p = lean_check(k, ctx, arg, domain(k, f));
    Proof value = receipt_typing(c, g, p);
    if (!value) return 0;
    Form a = field(c, value, 3), dom = field(c, value, 5);
    uint64_t avoid = receipt_names(c, a);
    Form x = receipt_fresh(c, receipt_names(c, g) | receipt_names(c, dom) | avoid);
    Form next = FORM(c, "push", g, x, dom);
    LeanTerm ext = extend(k, ctx, domain(k, f));
    Proof body = receipt_typing(c, next, lean_infer(k, ext, body_of(k, f)));
    if (!body) return 0;
    Form b = receipt_prepare(c, field(c, body, 3), x, avoid);
    Form t = receipt_prepare(c, field(c, body, 5), x, avoid);
    body = receipt_fit(c, body, equality(c, next, b, b, t));
    return USE(c, "beta", 0, body, value, receipt_subst(c, x, a, b), receipt_subst(c, x, a, t));
}

static Proof equation(LeanClaim *c, Form g, Form fact, Form ls) {
    Proof p = receipt_instance(c, ls, operand(c, fact, 2));
    Proof q = receipt_instance(c, ls, operand(c, fact, 3));
    Proof r = receipt_instance(c, ls, operand(c, fact, 4));
    Form goal = equality(c, g, field(c, p, 2), field(c, q, 2), field(c, r, 2));
    return USE(c, "extra", goal, receipt_world(c, fact), receipt_levels_eq(c, ls, ls), p, q, r);
}

static Proof nat_history(LeanClaim *c) {
    LeanKernel *k = c->k;
    return receipt_world(c, FORM(c, "natInduct", c->world, receipt_name(c, k->nat),
                                 receipt_name(c, k->nat_zero), receipt_name(c, k->nat_succ)));
}

static Proof nat_typing(LeanClaim *c, Form g, Form term) {
    LeanKernel *k = c->k;
    LeanTerm z = mono(k, k->nat_zero), f = mono(k, k->nat_succ);
    Proof zero = by_const(c, g, z, z), step = by_const(c, g, f, f);
    Form nat = field(c, zero, 5);
    step = at_type(c, step, FORM(c, "pi", receipt_fresh(c, receipt_names(c, g)), nat, nat));
    return USE(c, "natLitRefl", equality(c, g, term, term, nat), nat_history(c), zero, step);
}

static Proof nat_expansion(LeanClaim *c, Form g, LeanTerm x, LeanTerm y) {
    LeanKernel *k = c->k;
    Proof p = receipt_typing(c, g, lean_infer(k, k->nil, y));
    if (!p) return 0;
    if (y == mono(k, k->nat_zero)) return USE(c, "natLitZero", 0, nat_history(c), p);
    Form a = operand(c, operand(c, field(c, p, 3), 1), 0);
    Form b = operand(c, read_in(c, k->nil, g, x), 0);
    Proof step = receipt_successor(c, a);
    if (field(c, step, 1) != b) return outside(c, "MMB numeral successor");
    return USE(c, "natLitSucc", 0, nat_history(c), step, p);
}

static Proof numeric_arg(LeanClaim *c, Form g, LeanProof proof) {
    LeanKernel *k = c->k;
    Proof arg = conversion(c, g, proof);
    LeanTerm v = result(k, proof);
    if (!arg || v != mono(k, k->nat_zero)) return arg;
    LeanTerm literal = LEAN_NODE(k, L_NAT, small(k, 0));
    Proof zero = nat_expansion(c, g, literal, v);
    return compose(c, arg, USE(c, "symm", 0, zero));
}

static Proof compute(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    uint32_t n;
    LeanTerm fn = lean_spine(k, s->a, &n);
    const LeanDecl *d = tag(k, fn) == L_CONST ? lean_find(k, first(k, fn)) : NULL;
    if (!d || n < 1 || n > 2) return outside(c, "MMB arithmetic");
    if (d->radix) return outside(c, "MMB nonbinary scaling");
    Proof p = by_const(c, g, fn, fn);
    for (uint32_t j = 0; p && j < n; ++j)
        p = application(c, p, numeric_arg(c, g, s->premise[j]));
    if (!p) return 0;
    if (d->name == k->nat_succ) {
        LeanTerm ctor = lean_natural_reduce(k, s->b, true);
        return compose(c, p, USE(c, "symm", 0, nat_expansion(c, g, s->b, ctor)));
    }
    Form value = read_in(c, s->context, g, s->b);
    Form goal = equality(c, g, field(c, p, 4), value, field(c, p, 5));
    return compose(c, p, receipt_arithmetic(c, d->arithmetic, goal));
}

/* The evaluator can open a whole telescope together. MM0 checks each
 * application and each contraction separately. Only the original
 * binders count, even if a substitution returns another lambda. */
static Proof open_lambdas(LeanClaim *c, Form g, const LeanStep *s, LeanTerm fn,
                          LeanTerm rhs, uint32_t n, Proof result) {
    LeanKernel *k = c->k;
    LeanTerm local[16], *args = n <= 16 ? local : malloc((size_t)n * sizeof(*args));
    if (!args) return resource(c, "MMB argument spine");
    lean_arguments(k, s->a, args, n);
    uint32_t take = lean_lambda_prefix(k, rhs, n, NULL);
    for (uint32_t j = 0; j < n; ++j) {
        LeanTerm x = args[j];
        bool first_beta = !j && s->why == LE_BETA;
        if (!first_beta) {
            LeanProof p = lean_expose(k, lean_infer(k, s->context, fn), L_PI);
            if (!p) {
                result = outside(c, "MMB function type");
                break;
            }
            LeanTerm type = lean_step(k, p)->b;
            Proof arg = receipt_typing(c, g, lean_check(k, s->context, x, domain(k, type)));
            result = application(c, result, arg);
            if (!result) break;
        }
        if (j < take) {
            Proof step = beta(c, s->context, g, rhs, x);
            result = first_beta ? step : compose(c, result, step);
            if (!result) break;
            if (j+1 < take) rhs = lean_open(k, rhs, x);
        }
        if (j+1 < n) fn = app(k, fn, x);
    }
    if (args != local) free(args);
    return result;
}

static Proof unfold(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    uint32_t n;
    LeanTerm fn = lean_spine(k, s->a, &n);
    const LeanDecl *d = lean_find(k, first(k, fn));
    if (!d || d->kind != LD_DEF) return outside(c, "MMB definition");
    Form ls = receipt_levels(c, second(k, fn), k->parameters);
    Form fact = 0, name = receipt_name(c, d->name);
    for (size_t i = 0; i < c->nfacts; ++i) {
        Form f = c->facts[i], a = operand(c, f, 2);
        if (named(c, f, "equation") && named(c, a, "constant") && operand(c, a, 0) == name) {
            fact = f;
            break;
        }
    }
    if (!fact) return outside(c, "MMB definition equation");
    Proof result = equation(c, g, fact, ls);
    LeanTerm rhs = lean_instantiate(k, d->value, d->params, second(k, fn));
    return result && rhs ? open_lambdas(c, g, s, fn, rhs, n, result) : 0;
}

static Form head_of(LeanClaim *c, Form x) {
    while (named(c, x, "app")) x = operand(c, x, 0);
    return named(c, x, "constant") ? operand(c, x, 0) : 0;
}

static Form computation_fact(LeanClaim *c, LeanTerm fn, LeanTerm ctor) {
    Form name = receipt_name(c, fn), constructor = receipt_name(c, ctor);
    for (size_t i = 0; i < c->nfacts; ++i) {
        Form f = c->facts[i];
        if (!named(c, f, "equation")) continue;
        Form lhs = operand(c, f, 2);
        while (named(c, lhs, "lam")) lhs = operand(c, lhs, 2);
        if (head_of(c, lhs) == name && head_of(c, operand(c, lhs, 1)) == constructor) return f;
    }
    return outside(c, "MMB recursor equation");
}

/* Apply a closed computation equation at the actual parameters. Both
 * endpoints are functions, so the two beta steps have opposite roles. */
static Proof specialize(LeanClaim *c, Form g, LeanTerm ctx, Proof p, LeanTerm arg) {
    if (!p || !receipt_tick(c)) return 0;
    LeanKernel *k = c->k;
    /* Readback of a partially applied equation lives in the scope with
     * local definitions substituted. Use those same indices for its
     * next argument, even when a let separates two ordinary binders. */
    arg = receipt_zeta(c, ctx, arg);
    ctx = receipt_context(c, g);
    if (!arg || !ctx) return 0;
    LeanTerm left = receipt_read(c, g, field(c, p, 3));
    LeanTerm right = receipt_read(c, g, field(c, p, 4));
    if (tag(k, left) != L_LAM || tag(k, right) != L_LAM)
        return outside(c, "MMB computation telescope");
    Proof x = receipt_typing(c, g, lean_check(k, ctx, arg, domain(k, left)));
    Proof step = application(c, p, x);
    if (!step) return 0;
    Proof l = beta(c, ctx, g, left, arg), r = beta(c, ctx, g, right, arg);
    return compose(c, USE(c, "symm", 0, l), compose(c, step, r));
}

/* Match an elimination's actual indices to the indices computed from
 * its constructor. Keep the proof of its major premise, including K. */
static Proof operands(LeanClaim *c, Form g, LeanTerm ctx, LeanTerm a, LeanTerm b, Proof last) {
    if (!a || !b || !receipt_tick(c)) return 0;
    LeanKernel *k = c->k;
    if (a == b) return receipt_typing(c, g, lean_infer(k, ctx, a));
    if (tag(k, a) != L_APP || tag(k, b) != L_APP)
        return conversion(c, g, lean_compare(k, ctx, a, b));
    Proof p = operands(c, g, ctx, first(k, a), first(k, b), 0);
    LeanTerm x = second(k, a), y = second(k, b);
    if (!last || receipt_read(c, g, field(c, last, 4)) != y)
        last = conversion(c, g, lean_compare(k, ctx, x, y));
    return application(c, p, last);
}

static Proof eliminate(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    LeanTerm ctx = receipt_context(c, g);
    LeanTerm src = receipt_zeta(c, s->context, s->a);
    uint32_t n, argc;
    LeanTerm h = lean_spine(k, src, &n);
    const LeanDecl *rec = lean_find(k, first(k, h));
    if (!rec) return outside(c, "MMB recursor");
    LeanTerm arg = receipt_zeta(c, s->context, result(k, s->premise[0]));
    Proof major = conversion(c, g, s->premise[0]);
    if (!major) return 0;
    if (tag(k, arg) == L_NAT) {
        LeanTerm constructor = lean_natural_reduce(k, arg, true);
        major = compose(c, major, nat_expansion(c, g, arg, constructor));
        if (!major) return 0;
        arg = constructor;
    }
    LeanTerm ctor = lean_spine(k, arg, &argc);
    if (tag(k, ctor) != L_CONST) return outside(c, "MMB constructor form");
    if (s->why == LE_QUOT && rec->ordinal == 3) {
        /* Quot.ind returns a proof. Its result agrees by irrelevance. */
        LeanTerm rhs = receipt_zeta(c, s->context, s->b);
        LeanProof l = lean_infer(k, ctx, src);
        LeanTerm ty = result(k, l);
        Proof prop = receipt_typing(c, g, lean_check(k, ctx, ty, k->prop));
        return irrelevant(c, prop, receipt_typing(c, g, l),
                          receipt_typing(c, g, lean_check(k, ctx, rhs, ty)));
    }
    Form fact = computation_fact(c, rec->name, first(k, ctor));
    Proof p = equation(c, g, fact, receipt_levels(c, second(k, h), k->parameters));
    uint32_t fixed = s->why == LE_QUOT ? 5 : rec->num_params + rec->motives + rec->minors;
    const LeanEquation *eq = lean_method(rec, first(k, ctor));
    uint32_t fields = s->why == LE_QUOT ? 1 : eq ? eq->fields : 0;
    if ((!eq && s->why != LE_QUOT) || fields > argc || fixed >= n)
        return outside(c, "MMB elimination arity");
    for (uint32_t i = 0; p && i < fixed; ++i) p = specialize(c, g, ctx, p, lean_arg(k, src, n-1-i));
    for (uint32_t i = fields; p && i; --i) p = specialize(c, g, ctx, p, lean_arg(k, arg, i-1));
    if (!p) return 0;
    LeanTerm lhs = receipt_read(c, g, field(c, p, 3));
    if (lhs != src) p = compose(c, operands(c, g, ctx, src, lhs, major), p);
    return p;
}

/* A historical elimination may see a constructor under a theorem. The
 * theorem's proof can mention constants that its public type never needs.
 * For a single constructor of shape
 *
 *     mk : (i : I) -> H i -> F i
 *
 * with an index telescope i, recover the last premise from the major h
 * itself. Eliminate h into Prop with motive (fun i _ => H i) and minor
 * (fun i p ... => p). No equation for the theorem is available. */
static LeanTerm premise_motive(LeanClaim *c, LeanTerm ctor, LeanTerm motive, uint32_t indices) {
    LeanKernel *k = c->k;
    if (!receipt_tick(c) || tag(k, ctor) != L_PI || tag(k, motive) != L_PI) return 0;
    LeanTerm domain_here = domain(k, motive), body;
    if (indices) {
        if (domain(k, ctor) != domain_here) return 0;
        body = premise_motive(c, body_of(k, ctor), body_of(k, motive), indices-1);
    } else {
        /* The constructor result must be the same family at the same
         * indices, weakened under the additional proof field. */
        if (body_of(k, ctor) != lift(k, domain_here, 1)) return 0;
        body = lift(k, domain(k, ctor), 1);
    }
    return body ? lam(k, domain_here, body) : 0;
}

static LeanTerm premise_minor(LeanClaim *c, LeanTerm type, uint32_t fields, uint32_t depth) {
    LeanKernel *k = c->k;
    if (!type || !receipt_tick(c)) return 0;
    if (tag(k, type) != L_PI)
        return depth >= fields ? var(k, depth-fields) : 0;
    LeanTerm body = premise_minor(c, body_of(k, type), fields, depth+1);
    return body ? lam(k, domain(k, type), body) : 0;
}

static LeanTerm public_constructor(LeanClaim *c, LeanTerm call) {
    LeanKernel *k = c->k;
    uint32_t n;
    LeanTerm head = lean_spine(k, call, &n);
    const LeanDecl *rec = tag(k, head) == L_CONST ? lean_find(k, first(k, head)) : NULL;
    if (!rec || rec->kind != LD_REC || rec->motives != 1 || rec->minors != 1 ||
        rec->rule_count != 1 || (uint64_t)rec->num_params + rec->indices + 3 != n ||
        !lean_eliminates_proof(k, rec, second(k, head))) return 0;
    const LeanDecl *ctor = lean_find(k, rec->rules[0].constructor);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != rec->family ||
        ctor->num_params != rec->num_params || ctor->fields != rec->indices+1) return 0;

    /* Only the motive universe changes. Retain the actual family levels
     * and supply exactly the original uniform arguments to both heads. */
    LeanTerm levels = second(k, head);
    uint32_t count = width(k, levels);
    if (!count || width(k, ctor->params) != count-1) return 0;
    LeanTerm *ls = calloc(count, sizeof(*ls));
    if (!ls) return resource(c, "MMB recursor universes");
    ls[0] = k->zero;
    for (uint32_t i = 1; i < count; ++i) ls[i] = part(k, levels, i);
    LeanTerm us = lean_vector(k, ls, count), vs = lean_vector(k, ls+1, count-1);
    free(ls);
    if (!us || !vs) return 0;
    LeanTerm select = constant(k, rec->name, us), mk = constant(k, ctor->name, vs);
    LeanTerm rt = lean_instantiate(k, rec->type, rec->params, us);
    LeanTerm ct = lean_instantiate(k, ctor->type, ctor->params, vs);
    for (uint32_t i = 0; i < rec->num_params; ++i) {
        if (!receipt_tick(c) || tag(k, rt) != L_PI || tag(k, ct) != L_PI) return 0;
        LeanTerm x = lean_arg(k, call, n-i-1);
        select = app(k, select, x);
        mk = app(k, mk, x);
        rt = lean_open(k, rt, x);
        ct = lean_open(k, ct, x);
    }
    if (tag(k, rt) != L_PI) return 0;
    LeanTerm motive = premise_motive(c, ct, domain(k, rt), rec->indices);
    if (!motive) return 0;
    rt = lean_open(k, rt, motive);
    if (tag(k, rt) != L_PI) return 0;
    LeanTerm minor = premise_minor(c, domain(k, rt), ctor->fields, 0);
    if (!minor) return 0;
    select = app2(k, select, motive, minor);
    for (uint32_t i = rec->indices; i; --i) {
        if (!receipt_tick(c)) return 0;
        LeanTerm x = lean_arg(k, call, i);
        select = app(k, select, x);
        mk = app(k, mk, x);
    }
    return app(k, mk, app(k, select, second(k, call)));
}

/* Replace both steps together only if the new middle term contracts
 * to the original endpoint. Each step still needs its own MM0 proof. */
static void public_elimination(LeanClaim *c, const LeanStep *s, LeanProof *x, LeanProof *y) {
    LeanKernel *k = c->k;
    const LeanStep *reduce = lean_step(k, *x), *contract = lean_step(k, *y);
    if (!reduce || reduce->why != LE_IOTA || !contract || contract->why != LE_BETA) return;
    LeanTerm major = second(k, s->a);
    const LeanDecl *d = lean_root_decl(k, major);
    if (!d || d->kind != LD_THM) return;
    LeanTerm image = public_constructor(c, s->a);
    if (!image) return;
    LeanProof same = lean_proof_equality(k, s->context, major, image);
    if (!same) return;
    LeanProof left = lean_mk_computation(k, LE_IOTA, s->context, s->a, same, 0);
    if (!left) return;
    LeanProof right = lean_mk_beta(k, s->context, result(k, left));
    if (right && result(k, right) == s->b) {
        *x = left;
        *y = right;
    }
}

static Proof compare(LeanClaim *c, Form g, const LeanStep *s) {
    LeanKernel *k = c->k;
    LeanTerm ctx = s->context, a = s->a, b = s->b;
    LeanProof x = s->premise[0], y = s->premise[1];
    switch (s->why) {
    case LE_REFL: return receipt_typing(c, g, lean_infer(k, ctx, a));
    case LE_LOOKUP: case LE_ZETA: return receipt_typing(c, g, lean_infer(k, ctx, b));
    case LE_WEAKEN: case LE_CONTEXT: return conversion(c, g, x);
    case LE_SYMM: return USE(c, "symm", 0, conversion(c, g, x));
    case LE_TRANS:
        public_elimination(c, s, &x, &y);
        return compose(c, conversion(c, g, x), conversion(c, g, y));
    case LE_CONST: return by_const(c, g, a, b);
    case LE_SORT: return by_sort(c, g, read_in(c, ctx, g, a), read_in(c, ctx, g, b));
    case LE_APP: return application(c, conversion(c, g, x), conversion(c, g, y));
    case LE_PI: case LE_LAM: return abstraction(c, g, s, true);
    case LE_BETA: {
        if (tag(k, first(k, a)) == L_LAM) return beta(c, ctx, g, first(k, a), second(k, a));
        uint32_t n;
        LeanTerm fn = lean_spine(k, a, &n);
        return open_lambdas(c, g, s, fn, fn, n, 0);
    }
    case LE_DELTA: return unfold(c, g, s);
    case LE_IOTA: case LE_QUOT: return eliminate(c, g, s);
    case LE_LITERAL:
        if (tag(k, a) == L_NAT) return nat_expansion(c, g, a, b);
        return receipt_string(c, equality(c, g, read_in(c, ctx, g, a), read_in(c, ctx, g, b),
                                          read_in(c, k->nil, g, mono(k, k->string))), true);
    case LE_COMPUTE: return compute(c, g, s);
    case LE_OFFSET: {
        Proof arg = conversion(c, g, x);
        LeanTerm v = result(k, x);
        if (tag(k, v) == L_NAT) {
            LeanTerm ctor = lean_natural_reduce(k, v, true);
            arg = compose(c, arg, nat_expansion(c, g, v, ctor));
            v = ctor;
        }
        if (!arg) return 0;
        bool successor = v != mono(k, k->nat_zero);
        Proof prefix = application(c, receipt_typing(c, g, lean_infer(k, ctx, first(k, a))), arg);
        Proof p = receipt_addition(c, g, successor);
        p = specialize(c, g, ctx, p, second(k, first(k, a)));
        if (successor) p = specialize(c, g, ctx, p, second(k, v));
        return compose(c, prefix, p);
    }
    case LE_OBSERVE: {
        /* A demanded constructor is observable to the evaluator.
         * The certificate must account for every reduction to it. */
        LeanProof head = lean_whnf(k, ctx, a);
        LeanTerm v = result(k, head);
        Proof h = conversion(c, g, head);
        if (v == b || !h) return h;
        if (tag(k, b) == L_NAT) {
            LeanTerm ctor = lean_natural_reduce(k, b, true);
            if (v != ctor) h = compose(c, h, conversion(c, g, lean_compare(k, ctx, v, ctor)));
            return compose(c, h, USE(c, "symm", 0, nat_expansion(c, g, b, ctor)));
        }
        return outside(c, "MMB constructor observation");
    }
    case LE_STRUCT: return receipt_struct_eta(c, g, s);
    case LE_PROJ: case LE_FIELD: {
        Proof obj = conversion(c, g, x);
        /* A conversion may preserve an alias for the receiver type.
         * The projection rule needs the exposed family and arguments. */
        if (obj && head_of(c, field(c, obj, 5)) != receipt_name(c, first(k, a))) {
            LeanTerm type = receipt_read(c, g, field(c, obj, 5));
            LeanTerm scope = receipt_context(c, g);
            LeanTerm base = result(k, lean_whnf(k, scope, type));
            if (!base) return outside(c, "MMB projection receiver");
            obj = at_type(c, obj, read_in(c, scope, g, base));
        }
        Proof proj = receipt_projection(c, g, a, obj);
        if (s->why == LE_PROJ || !proj) return proj;
        Proof step = receipt_field(c, g, a, obj);
        return field(c, proj, 3) == field(c, proj, 4) ? step : compose(c, proj, step);
    }
    case LE_ETA: {
        Proof f = receipt_typing(c, g, x);
        Form ty = receipt_apart(c, field(c, f, 5), receipt_names(c, field(c, f, 3)));
        Proof eta = USE(c, "eta", 0, at_type(c, f, ty));
        return USE(c, "symm", 0, eta);
    }
    case LE_IRREL: {
        Proof lhs = receipt_typing(c, g, x), rhs = receipt_typing(c, g, y);
        Proof prop = receipt_typing(c, g, s->premise[3]);
        if (field(c, lhs, 5) != field(c, rhs, 5)) {
            Proof ty = expose(c, conversion(c, g, s->premise[2]), "univ");
            rhs = USE(c, "conv", 0, USE(c, "symm", 0, ty), at_type(c, rhs, field(c, ty, 4)));
        }
        return irrelevant(c, prop, lhs, rhs);
    }
    default: return outside(c, "MMB computation");
    }
}

static Proof typing(LeanClaim *c, Form g, const LeanStep *s) {
    LeanProof x = s->premise[0], y = s->premise[1];
    switch (s->why) {
    case LT_VAR: return by_var(c, g, s);
    case LT_SORT: {
        Form term = read_in(c, s->context, g, s->a);
        return by_sort(c, g, term, term);
    }
    case LT_CONST: return by_const(c, g, s->a, s->a);
    case LT_PI: case LT_LAM: return abstraction(c, g, s, false);
    case LT_APP: case LT_SPINE: {
        unsigned limit;
        const LeanProof *premises = lean_inputs(c->k, s, &limit);
        if (!premises) return outside(c, "MMB application");
        /* A recursive conversion can extend the graph while we consume
         * its arguments. Snapshot this short vector before the first call. */
        LeanProof inputs[LEAN_SPINE + 1];
        for (unsigned j = 0; j < limit; ++j) inputs[j] = premises[j];
        Proof fn = receipt_typing(c, g, inputs[0]);
        for (unsigned j = 1; fn && j < limit && inputs[j]; ++j)
            fn = application(c, fn, receipt_typing(c, g, inputs[j]));
        return fn;
    }
    case LT_CONV: {
        Proof v = receipt_typing(c, g, x);
        if (!v) return 0;
        /* A conversion through an erased annotation could cite a
         * definition absent from this statement's dependencies. If
         * elimination changed the starting type, connect the actual
         * endpoints directly using a checked conversion. */
        LeanTerm source = receipt_read(c, g, field(c, v, 5));
        if (!source) return 0;
        if (source != receipt_zeta(c, s->context, result(c->k, x)))
            return at_type(c, v, read_in(c, s->context, g, s->b));
        Proof eq = expose(c, conversion(c, g, y), "univ");
        return USE(c, "conv", 0, eq, at_type(c, v, field(c, eq, 3)));
    }
    case LT_WEAKEN: case LT_CONTEXT: return receipt_typing(c, g, x);
    case LT_LET: return receipt_typing(c, g, s->premise[2]);
    case LT_PROJ: return receipt_projection(c, g, s->a, receipt_typing(c, g, x));
    case LT_LITERAL: {
        Form term = read_in(c, s->context, g, s->a);
        if (tag(c->k, s->a) == L_NAT) return nat_typing(c, g, term);
        return receipt_string(c, equality(c, g, term, term, read_in(c, s->context, g, s->b)), false);
    }
    default: return outside(c, "MMB typing");
    }
}

/* Proof indices are shared across scopes. The first occurrence measures
 * the expansion. A second occurrence in a different scope pays for
 * abstraction only when the closed proof was substantial. */
static Proof transport(LeanClaim *c, Form g, LeanProof id, bool typed) {
    if (!id || !g || !receipt_tick(c)) return 0;
    uint64_t key = lean_key(g, id);
    TcTermMemo *memo = typed ? &c->typings : &c->conversions;
    Proof p = tc_memo_get(memo, key);
    if (p) return p;
    /* A conversion may request formation of an intermediate endpoint.
     * Copy the step before the shared evidence vector can grow. */
    LeanStep s = *lean_step(c->k, id);
    if ((s.why <= LT_LITERAL) != typed) return outside(c, "MMB evidence kind");
    bool closed = !c->ambient && !c->in_law && s.context == c->k->nil;
    uint32_t slot = closed ? tc_memo_get(&c->repeated, id) : 0;
    size_t before = tc_terms_extent(c->graph.terms);
    if (slot) {
        LeanShared *known = &c->shared[slot-1];
        if (!known->lemma.proof) {
            LeanTerm type = typed ? s.b : receipt_read(c, field(c, known->first, 2), field(c, known->first, 5));
            known->lemma.levels = width(c->k, c->k->parameters);
            if (!type || !receipt_abstract(c, &known->lemma, s.a, typed ? s.a : s.b, type, id)) return 0;
        }
        p = receipt_specialize(c, g, &known->lemma);
    } else if (typed) {
        p = typing(c, g, &s);
    } else {
        p = compare(c, g, &s);
    }
    if (!p) return 0;
    /* A type used under a binder determines the exact extended context.
     * Elsewhere preserve the witness's own names until the consuming
     * application, conversion, projection or public claim fixes them. */
    if (typed && tag(c->k, s.b) == L_SORT) {
        Form term = read_in(c, s.context, g, s.a);
        p = receipt_fit(c, p, equality(c, g, term, term, read_in(c, s.context, g, s.b)));
    }
    if (p && closed && !slot && tc_terms_extent(c->graph.terms) - before > 512) {
        if (c->nshared >= UINT32_MAX || !lean_reserve(c->k, (void **)&c->shared, &c->shared_capacity,
                c->nshared+1, sizeof(*c->shared))) return resource(c, "MMB shared judgments");
        c->shared[c->nshared++] = (LeanShared){.first=p};
        cached(c, &c->repeated, id, (uint32_t)c->nshared);
    }
    return cached(c, memo, key, p);
}

Proof receipt_typing(LeanClaim *c, Form g, LeanProof id) {
    return transport(c, g, id, true);
}

static Proof conversion(LeanClaim *c, Form g, LeanProof id) {
    return transport(c, g, id, false);
}

Proof receipt_transport(LeanClaim *c, Form g, LeanProof id) {
    const LeanStep *s = lean_step(c->k, id);
    return s ? transport(c, g, id, s->why <= LT_LITERAL) : 0;
}

/* A library premise is a particular typed equality with a fixed scope.
 * The graph already contains the comparisons used for recognition. */
Proof receipt_judgment(LeanClaim *c, Form goal) {
    LeanKernel *k = c->k;
    if (operand(c, goal, 0) != c->world || operand(c, goal, 1) != c->n)
        return outside(c, "MMB literal judgment");
    Form g = operand(c, goal, 2);
    LeanTerm ctx = receipt_context(c, g);
    LeanTerm a = receipt_read(c, g, operand(c, goal, 3));
    LeanTerm b = receipt_read(c, g, operand(c, goal, 4));
    if (!ctx || !a || !b) return 0;
    Proof proof = a == b ? receipt_typing(c, g, lean_infer(k, ctx, a))
                         : conversion(c, g, lean_compare(k, ctx, a, b));
    return proof ? receipt_fit(c, proof, goal) : outside(c, "MMB literal judgment");
}
