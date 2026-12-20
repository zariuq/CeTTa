/* Local computation justified by the admitted environment. No reduction
 * below is allowed to run proof search or consult the input's proposed
 * equations directly. */
#include "lean_kernel.h"

/* Lambda binders are consecutive only in the original function. A new
 * lambda exposed by substitution starts a separate reduction. */
static LeanTerm open_prefix(LeanKernel *k, LeanTerm body, const LeanTerm *xs, uint32_t count) {
    uint32_t take = lean_lambda_prefix(k, body, count, &body);
    body = lean_term(k, tc_binder_instantiate(k->binder, body, xs, take));
    return lean_apply(k, body, xs+take, count-take);
}

void lean_arguments(const LeanKernel *k, LeanTerm term, LeanTerm *out, uint32_t n) {
    while (n) {
        out[--n] = second(k, term);
        term = first(k, term);
    }
}

static LeanTerm open_spines(LeanKernel *k, LeanTerm body, LeanTerm prefix, uint32_t n,
                            LeanTerm suffix, uint32_t m) {
    if (!body || (!n && !m)) return body;
    LeanTerm stack[16];
    if (n > UINT32_MAX - m) {
        lean_fail(k, LEAN_RESOURCE, "declaration arity");
        return 0;
    }
    LeanTerm *xs = n+m <= 16 ? stack : malloc((size_t)(n+m) * sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "declaration arguments"); return 0; }
    lean_arguments(k, prefix, xs, n);
    lean_arguments(k, suffix, xs+n, m);
    LeanTerm out = open_prefix(k, body, xs, n+m);
    if (xs != stack) free(xs);
    return out;
}

LeanTerm lean_open_arguments(LeanKernel *k, LeanTerm body, LeanTerm values) {
    uint32_t n = width(k, values);
    if (!body || !n) return body;
    /* A procedure may specialize one body many times at the same
     * arguments. Both the body and the complete vector are interned.
     * Nonzero high words distinguish these proposals from the checker's
     * unfolding of a named application. The binder caches unary opens. */
    uint64_t key = lean_key(body, values);
    if (n > 1) {
        LeanTerm cached = tc_memo_get(&k->head_cache, key);
        if (cached) return cached;
    }
    LeanTerm stack[16];
    LeanTerm *xs = n <= 16 ? stack : malloc((size_t)n * sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "declaration arguments"); return 0; }
    for (uint32_t j = 0; j < n; ++j) xs[j] = part(k, values, j);
    LeanTerm out = open_prefix(k, body, xs, n);
    if (xs != stack) free(xs);
    if (n > 1 && out && !lean_put(k, &k->head_cache, key, out)) return 0;
    return out;
}

LeanTerm lean_beta(LeanKernel *k, LeanTerm a) {
    if (tag(k, a) != L_APP) return 0;
    if (tag(k, first(k, a)) == L_LAM) return lean_open(k, first(k, a), second(k, a));
    uint32_t n;
    LeanTerm fn = lean_spine(k, a, &n);
    return tag(k, fn) == L_LAM ? open_spines(k, fn, a, n, 0, 0) : 0;
}

LeanTerm lean_unfold(LeanKernel *k, LeanTerm a) {
    LeanTerm cached = tc_memo_get(&k->head_cache, a);
    if (cached) return cached;
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_DEF) return 0;
    LeanTerm body = lean_instantiate(k, d->value, d->params, second(k, h));
    body = open_spines(k, body, a, n, 0, 0);
    if (body) lean_put(k, &k->head_cache, a, body);
    return body;
}

/* The declared telescope is a sequence of products. A fresh opening
 * distinguishes a genuine dependency from a change of binder depth. */
LeanTerm lean_specialize(LeanKernel *k, LeanTerm product, LeanTerm value, bool *dependent) {
    if (tag(k, product) != L_PI || !value) return 0;
    LeanTerm next = lean_open(k, product, value);
    if (dependent) *dependent = next != lean_open(k, product, local_name(k, 0));
    return next;
}

/* A proposition that holds data, such as Exists, does not give it away.
 * Where no declaration settles it, only proofs can be projected out of
 * what may be a proposition. */
bool lean_gives_proofs_only(LeanKernel *k, LeanTerm level) {
    return !k->version->declares_features && !lean_level_nonzero(k, level);
}

/* Can every field of a record be projected? */
bool lean_projectable(LeanKernel *k, const LeanDecl *family, const LeanDecl *ctor, LeanTerm levels) {
    if (k->version->declares_features) return family->features & LEAN_PROJECTIONS;
    if (lean_level_nonzero(k, lean_instantiate(k, family->level, family->params, levels))) return true;
    for (uint32_t i = 0; i < ctor->fields; ++i) {
        LeanTerm level = lean_instantiate(k, part(k, ctor->field_levels, i), ctor->params, levels);
        if (!lean_level_eq(k, level, k->zero)) return false;
    }
    return true;
}

static const LeanDecl *single_ctor(LeanKernel *k, LeanTerm type, LeanTerm name,
                                   bool structure, LeanTerm *levels) {
    uint32_t n;
    LeanTerm h = lean_spine(k, type, &n);
    if (tag(k, h) != L_CONST || first(k, h) != name) return NULL;
    const LeanDecl *d = lean_find(k, name);
    if (!d || d->kind != LD_FAMILY || width(k, d->ctors) != 1 || n != d->num_params + d->indices ||
        !(d->features & (structure ? LEAN_ETA : LEAN_PROJECTIONS))) return NULL;
    *levels = second(k, h);
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    return ctor && ctor->kind == LD_CTOR && ctor->family == name &&
           width(k, *levels) == width(k, d->params) &&
           width(k, *levels) == width(k, ctor->params) &&
           (!structure || lean_projectable(k, d, ctor, *levels)) ? ctor : NULL;
}

LeanTerm lean_constructor_type(LeanKernel *k, LeanTerm type, LeanTerm name, uint32_t i) {
    LeanTerm levels;
    const LeanDecl *ctor = single_ctor(k, type, name, false, &levels);
    if (!ctor || i >= ctor->fields) return 0;
    return lean_instantiate(k, ctor->type, ctor->params, levels);
}

/* The domain that follows a number of binders, at values for them. Nothing
 * beyond it has to be opened. */
LeanTerm lean_domain_after(LeanKernel *k, LeanTerm t, const LeanTerm *xs, uint32_t n) {
    for (uint32_t j = 0; j < n && tag(k, t) == L_PI; ++j) t = body_of(k, t);
    return tag(k, t) == L_PI ? lean_term(k, tc_binder_instantiate(k->binder, domain(k, t), xs, n)) : 0;
}

/* The last field before i that anything after it mentions. */
uint32_t lean_last_mentioned(LeanKernel *k, const LeanDecl *ctor, uint32_t i) {
    while (i--)
        if (part(k, ctor->field_uses, i) != small(k, 0)) return i;
    return UINT32_MAX;
}

LeanTerm lean_field_type(LeanKernel *k, LeanTerm obj, LeanTerm type, LeanTerm name,
                         uint32_t i, uint32_t *dependency) {
    if (dependency) *dependency = UINT32_MAX;
    LeanTerm t = lean_constructor_type(k, type, name, i);
    if (!t) return 0;
    const LeanDecl *d = lean_find(k, name), *ctor = lean_find(k, part(k, d->ctors, 0));
    uint32_t params = d->num_params, n = params + i;
    LeanTerm stack[16], *xs = n <= 16 ? stack : malloc(n * sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "projections"); return 0; }
    for (uint32_t j = 0; j < params; ++j) xs[j] = lean_arg(k, type, params-j-1+d->indices);
    for (uint32_t j = 0; j < i; ++j) xs[params+j] = projection(k, name, j, obj);
    t = lean_domain_after(k, t, xs, n);
    if (xs != stack) free(xs);
    if (dependency) *dependency = lean_last_mentioned(k, ctor, i);
    return t;
}

static LeanTerm structure_eta(LeanKernel *k, LeanTerm a, LeanTerm type) {
    uint32_t n;
    LeanTerm h = lean_spine(k, type, &n);
    if (tag(k, h) != L_CONST) return 0;
    LeanTerm name = first(k, h), levels;
    const LeanDecl *ctor = single_ctor(k, type, name, true, &levels);
    if (!ctor) return 0;
    LeanTerm mk = constant(k, ctor->name, levels);
    for (uint32_t i = n; i; --i) mk = app(k, mk, lean_arg(k, type, i-1));
    for (uint32_t i = 0; i < ctor->fields; ++i) mk = app(k, mk, projection(k, name, i, a));
    return mk;
}

static LeanTerm constructor_form(LeanKernel *k, LeanTerm t) {
    LeanTag op = tag(k, t);
    return op == L_NAT || op == L_STRING || op == L_BYTES ? lean_natural_reduce(k, t, true) : t;
}

/* Given an application of an admitted recursor, the major premise's
 * constructor selects one equation. Reuse just the parameters, motives,
 * minor premises and fields specified by that equation. */
static LeanTerm iota(LeanKernel *k, const LeanDecl *rec, LeanTerm levels,
                     LeanTerm a, uint32_t arity, LeanTerm value) {
    uint32_t fixed = rec->num_params + rec->motives + rec->minors;
    if (arity != fixed + rec->indices + 1 || !lean_recursor_computes(k, rec)) return 0;
    uint32_t n;
    LeanTerm v = constructor_form(k, value), h = lean_spine(k, v, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanEquation *eq = lean_method(rec, first(k, h));
    if (!eq || n < eq->fields) return 0;
    LeanTerm rhs = lean_instantiate(k, eq->value, rec->params, levels);
    /* The parameters, motives and minors precede the indices and major. */
    for (uint32_t j = arity; j > fixed; --j) a = first(k, a);
    return open_spines(k, rhs, a, fixed, v, eq->fields);
}

/* The other side of a checked conversion that starts at a in this context. */
LeanTerm lean_converted(const LeanKernel *k, LeanProof proof, LeanTerm ctx, LeanTerm a) {
    const LeanStep *p = lean_step(k, proof);
    return p && p->context == ctx && p->why >= LE_REFL && p->a == a ? p->b : 0;
}

LeanTerm lean_reduct(LeanKernel *k, LeanJustification why, LeanTerm ctx, LeanTerm a,
                     LeanProof p, LeanProof q) {
    if (why == LE_STRUCT) {
        const LeanStep *type = lean_step(k, p);
        if (q || !type || type->why > LT_LITERAL || type->context != ctx || type->a != a) return 0;
        return structure_eta(k, a, type->b);
    }
    if (why == LE_LITERAL)
        return !p && !q ? lean_natural_reduce(k, a, true) : 0;
    if (why == LE_OFFSET) {
        if (q || !lean_is_addition(k, a)) return 0;
        LeanTerm rhs = constructor_form(k, lean_converted(k, p, ctx, second(k, a)));
        if (rhs == mono(k, k->nat_zero)) return second(k, first(k, a));
        LeanTerm s = mono(k, k->nat_succ);
        if (tag(k, rhs) == L_APP && first(k, rhs) == s)
            return app(k, s, app(k, first(k, a), second(k, rhs)));
        return 0;
    }
    if (why == LE_FIELD) {
        if (tag(k, a) != L_PROJ) return 0;
        const LeanDecl *family = lean_find(k, first(k, a));
        if (!family || family->kind != LD_FAMILY || !(family->features & LEAN_PROJECTIONS)) return 0;
        LeanTerm obj = lean_converted(k, p, ctx, third(k, a));
        if (k->version->has_byte_arrays && (tag(k, obj) == L_STRING || tag(k, obj) == L_BYTES)) {
            if (index_of(k, second(k, a))) return 0;
            if (tag(k, obj) == L_STRING) {
                LeanTerm from, to;
                if (family->name != k->string || !q || !lean_encoding_check(k, obj, &from, &to) ||
                    lean_converted(k, q, k->nil, from) != to) return 0;
            } else if (q || family->name != k->byte_array) return 0;
            return lean_literal_payload(k, obj);
        }
        if (q) return 0;
        LeanTerm v = constructor_form(k, obj);
        uint32_t n;
        LeanTerm h = lean_spine(k, v, &n);
        if (tag(k, h) != L_CONST) return 0;
        const LeanDecl *ctor = lean_find(k, first(k, h));
        uint32_t i = index_of(k, second(k, a));
        if (!ctor || ctor->kind != LD_CTOR || ctor->family != first(k, a) ||
            width(k, second(k, h)) != width(k, ctor->params) ||
            i >= ctor->fields || n != ctor->num_params + ctor->fields) return 0;
        return lean_arg(k, v, ctor->fields-i-1);
    }
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d) return 0;
    if (why == LE_COMPUTE) {
        if (n > 2 || (n >= 1) != !!p || (n == 2) != !!q) return 0;
        LeanTerm args = h;
        if (p) {
            LeanTerm x = lean_converted(k, p, ctx, lean_arg(k, a, n-1));
            if (!x) return 0;
            args = app(k, args, x);
        }
        if (q) {
            LeanTerm y = lean_converted(k, q, ctx, lean_arg(k, a, 0));
            if (!y) return 0;
            args = app(k, args, y);
        }
        return lean_natural_reduce(k, args, false);
    }
    LeanTerm value = lean_converted(k, p, ctx, lean_arg(k, a, 0));
    if (q || !value) return 0;
    if (why == LE_IOTA && d->kind == LD_REC)
        return iota(k, d, second(k, h), a, n, value);
    if (why == LE_QUOT && d->kind == LD_QUOT &&
        ((d->ordinal == 2 && n == 6) || (d->ordinal == 3 && n == 5))) {
        uint32_t argc;
        LeanTerm ctor = lean_spine(k, value, &argc);
        if (argc == 3 && tag(k, ctor) == L_CONST && first(k, ctor) == k->quot[1])
            return app(k, lean_arg(k, a, n-4), second(k, value));
    }
    return 0;
}
