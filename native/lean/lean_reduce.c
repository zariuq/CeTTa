/* Local computation justified by the admitted environment. No reduction
 * below is allowed to run proof search or consult the input's proposed
 * equations directly. */
#include "lean_kernel.h"

/* A declaration is closed over its universe arguments. Open the longest
 * available lambda prefix in one simultaneous substitution, so unused
 * arguments never enter the body. */
LeanTerm lean_unfold(LeanKernel *k, LeanTerm a) {
    LeanTerm cached = tc_memo_get(&k->head_cache, a);
    if (cached) return cached;
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_DEF) return 0;
    LeanTerm body = lean_instantiate(k, d->value, d->params, second(k, h));
    if (!body) return 0;
    uint32_t take = 0;
    while (take < n && tag(k, body) == L_LAM) {
        body = body_of(k, body);
        ++take;
    }
    TcBinderImage local[16];
    TcBinderImage *args = n <= 16 ? local : malloc(n*sizeof(*args));
    if (!args) { lean_fail(k, LEAN_RESOURCE, "unfolding arguments"); return 0; }
    LeanTerm rest = a;
    for (uint32_t i = n; i; --i) {
        args[i-1] = (TcBinderImage){i <= take ? take-i : 0, second(k, rest)};
        rest = first(k, rest);
    }
    if (take == 1) body = lean_term(k, tc_binder_substitute(k->binder, body, args[0].value));
    else if (take && tc_binder_substitute_scope(k->binder, body, args, take, &body) != TC_DECIDED_ADMITTED) {
        lean_fail(k, LEAN_RESOURCE, "unfolding scope");
        body = 0;
    }
    for (uint32_t i = take; body && i < n; ++i) body = app(k, body, args[i].value);
    if (args != local) free(args);
    if (body) lean_put(k, &k->head_cache, a, body);
    return body;
}

static LeanTerm instantiate_telescope(LeanKernel *k, const LeanDecl *d, LeanTerm levels,
                                      LeanTerm type, uint32_t parameters, uint32_t indices) {
    LeanTerm t = lean_instantiate(k, d->type, d->params, levels);
    for (uint32_t i = parameters; i; --i) {
        if (tag(k, t) != L_PI) return 0;
        t = lean_open(k, t, lean_arg(k, type, i-1+indices));
    }
    return t;
}

static const LeanDecl *single_ctor(LeanKernel *k, LeanTerm type, LeanTerm name,
                                   bool structure, LeanTerm *levels) {
    uint32_t n;
    LeanTerm h = lean_spine(k, type, &n);
    if (tag(k, h) != L_CONST || first(k, h) != name) return NULL;
    const LeanDecl *d = lean_find(k, name);
    if (!d || d->kind != LD_FAMILY || width(k, d->ctors) != 1 ||
        n != d->num_params + d->indices || (structure && (d->recursive || d->indices))) return NULL;
    *levels = second(k, h);
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    return ctor && ctor->kind == LD_CTOR && ctor->family == name ? ctor : NULL;
}

LeanTerm lean_field_type(LeanKernel *k, LeanTerm obj, LeanTerm type, LeanTerm name,
                         uint32_t i, uint32_t *dependency) {
    if (dependency) *dependency = UINT32_MAX;
    LeanTerm levels;
    const LeanDecl *ctor = single_ctor(k, type, name, false, &levels);
    if (!ctor || i >= ctor->fields) return 0;
    const LeanDecl *d = lean_find(k, name);
    LeanTerm t = instantiate_telescope(k, ctor, levels, type, d->num_params, d->indices);
    for (uint32_t j = 0; j < i; ++j) {
        if (tag(k, t) != L_PI) return 0;
        LeanTerm next = lean_open(k, t, projection(k, name, j, obj));
        /* If a later field mentions this one, a projection from a
         * possibly proof-valued family must justify this field too.
         * A fresh opening distinguishes a dependency from a shift. */
        if (dependency && next != lean_open(k, t, local_name(k, 0))) *dependency = j;
        t = next;
    }
    return tag(k, t) == L_PI ? domain(k, t) : 0;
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
    return tag(k, t) == L_NAT || tag(k, t) == L_STRING ? lean_natural_reduce(k, t, true) : t;
}

/* Given an application of an admitted recursor, the major premise's
 * constructor selects one equation. Reuse just the parameters, motives,
 * minor premises and fields specified by that equation. */
static LeanTerm iota(LeanKernel *k, const LeanDecl *rec, LeanTerm levels,
                     LeanTerm a, uint32_t arity, LeanTerm value) {
    uint32_t fixed = rec->num_params + rec->motives + rec->minors;
    if (arity != fixed + rec->indices + 1) return 0;
    uint32_t n;
    LeanTerm v = constructor_form(k, value), h = lean_spine(k, v, &n);
    if (tag(k, h) != L_CONST) return 0;
    for (uint32_t i = 0; i < rec->rule_count; ++i) {
        const LeanEquation *eq = &rec->rules[i];
        if (eq->constructor != first(k, h) || n < eq->fields) continue;
        LeanTerm rhs = lean_instantiate(k, eq->value, rec->params, levels);
        if (!rhs) return 0;
        for (uint32_t j = 0; j < fixed; ++j) {
            LeanTerm arg = lean_arg(k, a, arity-j-1);
            rhs = tag(k, rhs) == L_LAM ? lean_open(k, rhs, arg) : app(k, rhs, arg);
        }
        for (uint32_t j = eq->fields; j; --j) {
            LeanTerm arg = lean_arg(k, v, j-1);
            rhs = tag(k, rhs) == L_LAM ? lean_open(k, rhs, arg) : app(k, rhs, arg);
        }
        return rhs;
    }
    return 0;
}

static LeanTerm converted(const LeanKernel *k, LeanProof proof, LeanTerm ctx, LeanTerm a) {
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
        LeanTerm rhs = constructor_form(k, converted(k, p, ctx, second(k, a)));
        if (rhs == mono(k, k->nat_zero)) return second(k, first(k, a));
        LeanTerm s = mono(k, k->nat_succ);
        if (tag(k, rhs) == L_APP && first(k, rhs) == s)
            return app(k, s, app(k, first(k, a), second(k, rhs)));
        return 0;
    }
    if (why == LE_FIELD) {
        if (q || tag(k, a) != L_PROJ) return 0;
        LeanTerm v = constructor_form(k, converted(k, p, ctx, third(k, a)));
        uint32_t n;
        LeanTerm h = lean_spine(k, v, &n);
        if (tag(k, h) != L_CONST) return 0;
        const LeanDecl *ctor = lean_find(k, first(k, h));
        uint32_t i = index_of(k, second(k, a));
        if (!ctor || ctor->kind != LD_CTOR || ctor->family != first(k, a) ||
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
            LeanTerm x = converted(k, p, ctx, lean_arg(k, a, n-1));
            if (!x) return 0;
            args = app(k, args, x);
        }
        if (q) {
            LeanTerm y = converted(k, q, ctx, lean_arg(k, a, 0));
            if (!y) return 0;
            args = app(k, args, y);
        }
        return lean_natural_reduce(k, args, false);
    }
    LeanTerm value = converted(k, p, ctx, lean_arg(k, a, 0));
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
