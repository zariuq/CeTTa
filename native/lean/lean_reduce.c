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

LeanTerm lean_theorem_body(LeanKernel *k, LeanTerm a) {
    if (!k->version->reveals_theorems) return 0;
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_THM || width(k, d->params) != width(k, second(k, h))) return 0;
    LeanTerm value = d->value;
    if (!value && d->stored) {
        value = tc_stored_term(k->terms, d->stored);
        if (!value) {
            lean_fail(k, LEAN_RESOURCE, "stored theorem body");
            return 0;
        }
    }
    if (!value) {
        lean_fail(k, LEAN_DECLINE, "released theorem body");
        return 0;
    }
    LeanTerm body = lean_instantiate(k, value, d->params, second(k, h));
    return open_spines(k, body, a, n, 0, 0);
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
    return p && lean_step_in_ctx(k, p, ctx) && p->why >= LE_REFL && p->a == a ? p->b : 0;
}

LeanTerm lean_reduct(LeanKernel *k, LeanJustification why, LeanTerm ctx, LeanTerm a,
                     LeanProof p, LeanProof q) {
    if (why == LE_STRUCT) {
        const LeanStep *type = lean_step(k, p);
        if (q || !type || type->why > LT_LITERAL || !lean_step_in_ctx(k, type, ctx) || type->a != a) return 0;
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

/* A suspended argument carries its original scope. A field request
 * is a frame on the same pending spine. Ordinary definitions, beta,
 * local lets and licensed record projections have transitions here.
 * Recursors, arithmetic and theorem exposure keep their own rules. */
enum { LM_SCOPE = 64, LM_STACK = 64, LM_TURNS = 128 };
_Static_assert(LM_SCOPE <= 64 && LM_STACK <= 64, "pending slots fit in one word");
static bool selectable(LeanKernel *k, LeanTerm projection, const LeanDecl *ctor,
                       LeanTerm head, uint32_t n, unsigned *index) {
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != first(k, projection) ||
        n != ctor->num_params + ctor->fields ||
        width(k, second(k, head)) != width(k, ctor->params)) return false;
    const LeanDecl *family = lean_find(k, ctor->family);
    if (!family || family->kind != LD_FAMILY || !(family->features & LEAN_PROJECTIONS))
        return false;
    unsigned i = index_of(k, second(k, projection));
    if (i >= ctor->fields) return false;
    *index = ctor->num_params + i;
    return true;
}

/* Reconstruct a single ordinary contraction and the congruence steps
 * between its position and the root. The full spine and every sibling
 * are read from concrete terms. No suspended environment participates. */
static LeanProof elementary(LeanKernel *k, LeanTerm g, LeanTerm a, unsigned depth) {
    if (!depth || !lean_tick(k)) return 0;
    LeanTerm b;
    LeanProof p;
    switch (tag(k, a)) {
    case L_CONST: {
        const LeanDecl *d = lean_find(k, first(k, a));
        if (!d || d->kind != LD_DEF || d->arithmetic || d->lookup.arity) return 0;
        b = lean_unfold(k, a);
        return b ? lean_issue(k, (LeanStep){LE_DELTA,0,g,a,b,{0}}) : 0;
    }
    case L_APP: {
        LeanTerm f = first(k, a), x = second(k, a);
        if (tag(k, f) == L_LAM) {
            b = lean_open(k, f, x);
            return b ? lean_issue(k, (LeanStep){LE_BETA,0,g,a,b,{0}}) : 0;
        }
        uint32_t arity;
        LeanTerm rh = lean_spine(k, a, &arity);
        if (tag(k, rh) == L_CONST) {
            const LeanDecl *rd = lean_find(k, first(k, rh));
            if (rd && rd->kind == LD_REC &&
                arity == rd->num_params + rd->motives + rd->minors + rd->indices + 1u &&
                lean_recursor_computes(k, rd)) {
                LeanProof mp = lean_refl(k, g, x);
                b = mp ? lean_reduct(k, LE_IOTA, g, a, mp, 0) : 0;
                if (b && b != a) return lean_issue(k, (LeanStep){LE_IOTA,0,g,a,b,{mp}});
                return 0;
            }
            if (rd && rd->kind == LD_QUOT &&
                ((rd->ordinal == 2 && arity == 6) || (rd->ordinal == 3 && arity == 5))) {
                LeanProof mp = lean_refl(k, g, x);
                b = mp ? lean_reduct(k, LE_QUOT, g, a, mp, 0) : 0;
                if (b && b != a) return lean_issue(k, (LeanStep){LE_QUOT,0,g,a,b,{mp}});
                return 0;
            }
        }
        p = elementary(k, g, f, depth-1);
        if (!p) return 0;
        b = app(k, result(k, p), x);
        LeanProof q = lean_refl(k, g, x);
        return q && b ? lean_issue(k, (LeanStep){LE_APP,0,g,a,b,{p,q}}) : 0;
    }
    case L_LET:
        b = lean_open(k, a, second(k, a));
        return b ? lean_issue(k, (LeanStep){LE_ZETA,0,g,a,b,{0}}) : 0;
    case L_PROJ: {
        LeanTerm obj = third(k, a);
        const LeanDecl *d = lean_root_decl(k, obj);
        if (d && d->kind == LD_CTOR) {
            p = lean_refl(k, g, obj);
            b = p ? lean_reduct(k, LE_FIELD, g, a, p, 0) : 0;
            return b ? lean_issue(k, (LeanStep){LE_FIELD,0,g,a,b,{p}}) : 0;
        }
        p = elementary(k, g, obj, depth-1);
        if (!p) return 0;
        b = LEAN_NODE(k, L_PROJ, first(k, a), second(k, a), result(k, p));
        return b ? lean_issue(k, (LeanStep){LE_PROJ,0,g,a,b,{p}}) : 0;
    }
    default: return 0;
    }
}

bool lean_ordinary_path(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    LeanGraph previous = k->graph;
    uint64_t proofs = k->proofs;
    k->graph = (LeanGraph){0};
    LeanProof path = 0;
    LeanTerm term = a;
    for (unsigned i = 0; term != b && i < LM_TURNS; ++i) {
        LeanProof next = elementary(k, g, term, LM_STACK + 1);
        if (!next || result(k, next) == term) break;
        path = path ? lean_trans(k, path, next) : next;
        if (!path) break;
        term = result(k, path);
    }
    bool ok = path && (lean_step(k, path)->directions & LE_FORWARD) &&
              lean_converted(k, path, g, a) == b && !k->status;
    lean_graph_free(&k->graph);
    k->graph = previous;
    k->proofs = proofs;
    return ok;
}

LeanTerm lean_suspended_head(LeanKernel *k, LeanTerm start, bool full) {
    TcDelayedBinding env[LM_SCOPE];
    TcDelayedTerm stack[LM_STACK+1];
    unsigned cells = 0, pending = 0, scope = 0, steps = 0;
    uint64_t fields = 0;
    LeanTerm code = start;
    for (unsigned turns = 0; turns < LM_TURNS && !k->status; ++turns) {
        switch (tag(k, code)) {
        case L_APP:
            if (pending == LM_STACK) return 0;
            stack[pending++] = (TcDelayedTerm){second(k, code), scope};
            code = first(k, code);
            continue;
        case L_PROJ:
            if (pending == LM_STACK) return 0;
            fields |= UINT64_C(1) << pending;
            stack[pending++] = (TcDelayedTerm){code, 0};
            code = third(k, code);
            continue;
        case L_LAM:
            if (!pending || ((fields >> (pending-1)) & 1)) goto finish;
            if (cells == LM_SCOPE) return 0;
            env[cells++] = (TcDelayedBinding){stack[--pending], scope};
            scope = cells;
            code = body_of(k, code);
            break;
        case L_LET:
            if (cells == LM_SCOPE) return 0;
            env[cells++] = (TcDelayedBinding){{second(k, code),scope}, scope};
            scope = cells;
            code = body_of(k, code);
            break;
        case L_VAR: {
            unsigned i = scope, index = index_of(k, first(k, code));
            while (i && index) { i = env[i-1].outer; --index; }
            if (!i) goto finish;
            code = env[i-1].argument.code;
            scope = env[i-1].argument.scope;
            continue;
        }
        case L_CONST: {
            const LeanDecl *d = lean_find(k, first(k, code));
            if (!d) goto finish;
            if (d->kind == LD_CTOR && fields) {
                unsigned at = 63u - (unsigned)__builtin_clzll(fields), index;
                if (!selectable(k, stack[at].code, d, code, pending-1-at, &index))
                    goto finish;
                TcDelayedTerm selected = stack[pending-1-index];
                pending = at;
                fields ^= UINT64_C(1) << at;
                code = selected.code;
                scope = selected.scope;
                break;
            }
            if (d->kind == LD_REC && lean_recursor_computes(k, d)) {
                unsigned base = fields ? (64u - (unsigned)__builtin_clzll(fields)) : 0u;
                uint32_t fixed = d->num_params + d->motives + d->minors;
                uint32_t arity = fixed + d->indices + 1u;
                if (pending >= base + arity) {
                    /* Resolve major premise through env variables ONLY (strictly matches 1-step LE_IOTA!). */
                    TcDelayedTerm maj = stack[pending - arity];
                    TcDelayedTerm cargs[LM_STACK];
                    unsigned cn = 0;
                    LeanTerm mc = maj.code;
                    unsigned ms = maj.scope;
                    for (;;) {
                        LeanTag mt = tag(k, mc);
                        if (mt == L_APP) {
                            if (cn == LM_STACK) { mc = 0; break; }
                            cargs[cn++] = (TcDelayedTerm){second(k, mc), ms};
                            mc = first(k, mc);
                        } else if (mt == L_VAR) {
                            unsigned vi = ms, vx = index_of(k, first(k, mc));
                            while (vi && vx) { vi = env[vi - 1].outer; --vx; }
                            if (!vi) break;
                            mc = env[vi - 1].argument.code;
                            ms = env[vi - 1].argument.scope;
                        } else break;
                    }
                    if (mc && tag(k, mc) == L_NAT && cn == 0) {
                        LeanTerm cf = lean_natural_reduce(k, mc, true);
                        if (cf) {
                            mc = cf;
                            while (tag(k, mc) == L_APP) {
                                if (cn == LM_STACK) { mc = 0; break; }
                                cargs[cn++] = (TcDelayedTerm){second(k, mc), 0};
                                mc = first(k, mc);
                            }
                        }
                    }
                    if (mc && tag(k, mc) == L_CONST &&
                        width(k, second(k, code)) == width(k, d->params)) {
                        const LeanEquation *eq = lean_method(d, first(k, mc));
                        if (eq && cn >= eq->fields) {
                            unsigned new_pending = pending - arity + fixed + eq->fields;
                            if (new_pending <= LM_STACK) {
                                LeanTerm rhs = lean_instantiate(k, eq->value, d->params, second(k, code));
                                if (!rhs) return 0;
                                uint32_t take = 0, limit = fixed + eq->fields;
                                LeanTerm body = rhs;
                                while (take < limit && tag(k, body) == L_LAM) {
                                    body = body_of(k, body);
                                    ++take;
                                }
                                if (cells + take <= LM_SCOPE) {
                                    unsigned dst = pending - arity;
                                    unsigned fixed_src = pending - fixed;
                                    unsigned fixed_dst = dst + eq->fields;
                                    if (fixed_dst > fixed_src) {
                                        for (unsigned jj = fixed; jj--; )
                                            stack[fixed_dst + jj] = stack[fixed_src + jj];
                                    } else if (fixed_dst < fixed_src) {
                                        for (unsigned jj = 0; jj < fixed; ++jj)
                                            stack[fixed_dst + jj] = stack[fixed_src + jj];
                                    }
                                    for (unsigned jj = 0; jj < eq->fields; ++jj)
                                        stack[dst + jj] = cargs[jj];
                                    pending = new_pending;
                                    scope = 0;
                                    for (uint32_t jj = 0; jj < take; ++jj) {
                                        env[cells++] = (TcDelayedBinding){stack[--pending], scope};
                                        scope = cells;
                                    }
                                    code = body;
                                    break;
                                }
                            }
                        }
                    }
                }
                goto finish;
            }
            if (d->kind == LD_QUOT && (d->ordinal == 2 || d->ordinal == 3)) {
                unsigned base = fields ? (64u - (unsigned)__builtin_clzll(fields)) : 0u;
                unsigned arity = d->ordinal == 2 ? 6u : 5u;
                if (pending >= base + arity) {
                    TcDelayedTerm maj = stack[pending - arity];
                    TcDelayedTerm cargs[4];
                    unsigned cn = 0;
                    LeanTerm mc = maj.code;
                    unsigned ms = maj.scope;
                    for (;;) {
                        LeanTag mt = tag(k, mc);
                        if (mt == L_APP) {
                            if (cn == 4) { mc = 0; break; }
                            cargs[cn++] = (TcDelayedTerm){second(k, mc), ms};
                            mc = first(k, mc);
                        } else if (mt == L_VAR) {
                            unsigned vi = ms, vx = index_of(k, first(k, mc));
                            while (vi && vx) { vi = env[vi - 1].outer; --vx; }
                            if (!vi) break;
                            mc = env[vi - 1].argument.code;
                            ms = env[vi - 1].argument.scope;
                        } else break;
                    }
                    if (mc && cn == 3 && tag(k, mc) == L_CONST && first(k, mc) == k->quot[1]) {
                        /* Quot.lift/ind(a0, a1, a2, f, ..., Quot.mk _ _ val) -> f val.
                         * f is at index 3 from top = stack[pending - 4]; val is cargs[0]. */
                        TcDelayedTerm fn = stack[pending - 4];
                        pending = pending - arity;
                        stack[pending++] = cargs[0];
                        code = fn.code;
                        scope = fn.scope;
                        break;
                    }
                }
                goto finish;
            }
            if (!full && steps && !fields && d->height != LEAN_ABBREVIATION) goto finish;
            if (d->kind != LD_DEF || !d->value || d->arithmetic || d->lookup.arity)
                goto finish;
            code = lean_instantiate(k, d->value, d->params, second(k, code));
            if (!code) return 0;
            scope = 0;
            break;
        }
        default: goto finish;
        }
        ++steps;
        if (!lean_tick(k)) return 0;
    }
finish:
    if (steps < 2 || k->status) return 0;
    LeanTerm term;
    LeanTerm values[LM_STACK+1];
    if (!cells) {
        term = code;
        while (term && pending) {
            LeanTerm item = stack[--pending].code;
            if ((fields >> pending) & 1)
                term = LEAN_NODE(k, L_PROJ, first(k, item), second(k, item), term);
            else term = app(k, term, item);
        }
        return term != start ? term : 0;
    }
    stack[pending] = (TcDelayedTerm){code, scope};
    if (!tc_binder_delayed(k->binder, env, cells, stack, values, pending+1)) return 0;
    term = values[pending];
    while (term && pending) {
        LeanTerm item = values[--pending];
        if ((fields >> pending) & 1)
            term = LEAN_NODE(k, L_PROJ, first(k, item), second(k, item), term);
        else term = app(k, term, item);
    }
    return term != start ? term : 0;
}
