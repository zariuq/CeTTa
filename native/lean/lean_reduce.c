/* Local computation justified by the admitted environment. No reduction
 * below is allowed to run proof search or consult the input's proposed
 * equations directly. */
#include "lean_kernel.h"
#include "lean_places.h"

/* Lambda binders are consecutive only in the original function. A new
 * lambda exposed by substitution starts a separate reduction. */
static LeanTerm open_prefix(LeanKernel *k, LeanTerm body, const LeanTerm *xs, uint32_t count,
                            const LeanHeadPlan *plan) {
    uint32_t take;
    if (plan && plan->body == body && plan->take <= count) {
        take = plan->take;
        body = plan->tail;
    } else take = lean_lambda_prefix(k, body, count, &body);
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
                            LeanTerm suffix, uint32_t m, const LeanHeadPlan *plan) {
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
    LeanTerm out = open_prefix(k, body, xs, n+m, plan);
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
    LeanTerm out = open_prefix(k, body, xs, n, NULL);
    if (xs != stack) free(xs);
    if (n > 1 && out && !lean_put(k, &k->head_cache, key, out)) return 0;
    return out;
}

LeanTerm lean_beta(LeanKernel *k, LeanTerm a) {
    if (tag(k, a) != L_APP) return 0;
    if (tag(k, first(k, a)) == L_LAM) return lean_open(k, first(k, a), second(k, a));
    uint32_t n;
    LeanTerm fn = lean_spine(k, a, &n);
    return tag(k, fn) == L_LAM ? open_spines(k, fn, a, n, 0, 0, NULL) : 0;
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
    return open_spines(k, body, a, n, 0, 0, NULL);
}

LeanTerm lean_unfold(LeanKernel *k, LeanTerm a) {
    LeanTerm cached = tc_memo_get(&k->head_cache, a);
    if (cached) return cached;
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) != L_CONST) return 0;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d || d->kind != LD_DEF) return 0;
    LeanTerm body;
    const LeanHeadPlan *plan = head_plan(k, d->value, d->params, second(k, h), &body);
    body = open_spines(k, body, a, n, 0, 0, plan);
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

/* The parameter vector is already present in the family application.
 * An earlier projection is a term in the caller's context. Construct
 * it on demand when the whole row does not fit the local vector. */
typedef struct {
    LeanKernel *kernel;
    const LeanTerm *parameters;
    uint32_t count;
    LeanTerm family, object;
} FieldArguments;

static TcTerm field_argument(const void *view, uint32_t position) {
    const FieldArguments *row = view;
    if (position < row->count) return row->parameters[position];
    return projection(row->kernel, row->family, position - row->count, row->object);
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
    uint32_t params = d->num_params;
    if (params > UINT32_MAX - i || params > UINT32_MAX - d->indices ||
        (params && SIZE_MAX / params < sizeof(LeanTerm))) {
        lean_fail(k, LEAN_RESOURCE, "projection arity");
        return 0;
    }
    enum { LOCAL = 16 };
    LeanTerm stack[LOCAL], *xs = params <= LOCAL ? stack : malloc(params * sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "projections"); return 0; }
    /* A missing parameter cannot be ignored even for a constant
     * field type. Walk the application once in reverse order. */
    bool valid = !i || (obj && obj < tc_total_nodes(k->terms) &&
                        tc_node_fast(k->terms, obj)->kind != TC_RECYCLED_NODE);
    if (params) {
        for (uint32_t j = params + d->indices; j;) {
            TcLeadingItems edge = tc_leading_items(k->terms, type);
            valid &= edge.label == k->tags[L_APP];
            if (--j < params) {
                xs[j] = edge.second;
                valid &= edge.second != 0;
            }
            type = edge.first;
        }
    }
    uint32_t n = params + i;
    for (uint32_t j = 0; j < n && tag(k, t) == L_PI; ++j) t = first(k, second(k, t));
    if (tag(k, t) != L_PI) t = 0;
    else if (!valid) t = lean_term(k, 0);
    else {
        FieldArguments row = {k, xs, params, name, obj};
        if (n <= LOCAL) {
            for (uint32_t j = params; j < n; ++j) xs[j] = field_argument(&row, j);
            t = lean_term(k, tc_binder_instantiate(k->binder, domain(k, t), xs, n));
        } else t = lean_term(k, tc_binder_readback_projection(k->binder, domain(k, t), n,
                                                              field_argument, &row));
    }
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
    LeanTerm rhs;
    const LeanHeadPlan *plan = head_plan(k, eq->value, rec->params, levels, &rhs);
    /* The parameters, motives and minors precede the indices and major. */
    for (uint32_t j = arity; j > fixed; --j) a = first(k, a);
    return open_spines(k, rhs, a, fixed, v, eq->fields, plan);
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
 * saves one position on that spine. Admitted recursors and quotient
 * eliminators select a method only at a visible constructor. */
enum { LM_SCOPE = LEAN_DELAYED_LIMIT, LM_STACK = LEAN_DELAYED_LIMIT, LM_TURNS = LEAN_DELAYED_TURNS };
_Static_assert(LM_SCOPE <= 64, "delayed binding support fits in one word");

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
                if (b && b != a) return lean_issue(k, (LeanStep){LE_IOTA, 0, g, a, b,{mp}});
                /* A strict demand may have advanced the major before
                 * selecting the equation. Replay one ordinary step of
                 * that argument, preserving the entire function. */
                unsigned need;
                if (lean_strict_recursor(k, rd, rh, arity, &need) && arity == need) {
                    LeanProof next = elementary(k, g, x, depth-1);
                    if (!next) return 0;
                    LeanProof fn = lean_refl(k, g, f);
                    b = app(k,f,result(k,next));
                    return fn && b ? lean_issue(k,(LeanStep){LE_APP,0,g,a,b,{fn,next}}) : 0;
                }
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
    /* The second half is borrowed by the constructor of a major
     * premise. No branch copies the previous application spine. */
    CettaMamPlace stack[2 * LM_STACK];
    CettaMamPlaceDemand fields[LM_STACK];
    CettaMamPlaceHead h = {{start, 0}, stack, 0, 0, LM_STACK, L_NONE};
    unsigned cells = 0, depth = 0, steps = 0;
    for (unsigned turns = 0; turns < LM_TURNS && !k->status; ++turns) {
        LeanTerm code = h.term.syntax;
        unsigned scope = h.term.context;
        switch (tag(k, code)) {
        case L_APP:
            if (tc_length_fast(k->terms, code) != 3 ||
                !cetta_mam_place_head_push(&h,
                    (CettaMamPlace){tc_item_fast(k->terms, code, 1),scope},
                    (CettaMamPlace){tc_item_fast(k->terms, code, 2), scope})) return 0;
            continue;
        case L_PROJ:
            if (h.count == h.room) return 0;
            fields[depth++] = (CettaMamPlaceDemand){h.term, h.base, h.count, L_PROJ};
            h.base = h.count;
            --h.room;
            h.term = (CettaMamPlace){third(k, code), scope};
            continue;
        case L_LAM:
            if (h.count == h.base) goto finish;
            if (cells == LM_SCOPE) return 0;
            env[cells++] = (TcDelayedBinding){delayed_term(h.args[--h.count]), scope};
            h.term = (CettaMamPlace){first(k,second(k,code)), cells};
            break;
        case L_LET:
            if (cells == LM_SCOPE) return 0;
            env[cells++] = (TcDelayedBinding){{second(k, code),scope}, scope};
            h.term = (CettaMamPlace){first(k, third(k, code)), cells};
            break;
        case L_VAR: {
            unsigned i = scope, index = demand_index(k, code);
            while (i && index) { i = env[i-1].outer; --index; }
            if (!i) goto finish;
            h.term = demand_place(env[i-1].argument);
            continue;
        }
        case L_CONST: {
            const LeanDecl *d = lean_find(k, first(k, code));
            if (!d) goto finish;
            if (d->kind == LD_CTOR && depth) {
                CettaMamPlaceDemand parent = fields[depth-1];
                unsigned index;
                if (!lean_selectable_field(k, parent.op.syntax, d, code, h.count-h.base, &index) ||
                    !cetta_mam_place_head_select(&h,parent,index)) goto finish;
                --depth;
                ++h.room;
                break;
            }
            if (d->kind == LD_REC && lean_recursor_computes(k, d)) {
                uint32_t fixed = d->num_params + d->motives + d->minors;
                uint32_t arity = fixed + d->indices + 1u;
                CettaMamPlace major;
                if (!arity || !cetta_mam_place_head_arg(&h, arity-1, &major)) goto finish;
                CettaMamPlaceHead arg = {major, stack, h.count, h.count, h.count+LM_STACK, L_NONE};
                if (!demand_spine(k, env, &arg)) goto finish;
                unsigned next_cells = cells, advanced = 0;
                /* The major can select a field of an explicitly built
                 * record. Demand only that field under its saved scope.
                 * The caller still checks the admitted recursor equation. */
                if (arg.label == L_PROJ && full && h.count+depth <= 16 &&
                    !k->checking_equations && !k->trace) {
                    unsigned need;
                    if (lean_strict_recursor(k, d, code, h.count-h.base, &need) && need == arity) {
                        unsigned allowed = LM_TURNS - 1 - turns;
                        if (allowed > 1 && !demand_return(k, d, arity)) allowed = 1;
                        LeanDemand s = {k, env, cells, allowed};
                        arg.room = h.count + 32;
                        bool moved = false;
                        if (!demand_head_run(&s, &arg, &moved) || !moved) goto finish;
                        /* Work is already charged. These extra bindings
                         * and contractions belong to the result only if
                         * the pending recursor actually consumes them. */
                        next_cells = s.cells;
                        advanced = allowed - s.left;
                    }
                }
                if (arg.label == L_NAT && arg.count == arg.base) {
                    LeanTerm ctor = lean_natural_reduce(k, arg.term.syntax, true);
                    if (!ctor) goto finish;
                    arg.term = (CettaMamPlace){ctor, 0};
                    if (!demand_spine(k, env, &arg)) goto finish;
                }
                if (arg.label != L_CONST || width(k, second(k, code)) != width(k, d->params))
                    goto finish;
                const LeanEquation *eq = lean_method(d, first(k, arg.term.syntax));
                if (!eq || eq->fields > arg.count - arg.base ||
                    (uint64_t)h.count - arity + fixed + eq->fields > h.room) goto finish;
                if (advanced) {
                    const LeanDecl *ctor = lean_find(k, first(k, arg.term.syntax));
                    if (!demand_constructor(k, d, code, h.count, &arg, ctor) ||
                        ctor->fields != eq->fields) goto finish;
                }
                LeanTerm rhs;
                const LeanHeadPlan *plan = head_plan(k, eq->value, d->params, second(k, code), &rhs);
                if (!rhs) return 0;
                if (plan && plan->take > fixed + eq->fields) plan = NULL;
                LeanTerm body = plan ? plan->tail : 0;
                uint32_t take = plan ? plan->take : lean_lambda_prefix(k, rhs, fixed + eq->fields, &body);
                if (next_cells + (plan ? plan->captures : take) > LM_SCOPE) goto finish;
                CettaMamPlaceDemand parent = {h.term, h.base, h.count, L_CONST};
                if (!cetta_mam_place_head_replace(&arg, parent, arity, fixed, eq->fields,
                                                  (CettaMamPlace){rhs, 0})) goto finish;
                cells = next_cells;
                turns += advanced;
                steps += advanced;
                h.count = arg.count;
                if (forward_head(k, plan, false, &h, fields, env, &depth, &cells, &turns, &steps)) break;
                if (k->status || cells + take > LM_SCOPE) return 0;
                scope = 0;
                for (uint32_t j = 0; j < take; ++j) {
                    env[cells++] = (TcDelayedBinding){delayed_term(h.args[--h.count]), scope};
                    scope = cells;
                }
                h.term = (CettaMamPlace){body,scope};
                break;
            }
            if (d->kind == LD_QUOT && (d->ordinal == 2 || d->ordinal == 3)) {
                unsigned arity = d->ordinal == 2 ? 6u : 5u;
                CettaMamPlace major;
                if (!cetta_mam_place_head_arg(&h, arity-1, &major)) goto finish;
                CettaMamPlaceHead arg = {major, stack, h.count, h.count, h.count+4, L_NONE};
                if (!demand_spine(k, env, &arg) || arg.count != arg.base+3 || arg.label != L_CONST ||
                    first(k, arg.term.syntax) != k->quot[1]) goto finish;
                /* Quot.lift/ind a r b f ... (Quot.mk _ _ x) reduces to f x. */
                h.term = stack[h.count-4];
                h.count -= arity;
                stack[h.count++] = stack[arg.base];
                break;
            }
            if (!full && steps && !depth && d->height != LEAN_ABBREVIATION) goto finish;
            if (d->kind != LD_DEF || !d->value || d->arithmetic || d->lookup.arity)
                goto finish;
            LeanTerm body;
            const LeanHeadPlan *plan = head_plan(k, d->value, d->params, second(k, code), &body);
            if (!body) return 0;
            if (forward_head(k, plan, true, &h, fields, env, &depth, &cells, &turns, &steps))
                break;
            if (k->status) return 0;
            /* Consume the visible lambda prefix against its own pending
             * arguments. A projection's saved spine remains untouched. */
            scope = 0;
            while (turns + 1 < LM_TURNS && h.count > h.base && tag(k, body) == L_LAM) {
                if (cells == LM_SCOPE || !lean_tick(k)) return 0;
                env[cells++] = (TcDelayedBinding){delayed_term(h.args[--h.count]), scope};
                scope = cells;
                body = first(k, second(k, body));
                ++turns;
                ++steps;
            }
            h.term = (CettaMamPlace){body,scope};
            break;
        }
        default: goto finish;
        }
        ++steps;
        if (!lean_tick(k)) return 0;
    }
finish:
    if (steps < 2 || k->status) return 0;
    LeanTerm term = h.term.syntax, values[LM_STACK+1];
    if (!h.count && (!h.term.context || lean_is_closed(k, term))) cells = 0;
    if (cells) {
        TcDelayedTerm roots[LM_STACK+1];
        for (unsigned i = 0; i < h.count; ++i) roots[i] = delayed_term(stack[i]);
        roots[h.count] = delayed_term(h.term);
        if (!tc_binder_delayed(k->binder, env, cells, roots, values, h.count+1)) return 0;
        term = values[h.count];
    }
    while (term && (h.count || depth)) {
        if (depth && h.count == h.base) {
            CettaMamPlaceDemand parent = fields[--depth];
            LeanTerm item = parent.op.syntax;
            h.base = parent.base;
            term = LEAN_NODE(k, L_PROJ, first(k, item), second(k, item), term);
        } else {
            --h.count;
            term = app(k,term,cells ? values[h.count] : (LeanTerm)stack[h.count].syntax);
        }
    }
    return term != start ? term : 0;
}
