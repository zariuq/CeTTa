#ifndef CETTA_LEAN_PLACES_H
#define CETTA_LEAN_PLACES_H

#include "lean_kernel.h"
#include "native/mam/cetta_mam_place_head.h"

enum { LEAN_DELAYED_LIMIT = 64, LEAN_DELAYED_TURNS = 128 };

/* The constructor and the projection must belong to this same
 * admitted family. The field is numbered after the parameters. */
static inline bool lean_selectable_field(LeanKernel *k, LeanTerm projection, const LeanDecl *ctor,
                                         LeanTerm head, uint32_t n, unsigned *index) {
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != first(k, projection) ||
        n != (uint64_t)ctor->num_params + ctor->fields ||
        width(k, second(k, head)) != width(k, ctor->params)) return false;
    const LeanDecl *family = lean_find(k, ctor->family);
    if (!family || family->kind != LD_FAMILY || !(family->features & LEAN_PROJECTIONS))
        return false;
    unsigned i = index_of(k, second(k, projection));
    if (i >= ctor->fields) return false;
    *index = ctor->num_params + i;
    return true;
}

/* A strict demand borrows the current delayed bindings. Each scope
 * is one row in that stack. New bindings refer only to earlier rows,
 * and no row number survives the surrounding reduction. */
typedef struct {
    LeanKernel *kernel;
    TcDelayedBinding *env;
    unsigned cells, left;
} LeanDemand;

static inline bool demand_step(LeanDemand *s) {
    if (!s->left) return false;
    --s->left;
    return lean_tick(s->kernel);
}

static inline CettaMamPlace demand_place(TcDelayedTerm t) {
    return (CettaMamPlace){t.code, t.scope};
}

static inline TcDelayedTerm delayed_term(CettaMamPlace p) {
    return (TcDelayedTerm){(LeanTerm)p.syntax, (unsigned)p.context};
}

/* The exact loose bound of an index is the index plus one. Its
 * low word alone recovers the index, including UINT32_MAX. */
static inline uint32_t demand_index(const LeanKernel *k, LeanTerm x) {
    const TcNode *n = tc_node_fast(k->terms, x);
    if ((n->binder_flags & (TC_INFO_KNOWN | TC_INFO_EDIT_MASK)) ==
        (TC_INFO_KNOWN | TC_INFO_EDIT_INDEX)) return n->loose - 1u;
    return index_of(k, first(k, x));
}

static CettaMamPlaceOperand head_operand(LeanKernel *k, LeanHeadPlan *plan, LeanTerm x) {
    if (tag(k, x) == L_VAR) {
        uint32_t index = demand_index(k, x);
        if (index < plan->take) return (CettaMamPlaceOperand){0, index, CETTA_MAM_OPERAND_INPUT};
    }
    /* A residual closed at depth m can read only the m innermost
     * arguments. Keep the whole supplied prefix if its bound is
     * unknown or extends into the surrounding scope. */
    const TcNode *n = tc_node_fast(k->terms, x);
    uint32_t needed = plan->take;
    if ((n->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN) {
        if (!n->loose) return (CettaMamPlaceOperand){x, 0, CETTA_MAM_OPERAND_GLOBAL};
        if (n->loose < needed) needed = n->loose;
    }
    if (needed > plan->captures) plan->captures = needed;
    return (CettaMamPlaceOperand){x, 0, CETTA_MAM_OPERAND_LOCAL};
}

/* Open only the outer lambdas and the curried application immediately
 * below them. Nothing under another binder is inspected as a slot.
 * The actual arguments remain unknown until the plan is used. The
 * instance is also available on a plan miss. A returned plan is
 * borrowed until this graph requests another. */
static const LeanHeadPlan *head_plan_ex(LeanKernel *k, LeanTerm key_source, LeanTerm source,
                                        unsigned fixed_take, LeanTerm params, LeanTerm levels,
                                        LeanTerm *instance) {
    LeanGraph *g = &k->graph;
    LeanPositiveHistory *h = g->history;
    LeanHeadPlan *p = NULL;
    uint8_t body_only = fixed_take ? 1u : 0u;
    CettaMamPlace key = {key_source, lean_key(params, levels)};
    if (h && h->active && !g->replay && !k->trace && !k->checking_equations &&
        h->owner == k && h->terms == k->terms && h->collection == k->terms->collections &&
        h->version == k->version && h->policy == k->policy && h->parameters == k->parameters &&
        !k->terms->measure && !k->terms->failed) {
        p = h->plans + (cetta_mam_place_hash(key) & (LEAN_HEAD_PLANS - 1));
        if (p->body && p->stamp == g->stamp && p->body_only == body_only &&
            cetta_mam_place_same(p->key, key)) {
            *instance = p->body;
            return p;
        }
    }
    LeanTerm body = *instance = lean_instantiate(k, source, params, levels);
    if (!p || !body || k->status) return NULL;
    LeanTerm x;
    unsigned take;
    if (body_only) {
        x = body;
        take = fixed_take;
    } else {
        take = lean_lambda_prefix(k, body, LEAN_DELAYED_LIMIT + 1, &x);
    }
    if (take > LEAN_DELAYED_LIMIT) return NULL;
    p->body = 0;
    p->tail = x;
    p->stamp = g->stamp;
    p->take = (uint8_t)take;
    p->count = 0;
    p->projection = 0;
    p->captures = 0;
    p->body_only = body_only;
    while (tag(k, x) == L_APP) {
        if (p->count == CETTA_MAM_FORWARD_ARGS || width(k, x) != 3) return NULL;
        p->operands[++p->count] = head_operand(k, p, second(k, x));
        x = first(k, x);
    }
    if (tag(k, x) == L_PROJ && tag(k, third(k, x)) == L_VAR) {
        p->projection = x;
        x = third(k, x);
    }
    if (!x) return NULL;
    p->operands[0] = head_operand(k, p, x);
    p->key = key;
    p->body = body;
    return p;
}

static inline const LeanHeadPlan *head_plan(LeanKernel *k, LeanTerm source, LeanTerm params,
                                            LeanTerm levels, LeanTerm *instance) {
    return head_plan_ex(k, source, source, 0u, params, levels, instance);
}

/* Run the outer prefix, retaining bindings only if an operand still
 * uses the scope. Iota already consumes its visible lambdas in one
 * step. A definition pays one beta contraction per supplied argument. */
static inline bool forward_head(LeanKernel *k, const LeanHeadPlan *plan, bool delta,
                                CettaMamPlaceHead *h, CettaMamPlaceDemand *fields,
                                TcDelayedBinding *env, unsigned *depth, unsigned *cells,
                                unsigned *turns, unsigned *steps) {
    if (!plan || plan->take > h->count - h->base ||
        h->count - plan->take + plan->count + !!plan->projection > h->room ||
        *cells + plan->captures > LEAN_DELAYED_LIMIT) return false;
    unsigned work = plan->count + !!plan->projection + (delta ? plan->take : 0) +
                    (plan->operands[0].kind == CETTA_MAM_OPERAND_INPUT);
    if (work > LEAN_DELAYED_TURNS - 1 - *turns) return false;
    unsigned scope = 0, used = *cells;
    if (delta)
        for (unsigned j = 0; j < plan->take; ++j)
            if (!lean_tick(k)) return false;
    /* Build the retained prefix from outside in. Its saved arguments
     * keep their individual origins, even in an open caller. */
    for (unsigned j = plan->captures; j; --j) {
        TcDelayedTerm arg = delayed_term(h->args[h->count - plan->take + j - 1]);
        env[used++] = (TcDelayedBinding){arg, scope};
        scope = used;
    }
    if (!cetta_mam_place_head_forward(h, plan->take, plan->operands, plan->count, scope)) return false;
    if (plan->projection) {
        /* The frame reads just the projection name and field number.
         * Its receiver is already in the current head. */
        CettaMamPlace op = {plan->projection, scope};
        fields[(*depth)++] = (CettaMamPlaceDemand){op, h->base, h->count, L_PROJ};
        h->base = h->count;
        --h->room;
    }
    *cells = used;
    *turns += work;
    if (delta) *steps += plan->take;
    return true;
}

/* Follow plain applications and supplied slots. Leave the first
 * operation requiring a contraction for the caller. */
static inline bool demand_spine(LeanKernel *k, const TcDelayedBinding *env, CettaMamPlaceHead *h) {
    LeanTerm x = h->term.syntax;
    unsigned scope = h->term.context;
    while (true) {
        h->label = tag(k, x);
        if (h->label == L_APP) {
            if (h->count == h->room) return false;
            h->args[h->count++] = (CettaMamPlace){second(k, x), scope};
            x = first(k, x);
        } else if (h->label == L_VAR) {
            uint32_t index = demand_index(k, x), i = scope;
            while (i && index) { i = env[i-1].outer; --index; }
            if (!i) break;
            x = env[i-1].argument.code;
            scope = env[i-1].argument.scope;
        } else break;
    }
    h->term = (CettaMamPlace){x, scope};
    return true;
}

/* The declaration reader has already checked the shape and scope of
 * every level. A strict operation may also be proposed under an open
 * binder. Require explicit agreement with the active universe vector.
 * Unrecognized or unusually large level expressions use ordinary
 * reduction. A failed trial never changes the declaration's verdict. */
static bool demand_levels(const LeanKernel *k, const LeanDecl *d, LeanTerm head) {
    if (!d || tag(k, head) != L_CONST || first(k, head) != d->name || width(k, head) != 3) return false;
    LeanTerm levels = second(k, head);
    if (levels == k->nil) return d->params == k->nil;
    unsigned n = width(k, levels);
    if (!n || n > LEAN_SPINE || n != width(k, d->params)) return false;
    LeanTerm pending[LEAN_SPINE];
    for (unsigned i = 0; i < n; ++i) pending[i] = part(k, levels, i);
    for (unsigned left = LEAN_DELAYED_TURNS; n && left; --left) {
        LeanTerm u = pending[--n];
        if (u == k->zero) continue;
        switch (tag(k, u)) {
        case L_PARAM: {
            unsigned i = 0, m = width(k, k->parameters);
            if (width(k, u) != 2 || m > LEAN_DELAYED_TURNS) return false;
            while (i < m && part(k, k->parameters, i) != first(k, u)) ++i;
            if (i == m) return false;
            break;
        }
        case L_SUCC:
            if (width(k, u) != 2) return false;
            pending[n++] = first(k, u);
            break;
        case L_MAX: case L_IMAX:
            if (width(k, u) != 3 || n+2 > LEAN_SPINE) return false;
            pending[n++] = first(k, u);
            pending[n++] = second(k, u);
            break;
        default: return false;
        }
    }
    return !n;
}

/* This is the strict single-family case. The recursor has at most
 * one extra level for the motive. Its remaining levels and its uniform
 * parameters must agree exactly with those of the exposed constructor.
 * Equality of syntax alone suffices only at a closed parameter. */
static bool demand_constructor(LeanKernel *k, const LeanDecl *rec, LeanTerm op,
                                unsigned before, const CettaMamPlaceHead *h,
                                const LeanDecl *ctor) {
    LeanTerm x = h->term.syntax;
    if (!ctor || ctor->kind != LD_CTOR || rec->family != ctor->family ||
        rec->num_params != ctor->num_params || before != h->base || before < ctor->num_params ||
        h->count-h->base != (uint64_t)ctor->num_params + ctor->fields ||
        !demand_levels(k, rec, op) || !demand_levels(k, ctor, x)) return false;
    LeanTerm ls = second(k, op), us = second(k, x);
    unsigned n = width(k, ls), m = width(k, us);
    if (n < m || n-m > 1) return false;
    for (unsigned i = 0; i < m; ++i)
        if (part(k, ls, n-m+i) != part(k, us, i)) return false;
    for (unsigned i = 0; i < ctor->num_params; ++i) {
        CettaMamPlace a = h->args[before-1-i], b = h->args[h->count-1-i];
        if (!cetta_mam_place_same(a, b) &&
            (a.syntax != b.syntax || !lean_is_closed(k, a.syntax))) return false;
    }
    return true;
}

/* Along a repeated demand the result type must either ignore the
 * changing inputs or have a rigid head. The loose-index summary is
 * conservative. A colliding bit can only send us to the full checker. */
static bool demand_transferable(LeanKernel *k, LeanTerm type, unsigned changing) {
    if (!type) return false;
    if (!changing) return true;
    uint32_t range, slots;
    uint32_t mask = changing >= 32 ? UINT32_MAX : (UINT32_C(1) << changing) - 1u;
    if (tc_loose_indices(k->terms, type, &range, &slots) && (!range || !(mask & slots))) return true;
    if (tag(k, type) == L_PI) return false;
    uint32_t n;
    LeanTerm head = lean_spine(k, type, &n);
    switch (tag(k, head)) {
    case L_CONST: {
        const LeanDecl *d = lean_find(k, first(k, head));
        return d && (d->kind != LD_FAMILY || width(k, d->ctors) != 1);
    }
    case L_VAR: case L_NONE: return false;
    default: return true;
    }
}

static bool demand_return(LeanKernel *k, const LeanDecl *d, unsigned arity) {
    LeanTerm type = d->type;
    for (unsigned i = 0; i < arity; ++i) {
        if (tag(k, type) != L_PI) return false;
        type = first(k, second(k, type));
    }
    return demand_transferable(k, type, 1);
}

static bool demand_field(LeanKernel *k, const LeanDecl *ctor, unsigned index) {
    LeanTerm type = ctor->type;
    for (unsigned j = 0; j <= index; ++j) {
        if (tag(k, type) != L_PI) return false;
        if (j > ctor->num_params &&
            !demand_transferable(k, domain(k, type), j - ctor->num_params)) return false;
        type = first(k, second(k, type));
    }
    return true;
}

static CettaMamHeadAction demand_next(void *view, CettaMamPlaceHead *h, bool strict,
                                      CettaMamPlace *focus, bool *moved) {
    LeanDemand *s = view;
    LeanKernel *k = s->kernel;
    (void)strict;
    if (!demand_spine(k, s->env, h)) return CETTA_MAM_HEAD_DEFER;
    LeanTerm x = h->term.syntax;
    unsigned scope = h->term.context;
    if (h->label == L_LET || (h->label == L_LAM && h->count != h->base)) {
        if (s->cells == LEAN_DELAYED_LIMIT || !demand_step(s)) return CETTA_MAM_HEAD_DEFER;
        TcDelayedTerm value = h->label == L_LET ? (TcDelayedTerm){second(k, x), scope}
                                                : delayed_term(h->args[--h->count]);
        s->env[s->cells++] = (TcDelayedBinding){value, scope};
        h->term = (CettaMamPlace){body_of(k, x), s->cells};
        *moved = true;
        return CETTA_MAM_HEAD_NEXT;
    }
    if (h->label == L_PROJ) {
        const LeanDecl *family = lean_find(k, first(k, x));
        if (family && !family->nested && !family->indices && width(k, family->ctors) == 1 &&
            (family->features & LEAN_PROJECTIONS) && !(family->features & LEAN_K) &&
            lean_data_family(k, family)) {
            *focus = (CettaMamPlace){third(k, x), scope};
            return CETTA_MAM_HEAD_DEMAND;
        }
    }
    if (h->label == L_CONST) {
        const LeanDecl *d = lean_find(k, first(k, x));
        unsigned arity;
        if (d && d->kind == LD_DEF && d->value && !d->arithmetic && !d->lookup.arity) {
            if (!demand_levels(k, d, x) || !demand_step(s)) return CETTA_MAM_HEAD_DEFER;
            LeanTerm body = lean_instantiate(k, d->value, d->params, second(k, x));
            if (!body) return CETTA_MAM_HEAD_DEFER;
            h->term = (CettaMamPlace){body, 0};
            *moved = true;
            return CETTA_MAM_HEAD_NEXT;
        }
        if (lean_strict_recursor(k, d, x, h->count-h->base, &arity) &&
            demand_return(k, d, arity) &&
            cetta_mam_place_head_arg(h, arity-1, focus)) return CETTA_MAM_HEAD_DEMAND;
    }
    return CETTA_MAM_HEAD_READY;
}

static bool demand_resume(void *view, CettaMamPlaceHead *h, CettaMamPlaceDemand parent) {
    LeanDemand *s = view;
    LeanKernel *k = s->kernel;
    if (h->label != L_CONST || !demand_step(s)) return false;
    LeanTerm x = h->term.syntax, op = parent.op.syntax;
    const LeanDecl *ctor = lean_find(k, first(k, x));
    unsigned n = h->count - h->base;
    if (parent.label == L_PROJ) {
        unsigned index;
        const LeanDecl *family = lean_find(k, first(k, op));
        return family && ctor && part(k, family->ctors, 0) == ctor->name &&
               family->num_params == ctor->num_params &&
               width(k, family->params) == width(k, ctor->params) && demand_levels(k, ctor, x) &&
               lean_selectable_field(k, op, ctor, x, n, &index) &&
               demand_field(k, ctor, index) &&
               cetta_mam_place_head_select(h, parent, index);
    }
    if (parent.label != L_CONST) return false;
    const LeanDecl *d = lean_find(k, first(k, op));
    unsigned arity;
    if (!lean_strict_recursor(k, d, op, parent.count-parent.base, &arity) ||
        !demand_constructor(k, d, op, parent.count, h, ctor))
        return false;
    const LeanEquation *eq = lean_method(d, ctor->name);
    if (!eq || eq->fields != ctor->fields) return false;
    LeanTerm rhs = lean_instantiate(k, eq->value, d->params, second(k, op));
    unsigned keep = d->num_params + d->motives + d->minors;
    return rhs && cetta_mam_place_head_replace(h, parent, arity, keep, eq->fields, (CettaMamPlace){rhs, 0});
}

static inline bool demand_head_run(LeanDemand *s, CettaMamPlaceHead *h, bool *moved) {
    CettaMamPlaceDemand frames[16];
    return cetta_mam_place_head_run(s, h, moved, frames, 16, 512, demand_next, demand_resume);
}

#endif
