#ifndef CETTA_LEAN_CONV_PRED_H
#define CETTA_LEAN_CONV_PRED_H

/* Pure, stateless syntax and declaration predicates shared by both
 * instantiations of lean_conv_core.inc (evidence search in lean_search.c
 * and verdict-only place conversion in lean_place.c). */
#include "lean_operations.h"

static inline LeanEndpoint lean_inspect(LeanKernel *k, LeanTerm term) {
    uint32_t n = 0;
    LeanTerm head = lean_spine(k, term, &n);
    LeanTag op = tag(k, head);
    const LeanDecl *d = op == L_CONST ? lean_find(k, first(k, head)) : NULL;
    return (LeanEndpoint){term, head, n, op, d};
}

static inline bool lean_is_def(const LeanDecl *d) {
    return d && d->kind == LD_DEF;
}

static inline bool lean_is_ctor(const LeanDecl *d) {
    return d && d->kind == LD_CTOR;
}

/* A projection function or a match uses a part of its arguments, and the
 * rest can differ or be costly to compare. Spend little on them, since
 * such an abbreviation is easily unfolded. */
static inline bool lean_is_brief(const LeanDecl *d) {
    return d && d->height == LEAN_ABBREVIATION;
}

/* Can this head still compute via beta, zeta, projection, delta, or a
 * saturated eliminator? Congruence before those steps is an optimistic
 * shortcut and must remain bounded. */
static inline bool lean_reducible_head(const LeanEndpoint *e) {
    if (e->decl) {
        if (e->decl->kind == LD_DEF) return true;
        if (e->decl->kind == LD_REC || e->decl->kind == LD_QUOT)
            return e->arity >= lean_eliminator_arity(e->decl);
        return false;
    }
    return e->op == L_LET || e->op == L_PROJ || (e->op == L_LAM && e->arity > 0u);
}

static inline bool lean_ordinary(const LeanKernel *k, LeanTerm x) {
    LeanTag t = tag(k, x);
    return t != L_PI && t != L_SORT;
}

static inline bool lean_alike(const LeanEndpoint *x, const LeanEndpoint *y) {
    if (!x->arity && !y->arity) return x->op == y->op && x->op != L_PROJ;
    return x->arity == y->arity && x->decl && x->decl == y->decl &&
           x->decl->kind != LD_REC;
}

/* Arguments can decide a comparison early only for two calls of one
 * constant with equally many arguments. Any other head can reduce
 * without a definition, and that step comes first. */
static inline bool lean_aligned(LeanKernel *k, LeanTerm term, const LeanEndpoint *other) {
    LeanEndpoint call = lean_inspect(k, term);
    return call.decl == other->decl && lean_alike(&call, other);
}

/* Fast syntactic check for search heuristic only: does a head application
 * C a_1 ... a_n visibly land on Sort 0 (Prop) in C->type? */
static inline bool lean_head_visibly_prop(LeanKernel *k, LeanTerm type) {
    if (!type) return false;
    uint32_t n = 0;
    LeanTerm h = lean_spine(k, type, &n);
    if (tag(k, h) != L_CONST) return false;
    const LeanDecl *d = lean_find(k, first(k, h));
    if (!d) return false;
    LeanTerm t = d->type;
    for (uint32_t i = 0; i < n; ++i) {
        if (tag(k, t) != L_PI) return false;
        t = first(k, second(k, t));
    }
    return t == k->prop || (tag(k, t) == L_SORT && first(k, t) == k->zero);
}

/* When a codomain is a bound type constructor, read its own domain
 * in the same telescope. A visible positive sort is stable under every
 * instantiation. Unknown heads keep the proof search available. */
static inline bool lean_data_result(LeanKernel *k, LeanTerm type, uint32_t supplied) {
    LeanTerm end = type;
    uint32_t count = 0;
    while (tag(k, end) == L_PI) {
        end = body_of(k, end);
        ++count;
    }
    /* A substitution can expose additional binders. Investigate such
     * an application through ordinary inference. */
    if (supplied > count) return false;
    if (tag(k, end) == L_SORT) return true;
    uint32_t arguments = 0;
    LeanTerm head = lean_spine(k, end, &arguments);
    if (tag(k, head) == L_VAR) {
        uint32_t slot = index_of(k, first(k, head));
        if (slot >= count) return false;
        for (uint32_t j = count - 1u - slot; j; --j) type = body_of(k, type);
        type = domain(k, type);
    } else if (tag(k, head) == L_CONST) {
        const LeanDecl *d = lean_find(k, first(k, head));
        if (!d) return false;
        if (lean_data_family(k, d)) return true;
        type = d->type;
    } else {
        return false;
    }
    for (uint32_t j = 0; j < arguments; ++j) {
        if (tag(k, type) != L_PI) return false;
        type = body_of(k, type);
    }
    return tag(k, type) == L_SORT && tag(k, first(k, type)) == L_SUCC;
}

/* A visible case split can discard arguments. Select its result before
 * comparing the branches. For a computed selector try congruence first:
 * the inputs can agree without evaluating the test on either side. */
static inline bool lean_selects(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (tag(k, a) == L_PROJ || tag(k, b) == L_PROJ) return true;
    if (tag(k, a) != L_APP || tag(k, b) != L_APP) return false;
    uint32_t m = 0, n = 0;
    LeanTerm head = lean_spine(k, a, &m);
    if (tag(k, head) != L_CONST || lean_spine(k, b, &n) != head || m != n) return false;
    const LeanDecl *rec = lean_find(k, first(k, head));
    if (!lean_recursor_computes(k, rec) || !lean_saturated(rec, m)) return false;
    const LeanDecl *family = lean_find(k, rec->family);
    return family && !family->recursive &&
           lean_is_ctor(lean_root_decl(k, second(k, a))) &&
           lean_is_ctor(lean_root_decl(k, second(k, b)));
}

static inline bool lean_visible_record(LeanKernel *k, LeanTerm x) {
    while (tag(k, x) == L_PROJ) x = third(k, x);
    return lean_is_ctor(lean_root_decl(k, x));
}

/* A common offset belongs to congruence. Unfolding it on both
 * sides would duplicate a successor chain as long as the numeral. */
static inline bool lean_same_offset(const LeanKernel *k, LeanTerm a, LeanTerm b) {
    return tag(k, b) == L_APP && second(k, a) == second(k, b) &&
           first(k, first(k, a)) == first(k, first(k, b));
}

/* Does the call wait for arguments with which it would compute? A record's
 * constructor then meets eta, and so does a recursor on a record, or one
 * that needs no constructor. */
static inline bool lean_waits(LeanKernel *k, const LeanEndpoint *e) {
    const LeanDecl *d = e->decl;
    if (!d || (d->kind != LD_CTOR && d->kind != LD_REC)) return false;
    uint32_t n = e->arity;
    const LeanDecl *family = lean_find(k, d->family);
    bool eta = family && (family->features & LEAN_ETA);
    if (d->kind == LD_CTOR) return eta && n < d->num_params + d->fields;
    return lean_recursor_computes(k, d) && (eta || d->singleton) &&
           n <= d->num_params + d->motives + d->minors + d->indices;
}

/* Stop comparing a constructor spine as soon as two rigid fields
 * visibly disagree. In a proof-valued family distinct constructors need
 * not be distinct proofs. */
static inline bool lean_distinct_data(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b) return false;
    const LeanDecl *x = lean_root_decl(k, a), *y = lean_root_decl(k, b);
    if (!x || !y || x->kind != LD_CTOR || y->kind != LD_CTOR ||
        x->family != y->family || x->name == y->name)
        return false;
    return lean_data_family(k, lean_find(k, x->family));
}

static inline bool lean_clashing_fields(LeanKernel *k, const LeanEndpoint *a,
                                        const LeanEndpoint *b, LeanTerm *conflict) {
    if (!lean_is_ctor(a->decl) || a->decl != b->decl) return false;
    LeanTerm ta = a->term, tb = b->term;
    for (uint32_t j = 0; j < a->arity && j < b->arity; ++j) {
        if (lean_distinct_data(k, second(k, ta), second(k, tb))) {
            if (conflict) *conflict = LEAN_TUPLE(k, second(k, ta), second(k, tb));
            return true;
        }
        ta = first(k, ta);
        tb = first(k, tb);
    }
    return false;
}

/* Eligibility predicate for constructor_value: target is a saturated data
 * constructor with fields, and x is a reducible expression that could head-
 * reduce to that constructor. */
static inline bool lean_ctor_value_eligible(LeanKernel *k, const LeanEndpoint *x,
                                            const LeanEndpoint *target) {
    const LeanDecl *ctor = target->decl;
    if (!lean_is_ctor(ctor) || !ctor->fields || !target->arity ||
        target->arity != (uint64_t)ctor->num_params + ctor->fields ||
        !lean_data_family(k, lean_find(k, ctor->family)))
        return false;
    if (x->decl) {
        if (!lean_is_def(x->decl) || x->decl->arithmetic || !x->arity) return false;
    } else if (x->op != L_PROJ && x->op != L_LET && !(x->op == L_LAM && x->arity)) {
        return false;
    }
    return true;
}

/* Zero-allocation check for a projection abbreviation (HAdd.hAdd, OfNat.ofNat,
 * Ring.toSemiring, FunLike.coe, ...): when fa == fb has lam_body = proj(var ix),
 * unfolding a and b meets syntactically iff aa[slot] == bb[slot] and all
 * trailing arguments match. Returns true when handled (hit_out gives equality;
 * clear_similar_out marks exact-arity projection mismatch so congruence yields
 * to projection reduction). */
static inline bool lean_proj_abbrev_check(LeanKernel *k, const LeanEndpoint *a,
                                          const LeanEndpoint *b,
                                          bool *hit_out, bool *clear_similar_out) {
    const LeanDecl *fa = a->decl;
    if (!fa || fa != b->decl || a->arity == 0u || a->arity != b->arity ||
        a->arity > 32u || fa->lam_arity == 0u || fa->lam_arity >= 255u ||
        a->arity < fa->lam_arity || !fa->lam_body ||
        tag(k, fa->lam_body) != L_PROJ ||
        tag(k, third(k, fa->lam_body)) != L_VAR ||
        width(k, second(k, a->head)) != width(k, fa->params) ||
        width(k, second(k, b->head)) != width(k, fa->params))
        return false;
    uint32_t ix = index_of(k, first(k, third(k, fa->lam_body)));
    if (ix >= fa->lam_arity) return false;
    LeanTerm aa[32], bb[32];
    lean_arguments(k, a->term, aa, a->arity);
    lean_arguments(k, b->term, bb, b->arity);
    uint32_t slot = fa->lam_arity - 1u - ix;
    bool eq = aa[slot] == bb[slot];
    for (uint32_t i = fa->lam_arity; eq && i < a->arity; ++i)
        if (aa[i] != bb[i]) eq = false;
    *hit_out = eq;
    *clear_similar_out = !eq && fa->lam_arity == a->arity;
    return true;
}

typedef enum {
    LEAN_EXPAND_STRING,
    LEAN_EXPAND_NUMBER,
    LEAN_EXPAND_ETA
} LeanConvExpand;

#endif
