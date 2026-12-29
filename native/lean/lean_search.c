/* Search for a proof that two terms are equal. A trial can return the
 * proof, ask for a step at either endpoint, or leave the question open.
 * A rule checks each proof where it is issued, so the order of the trials
 * decides what an answer costs and never what may be concluded. */
#include "lean_operations.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include "native/mam/cetta_mam_irrelevant_args.h"

static LeanEndpoint inspect(LeanKernel *k, LeanTerm term) {
    uint32_t n;
    LeanTerm head = lean_spine(k, term, &n);
    LeanTag op = tag(k, head);
    const LeanDecl *d = op == L_CONST ? lean_find(k, first(k, head)) : NULL;
    return (LeanEndpoint){term, head, n, op, d};
}

static bool alike(const LeanEndpoint *x, const LeanEndpoint *y) {
    if (!x->arity && !y->arity) return x->op == y->op && x->op != L_PROJ;
    return x->arity == y->arity && x->decl && x->decl == y->decl && x->decl->kind != LD_REC;
}

typedef struct {
    LeanKernel *k;
    LeanTerm context;
    LeanEndpoint a, b;
    LeanProof left, right;
    bool initial, similar;
    /* Nobody has asked yet whether the two are proofs. */
    bool unasked;
    LeanTerm conflict;
} Comparison;

static LeanProof extend_path(LeanKernel *k, LeanProof path, LeanProof step) {
    return path ? lean_trans(k, path, step) : step;
}

static LeanProof meet(LeanKernel *k, LeanProof l, LeanProof eq, LeanProof r) {
    if (!eq) return 0;
    eq = extend_path(k, l, eq);
    return r ? lean_trans(k, eq, lean_symm(k, r)) : eq;
}

#define PROVE(why,g,a,b,...) lean_issue(k,(LeanStep){why,0,g,a,b,{__VA_ARGS__}})

/* A repeated neutral application can be much deeper than the source.
 * Peel the common function in a loop and record its argument conversions
 * inside out. This also handles terms exposed one beta step at a time. */
static LeanProof neutral_chain(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    typedef struct { LeanTerm a, b; LeanProof l, r; } Frame;
    Frame *frames = NULL;
    size_t size = 0, capacity = 0;
    LeanTerm fn = first(k, a);
    LeanProof common = lean_refl(k, g, fn);
    while (common && a != b && tag(k, a) == L_APP && tag(k, b) == L_APP &&
           first(k, a) == fn && first(k, b) == fn) {
        LeanTerm x = second(k, a), y = second(k, b);
        LeanProof l = lean_whnf(k, g, x), r = lean_whnf(k, g, y);
        if (!l || !r || !lean_reserve(k, (void **)&frames, &capacity, size+1, sizeof(Frame))) {
            free(frames);
            return 0;
        }
        frames[size++] = (Frame){a, b, l, r};
        a = result(k, l);
        b = result(k, r);
    }
    LeanProof p = size ? lean_compare(k, g, a, b) : 0;
    while (p && size) {
        Frame frame = frames[--size];
        p = lean_trans(k, frame.l, lean_trans(k, p, lean_symm(k, frame.r)));
        if (p) p = lean_mk_app_eq(k, g, frame.a, frame.b, common, p);
    }
    free(frames);
    return p;
}

static LeanProof structural(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);

/* same_call supplies a known common application depth. Lean's term
 * identifiers are exact within this pinned graph. */
static bool compared_call(void *view, uint64_t key, CettaMamApplication *app) {
    LeanKernel *k = view;
    TcLeadingItems edge = tc_leading_items(k->terms, (LeanTerm)key);
    *app = (CettaMamApplication){edge.first, edge.second};
    return true;
}

static void compared_edge(void *edges, unsigned i, uint64_t a, uint64_t b, bool different) {
    ((LeanComparedEdge *)edges)[i] = (LeanComparedEdge){(LeanTerm)a, (LeanTerm)b, 0, different};
}

/* Congruence of two calls with n arguments each, given a proof that
 * the functions agree. Never compare partial calls by themselves:
 * unfolding them could force branches that the full call discards. If
 * an argument fails, leave the saturated calls available for reduction.
 *
 * One different argument decides the question. Go through the arguments
 * in order, so that the types come before the terms, and let none of
 * them hold up the others: the allowance grows from round to round. */
static LeanProof same_call(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, uint32_t n,
                           LeanProof p, const LeanDecl *head_decl) {
    typedef LeanComparedEdge Pair;
    Pair local[16], *spine = n <= 16 ? local : malloc(n * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "congruence spine"); return 0; }
    CettaMamCallSpan match = cetta_mam_align_calls(k, a, b, n, compared_call, NULL,
                                                  spine, compared_edge);
    uint32_t m = match.count, open = match.different;
    a = (LeanTerm)match.left;
    b = (LeanTerm)match.right;
    LeanSpineScope scope = lean_spine_scope(k);
    bool grouped = m && m <= LEAN_SPINE && lean_compact_search(k);
    uint64_t pmask = (head_decl && lean_compact_search(k)) ? head_decl->prop_args : 0;
    uint32_t non_prop_open = open;
    if (pmask) {
        non_prop_open = 0;
        for (uint32_t j = m; j; --j) {
            if (!spine[j-1].open) continue;
            uint32_t arg_idx = n - j;
            if (!cetta_mam_arg_is_irrelevant(pmask, arg_idx)) ++non_prop_open;
        }
    }
    if (a == b) p = grouped ? 0 : lean_refl(k, g, a);
    bool ready = p || (grouped && a == b);
    /* One fast bounded pass catches quick mismatches across all differing
     * non-Prop arguments without triggering exponential nested iterative deepening
     * across deeply nested structures (e.g. Scheme -> LocallyRingedSpace -> ...). */
    if (ready && non_prop_open > 1 && !k->attempts) {
        uint64_t size = k->attempt;
        for (uint32_t j = m; ready && j; --j) {
            Pair *t = &spine[j-1];
            if (!t->open) continue;
            uint32_t arg_idx = n - j;
            if (cetta_mam_arg_is_irrelevant(pmask, arg_idx)) continue;
            LeanAttempt try = lean_begin_attempt(k, size);
            LeanProof q = lean_compare(k, g, second(k, t->left), second(k, t->right));
            if (lean_end_attempt(k, try)) {
                if (try.limited) continue;
                break;
            }
            if (!q) ready = false;
            t->proof = q;
            t->open = false;
            --open;
            --non_prop_open;
        }
    }
    if (!ready) p = 0;
    else {
        /* Pass 1: prove every remaining non-Prop argument. */
        for (uint32_t j = m; ready && j; --j) {
            Pair *t = &spine[j-1];
            if (!t->open) continue;
            uint32_t arg_idx = n - j;
            if (cetta_mam_arg_is_irrelevant(pmask, arg_idx)) continue;
            t->proof = lean_compare(k, g, second(k, t->left), second(k, t->right));
            if (!t->proof) { ready = false; break; }
            t->open = false;
        }
        /* Pass 2: once the function head and all non-Prop arguments agree,
         * discharge Prop arguments by dependent spine proof irrelevance
         * (with ordinary lean_compare fallback if support exceeds 61 bits). */
        if (ready && pmask) {
            for (uint32_t j = m; ready && j; --j) {
                Pair *t = &spine[j-1];
                if (!t->open) continue;
                LeanTerm lx = second(k, t->left), rx = second(k, t->right);
                LeanProof q = lean_mk_spine_prop_irrel(k, g, lx, rx, a, p, spine, m);
                if (!q && !k->status) q = lean_compare(k, g, lx, rx);
                if (!q) { ready = false; break; }
                t->proof = q;
                t->open = false;
            }
        }
        if (!ready) p = 0;
        else if (grouped) p = lean_mk_spine_eq(k, g, scope, p, spine, m);
        else while (p && m) {
            Pair t = spine[--m];
            LeanTerm lx = second(k, t.left), rx = second(k, t.right);
            LeanProof q = t.proof ? t.proof :
                          (lx == rx ? lean_refl(k, g, lx) : lean_compare(k, g, lx, rx));
            p = q ? lean_mk_app_eq(k, g, t.left, t.right, p, q) : 0;
        }
    }
    if (spine != local) free(spine);
    return p;
}

static LeanProof structural(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (a == b) return lean_refl(k, g, a);
    LeanTag op = tag(k, a);
    if (op != tag(k, b)) return 0;
    LeanTerm x = first(k, a), y = first(k, b);
    switch (op) {
    case L_CONST:
        return lean_mk_const_eq(k, g, a, b);
    case L_SORT:
        return lean_mk_sort_eq(k, g, a, b);
    case L_APP: {
        uint32_t m, n;
        LeanTerm ha = lean_spine(k, a, &m), hb = lean_spine(k, b, &n);
        if (x == y && tag(k, ha) == L_VAR && !lean_lookup(k, g, index_of(k, first(k, ha)), true))
            return neutral_chain(k, g, a, b);
        const LeanDecl *d = lean_root_decl(k, a);
        if (m == n && (ha == hb || (d && d == lean_root_decl(k, b)))) {
            /* When two eliminators are stuck, compare the scrutinees
             * before searching for equalities between their branches. */
            if (d && d->kind == LD_REC && lean_saturated(d, n) &&
                !lean_compare(k, g, second(k, a), second(k, b))) return 0;
            return same_call(k, g, a, b, n, structural(k, g, ha, hb),
                             (tag(k, ha) == L_CONST && d && d == lean_root_decl(k, b)) ? d : NULL);
        }
        LeanProof f = lean_compare(k, g, x, y);
        if (!f) return 0;
        LeanProof arg = lean_compare(k, g, second(k, a), second(k, b));
        return arg ? lean_mk_app_eq(k, g, a, b, f, arg) : 0;
    }
    case L_PI: case L_LAM: {
        LeanProof d = lean_compare(k, g, x, y);
        if (!d) return 0;
        LeanProof body = lean_compare(k, extend(k, g, x), body_of(k, a), body_of(k, b));
        if (!body) return 0;
        return lean_mk_binder_eq(k, op == L_LAM ? LE_LAM : LE_PI, g, a, b, d, body);
    }
    case L_PROJ: {
        if (x != y || second(k, a) != second(k, b)) return 0;
        LeanProof obj = lean_compare(k, g, third(k, a), third(k, b));
        return obj ? lean_mk_proj_eq(k, g, a, b, obj) : 0;
    }
    default: return 0;
    }
}

LeanProof lean_proof_equality(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
#ifndef LEAN_AUDIT_LCF
    if (lean_place_active(k) && k->verdict_only && k->graph.support_only && !k->trace &&
        !k->retain_equations && !k->checking_equations && !k->expanding && !k->graph.replay) {
        LeanTerm type = lean_place_infer_in_scope(k, g, a);
        if (!type || tag(k, type) == L_SORT) return 0;
        LeanTerm level = 0;
        if (!lean_place_form_in_scope(k, g, type, &level) || !lean_level_eq(k, level, k->zero))
            return 0;
        LeanTerm btype = lean_place_infer_in_scope(k, g, b);
        if (!btype) return 0;
        if (type != btype && !lean_compare(k, g, type, btype)) return 0;
        return lean_mk_place_irrel(k, g, a, b);
    }
#endif
    LeanProof p = lean_infer(k, g, a);
    if (!p || tag(k, result(k, p)) == L_SORT) return 0;
    LeanTerm type = result(k, p);
    LeanProof prop = lean_expose(k, lean_infer(k, g, type), L_SORT);
    if (!prop || !lean_level_eq(k, first(k, result(k, prop)), k->zero)) return 0;
    if (result(k, prop) != k->prop)
        prop = lean_cast(k, prop, lean_compare(k, g, result(k, prop), k->prop));
    LeanProof q = lean_infer(k, g, b);
    if (!q || !prop) return 0;
    LeanProof eq = lean_compare(k, g, type, result(k, q));
    return eq ? lean_mk_irrel(k, g, a, b, p, q, eq, prop) : 0;
}

static LeanTerm known_type(const LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!a) return 0;
    LeanProof p = lean_memo_get(k, &k->graph.inferred, lean_key(g, a));
    if (!p && g != k->nil && lean_is_closed(k, a))
        p = lean_memo_get(k, &k->graph.inferred, lean_key(k->nil, a));
    if (p) return result(k, p);
#ifndef LEAN_AUDIT_LCF
    if (k->verdict_only && k->graph.support_only)
        return lean_place_known_type(k, g, a);
#endif
    return 0;
}

/* Fast syntactic check for search heuristic only: does a head application
 * C a_1 ... a_n visibly land on Sort 0 (Prop) in C->type? */
static bool head_visibly_prop(LeanKernel *k, LeanTerm type) {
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

/* Has this term been typed by a proposition? Two proofs agree exactly
 * when their propositions do, so nothing is left to learn from the
 * proofs after that comparison. */
static bool is_proof(Comparison *s, LeanTerm a) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, type = known_type(k, g, a), sort = known_type(k, g, type);
    if (sort && tag(k, sort) != L_SORT) sort = result(k, lean_whnf(k, g, sort));
    bool prop = sort && tag(k, sort) == L_SORT && lean_level_eq(k, first(k, sort), k->zero);
    if (!prop && type && !sort && lean_place_active(k))
        prop = head_visibly_prop(k, type);
    if (!prop) return false;
    LeanTerm other = known_type(k, g, a == s->a.term ? s->b.term : s->a.term);
    if (other && k->graph.blocked.used) {
        LeanTerm bg = (g != k->nil && lean_is_closed(k, type) && lean_is_closed(k, other)) ? k->nil : g;
        s->conflict = tc_triple_get(&k->graph.blocked, bg, type, other);
        if (!s->conflict && bg != g) s->conflict = tc_triple_get(&k->graph.blocked, g, type, other);
    }
    return true;
}

/* A visible redex can discard what it is applied to. Make the step first,
 * unless the redex has been typed before. */
static bool untyped_redex(LeanKernel *k, LeanTerm g, const LeanEndpoint *e) {
    if (e->op != L_LET && (e->op != L_LAM || !e->arity)) return false;
    LeanTerm a = e->term;
    if (tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) g = k->nil;
    return !known_type(k, g, a) && !lean_memo_get(k, &k->graph.reusable, a);
}

/* Write a term in the form that a rule gives it: a literal as the
 * constructors it stands for, a function as a lambda over its argument,
 * a record as the constructor at its projections. */
static LeanProof expansion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanJustification step) {
    if (step == LE_LITERAL) return lean_computation(k, LE_LITERAL, g, a, 0, 0);
    LeanProof p = lean_expose(k, lean_infer(k, g, a), step == LE_ETA ? L_PI : L_NONE);
    if (!p) return 0;
    if (step == LE_STRUCT) return lean_computation(k, LE_STRUCT, g, a, p, 0);
    LeanTerm body = app(k, lift(k, a, 1), var(k, 0));
    return PROVE(LE_ETA, g, a, lam(k, domain(k, result(k, p)), body), p);
}

static bool definition(const LeanDecl *d) { return d && d->kind == LD_DEF; }
static bool constructor(const LeanDecl *d) { return d && d->kind == LD_CTOR; }

static LeanProof local_value(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return tag(k, a) == L_VAR || tag(k, a) == L_LET ? lean_head_step(k, g, a, false, NULL) : 0;
}

/* A visible case split can discard arguments. Select its result before
 * comparing the branches. For a computed selector try congruence first:
 * the inputs can agree without evaluating the test on either side. */
static bool selects(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (tag(k, a) == L_PROJ || tag(k, b) == L_PROJ) return true;
    if (tag(k, a) != L_APP || tag(k, b) != L_APP) return false;
    uint32_t m, n;
    LeanTerm head = lean_spine(k, a, &m);
    if (tag(k, head) != L_CONST || lean_spine(k, b, &n) != head || m != n) return false;
    const LeanDecl *rec = lean_find(k, first(k, head));
    if (!lean_recursor_computes(k, rec) || !lean_saturated(rec, m)) return false;
    const LeanDecl *family = lean_find(k, rec->family);
    return family && !family->recursive &&
           constructor(lean_root_decl(k, second(k, a))) &&
           constructor(lean_root_decl(k, second(k, b)));
}

/* Arguments can decide a comparison early only for two calls of one
 * constant with equally many arguments. Any other head can reduce
 * without a definition, and that step comes first. */
static bool aligned(LeanKernel *k, LeanTerm term, const LeanEndpoint *other) {
    LeanEndpoint call = inspect(k, term);
    return call.decl == other->decl && alike(&call, other);
}

static LeanProof common(Comparison *s, bool direct) {
    LeanKernel *k = s->k;
    if (!definition(s->a.decl) || !definition(s->b.decl)) return 0;
    LeanTerm la = lean_unfold(k, s->a.term);
    if (la == s->b.term) return lean_mk_delta(k, s->context, s->a.term);
    LeanTerm rb = lean_unfold(k, s->b.term);
    if (rb == s->a.term) return lean_symm(k, lean_mk_delta(k, s->context, s->b.term));
    if (la && la == rb) {
        LeanProof l = lean_mk_delta(k, s->context, s->a.term);
        LeanProof r = lean_mk_delta(k, s->context, s->b.term);
        return l && r ? lean_trans(k, l, lean_symm(k, r)) : 0;
    }
    /* A wrapper may present the other operation with its arguments
     * rearranged. Compare those arguments before either implementation
     * opens a shared record or a recursive definition. */
    if (direct && s->a.decl != s->b.decl && la && rb) {
        bool left = aligned(k, la, &s->b);
        bool right = !left && aligned(k, rb, &s->a);
        if (left || right) {
            LeanAttempt attempt = lean_begin_attempt(k, k->attempt);
            LeanProof p = structural(k, s->context, left ? la : s->a.term, right ? rb : s->b.term);
            if (!lean_end_attempt(k, attempt) && p) {
                LeanProof delta = lean_mk_delta(k, s->context, left ? s->a.term : s->b.term);
                if (delta) return left ? lean_trans(k, delta, p) : lean_trans(k, p, lean_symm(k, delta));
            }
        }
    }
    if (s->similar && s->a.decl == s->b.decl && la && rb && selects(k, la, rb)) s->similar = false;
    if (s->initial && s->similar && la && rb && tag(k, s->a.term) == L_APP) {
        LeanAttempt try = lean_begin_attempt(k, k->attempt);
        LeanTerm x = la, y = rb;
        LeanTerm xs[32], ys[32];
        unsigned steps = 0;
        bool hit = false;
        while (x && y && steps < 32 && lean_tick(k)) {
            const LeanDecl *next = lean_root_decl(k, x);
            if (!definition(next) || next != lean_root_decl(k, y)) break;
            xs[steps] = x; ys[steps] = y;
            x = lean_unfold(k, x);
            y = lean_unfold(k, y);
            ++steps;
            if (x && x == y) { hit = true; break; }
        }
        LeanProof out = 0;
        if (hit && !k->status) {
            LeanProof l = lean_mk_delta(k, s->context, s->a.term);
            LeanProof r = lean_mk_delta(k, s->context, s->b.term);
            for (unsigned i = 0; l && r && i < steps; ++i) {
                l = extend_path(k, l, lean_mk_delta(k, s->context, xs[i]));
                r = extend_path(k, r, lean_mk_delta(k, s->context, ys[i]));
            }
            if (l && r && result(k, l) == result(k, r))
                out = lean_trans(k, l, lean_symm(k, r));
        } else if (steps == 32 && x && y && !k->status) {
            LeanProof l = lean_mk_delta(k, s->context, s->a.term);
            LeanProof r = lean_mk_delta(k, s->context, s->b.term);
            for (unsigned i = 0; l && r && i < steps; ++i) {
                l = extend_path(k, l, lean_mk_delta(k, s->context, xs[i]));
                r = extend_path(k, r, lean_mk_delta(k, s->context, ys[i]));
            }
            while (l && r && lean_tick(k)) {
                LeanTerm cx = result(k, l), cy = result(k, r);
                const LeanDecl *next = lean_root_decl(k, cx);
                if (!definition(next) || next != lean_root_decl(k, cy)) break;
                l = extend_path(k, l, lean_mk_delta(k, s->context, cx));
                r = extend_path(k, r, lean_mk_delta(k, s->context, cy));
                if (l && r && result(k, l) == result(k, r)) {
                    out = lean_trans(k, l, lean_symm(k, r));
                    break;
                }
            }
        }
        if (!lean_end_attempt(k, try)) return out;
    }
    return 0;
}

/* A projection function or a match uses a part of its arguments, and the
 * rest can differ or be costly to compare. Spend little on them, since
 * such an abbreviation is easily unfolded. */
static bool brief(const LeanDecl *f) { return f && f->height == LEAN_ABBREVIATION; }

/* A projection need only compute its selected field. Look for a common
 * receiver by unfolding definitions, before evaluating either record to
 * a constructor. In a call the field is a function, and then the
 * arguments have to agree as well. */
static LeanProof selection(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    uint32_t m, n;
    LeanTerm u = lean_spine(k, a, &m), v = lean_spine(k, b, &n);
    if (m != n || tag(k, u) != L_PROJ || tag(k, v) != L_PROJ || first(k, u) != first(k, v) ||
        second(k, u) != second(k, v)) return 0;
    LeanTerm x = third(k, u), y = third(k, v);
    LeanProof l = 0, r = 0;
    while (lean_tick(k)) {
        LeanEndpoint a_view = inspect(k, x), b_view = inspect(k, y);
        const LeanDecl *f = a_view.decl, *h = b_view.decl;
        LeanProof p = 0;
        if (x == y || (definition(f) && a_view.arity && alike(&a_view, &b_view))) {
            LeanAttempt try = lean_begin_attempt(k, brief(f) ? k->attempt / 16 : UINT64_MAX);
            p = structural(k, g, x, y);
            if (lean_end_attempt(k, try)) p = 0;
        } else if (!f && !h) p = selection(k, g, x, y);
        if (p) {
            LeanProof obj = meet(k, l, p, r);
            if (!obj) return 0;
            p = u == v ? lean_refl(k, g, u) : lean_mk_proj_eq(k, g, u, v, obj);
            return same_call(k, g, a, b, n, p, NULL);
        }
        /* Look through local names before evaluating either record. In
         * particular, a let alias can denote an entire recursive call. */
        LeanProof a_step = local_value(k, g, x), b_step = local_value(k, g, y);
        if (!a_step && !b_step) {
            if (definition(f) && (!definition(h) || f->height >= h->height)) a_step = lean_mk_delta(k, g, x);
            if (definition(h) && (!definition(f) || h->height >= f->height)) b_step = lean_mk_delta(k, g, y);
        }
        if (!a_step && !b_step) return 0;
        if (a_step) {
            l = extend_path(k, l, a_step);
            if (!l) return 0;
            x = result(k, l);
        }
        if (b_step) {
            r = extend_path(k, r, b_step);
            if (!r) return 0;
            y = result(k, r);
        }
    }
    return 0;
}

static bool visible_record(LeanKernel *k, LeanTerm x) {
    while (tag(k, x) == L_PROJ) x = third(k, x);
    return constructor(lean_root_decl(k, x));
}

/* Before evaluating two records, try to prove their receivers equal.
 * A constructor in sight favors the selected field instead: the other
 * fields may be expensive or unrelated. Limit the speculative proof
 * and keep the original reduction route available on failure. */
static LeanProof same_receiver(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    LeanProof p;
    if (tag(k, a) == L_PROJ) p = selection(k, g, a, b);
    else {
        if (tag(k, a) != L_APP || tag(k, b) != L_APP) return 0;
        LeanAttempt first_try = lean_begin_attempt(k, k->attempt);
        p = selection(k, g, a, b);
        if (lean_end_attempt(k, first_try)) p = 0;
    }
    if (p || k->status) return p;
    uint32_t m, n;
    LeanTerm u = lean_spine(k, a, &m), v = lean_spine(k, b, &n);
    if (m != n || tag(k, u) != L_PROJ || tag(k, v) != L_PROJ || first(k, u) != first(k, v) ||
        second(k, u) != second(k, v) || visible_record(k, third(k, u)) || visible_record(k, third(k, v)))
        return 0;
    LeanAttempt attempt = lean_begin_attempt(k, k->attempt);
    p = structural(k, g, u, v);
    if (p && m) p = same_call(k, g, a, b, m, p, NULL);
    return lean_end_attempt(k, attempt) ? 0 : p;
}

/* A nested projection of a constructor can be compared using its field.
 * Establishing the type of the whole dependent tuple first may force
 * all the sibling fields and their proofs. */
static LeanProof visible_field(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (tag(k, a) != L_PROJ) return 0;
    if (!visible_record(k, third(k, a))) return 0;
    LeanProof step = lean_head_step(k, g, a, false, NULL);
    LeanTerm value = result(k, step);
    if (!value || value == a) return 0;
    return value == b ? step : lean_trans(k, step, lean_compare(k, g, value, b));
}

/* A common offset belongs to congruence. Unfolding it on both
 * sides would duplicate a successor chain as long as the numeral. */
static bool same_offset(const LeanKernel *k, LeanTerm a, LeanTerm b) {
    return tag(k, b) == L_APP && second(k, a) == second(k, b) &&
           first(k, first(k, a)) == first(k, first(k, b));
}

static LeanProof offset(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!lean_is_addition(k, a) || same_offset(k, a, b)) return 0;
    if (lean_arg(k, a, 1) != b && !(lean_is_addition(k, b) && first(k, a) != first(k, b))) {
        const LeanDecl *h = lean_root_decl(k, b);
        if (!h || h->name != k->nat_succ) return 0;
    }
    LeanProof p = lean_whnf(k, g, second(k, a));
    return p ? lean_computation(k, LE_OFFSET, g, a, p, 0) : 0;
}

static bool ordinary(const LeanKernel *k, LeanTerm x) {
    return tag(k, x) != L_PI && tag(k, x) != L_SORT;
}

/* When a codomain is a bound type constructor, read its own domain
 * in the same telescope. A visible positive sort is stable under every
 * instantiation. Unknown heads keep the proof search available. */
static bool data_result(LeanKernel *k, LeanTerm type, uint32_t supplied) {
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
    uint32_t arguments;
    LeanTerm head = lean_spine(k, end, &arguments);
    if (tag(k, head) == L_VAR) {
        uint32_t slot = index_of(k, first(k, head));
        if (slot >= count) return false;
        for (uint32_t j = count-1-slot; j; --j) type = body_of(k, type);
        type = domain(k, type);
    } else if (tag(k, head) == L_CONST) {
        const LeanDecl *d = lean_find(k, first(k, head));
        if (!d) return false;
        if (lean_data_family(k, d)) return true;
        type = d->type;
    } else return false;
    for (uint32_t j = 0; j < arguments; ++j) {
        if (tag(k, type) != L_PI) return false;
        type = body_of(k, type);
    }
    return tag(k, type) == L_SORT && tag(k, first(k, type)) == L_SUCC;
}

/* Inferring both proof terms can force large arguments. Decline
 * this trial when the result type has a visible positive sort. The
 * ordinary conversion rules still decide the two terms. */
static bool proof_candidate(LeanKernel *k, LeanTerm g, const LeanEndpoint *e) {
    LeanTerm raw = e->head;
    uint32_t n = e->arity;
    const LeanDecl *head = e->decl;
    if (!n && (e->op == L_PI || e->op == L_SORT || e->op == L_NAT ||
               e->op == L_STRING || e->op == L_BYTES)) return false;
    if (k->retain_history && !k->trace) {
        if (head) return !data_result(k, head->type, n);
        if (tag(k, raw) == L_VAR) {
            uint32_t i = index_of(k, first(k, raw));
            while (i && tag(k, g) == L_SCOPE) { g = first(k, g); --i; }
            if (!i && tag(k, g) == L_SCOPE) return !data_result(k, second(k, g), n);
        }
        if (tag(k, raw) == L_PROJ) {
            const LeanDecl *family = lean_find(k, first(k, raw));
            uint32_t slot = index_of(k, second(k, raw));
            if (family && family->kind == LD_FAMILY && width(k, family->ctors) == 1) {
                const LeanDecl *ctor = lean_find(k, part(k, family->ctors, 0));
                if (ctor && ctor->kind == LD_CTOR && ctor->family == family->name && slot < ctor->fields) {
                    if (!n && ctor->fields && !ctor->field_levels) {
                        if (k->wave_worker) k->wave_field_level_miss = true;
                    } else if (!n && tag(k, part(k, ctor->field_levels, slot)) == L_SUCC) return false;
                    LeanTerm t = ctor->type;
                    for (uint32_t j = 0; j < ctor->num_params + slot; ++j) t = body_of(k, t);
                    if (tag(k, t) == L_PI) return !data_result(k, domain(k, t), n);
                }
            }
        }
    }
    if (!head) return true;
    LeanTerm type = head->type;
    while (tag(k, type) == L_PI) type = body_of(k, type);
    return tag(k, type) != L_SORT && !lean_data_family(k, lean_root_decl(k, type));
}

typedef enum { EXPAND_STRING, EXPAND_NUMBER, EXPAND_ETA } Expansion;

static LeanProof expand(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b,
                        Expansion method, const LeanDecl *h) {
    LeanJustification step = LE_LITERAL;
    switch (method) {
    case EXPAND_STRING:
        if ((tag(k, a) != L_STRING && tag(k, a) != L_BYTES) || tag(k, b) == tag(k, a)) return 0;
        break;
    case EXPAND_NUMBER:
        if (tag(k, a) != L_NAT || !constructor(h) || h->family != k->nat) return 0;
        break;
    case EXPAND_ETA:
        if (tag(k, a) == L_LAM || (tag(k, b) != L_LAM && !constructor(h))) return 0;
        step = tag(k, b) == L_LAM ? LE_ETA : LE_STRUCT;
        break;
    }
    LeanProof p = expansion(k, g, a, step);
    if (!p) return 0;
    LeanTerm v = result(k, p);
    LeanProof q = method == EXPAND_STRING && (tag(k, a) == L_BYTES || first(k, v) != first(k, b))
                ? lean_compare(k, g, v, b) : structural(k, g, v, b);
    return lean_trans(k, p, q);
}

/* Congruence of corresponding projections asks about the very two
 * records we just expanded. Likewise, congruence of two functions
 * applied to a fresh argument asks about the functions one binder down.
 * Keep just that question open, in either order. */
typedef struct LeanExpansion {
    LeanTerm context, left, right;
    struct LeanExpansion *parent;
} LeanExpansion;

bool lean_expanding(LeanKernel *k, LeanTerm g, LeanTerm x, LeanTerm y) {
    for (const LeanExpansion *e = k->expanding; e; e = e->parent) {
        if (tag(k, x) != tag(k, e->left) && tag(k, x) != tag(k, e->right)) continue;
        /* A later field can mention an earlier field under further
         * binders. Only the same pair weakened along this very prefix
         * would ask the parent again. */
        LeanTerm prefix = g;
        uint32_t depth = 0;
        while (prefix != e->context && tag(k, prefix) == L_SCOPE) {
            if (!lean_tick(k)) return true;
            prefix = first(k, prefix);
            ++depth;
        }
        if (prefix != e->context) continue;
        LeanTerm l = depth ? lift(k, e->left, depth) : e->left;
        LeanTerm r = depth ? lift(k, e->right, depth) : e->right;
        if ((x == l && y == r) || (x == r && y == l)) return true;
    }
    return false;
}

/* Write both sides as the constructor at their fields, or as functions of
 * a further argument, and compare the parts. */
static LeanProof by_parts(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanJustification step) {
    LeanProof l = expansion(k, g, a, step);
    if (!l) return 0;
    LeanProof r = expansion(k, g, b, step);
    if (!r) return 0;
    LeanTerm x = result(k, l), y = result(k, r);
    LeanExpansion pending = {g, a, b, k->expanding};
    k->expanding = &pending;
    LeanProof parts = structural(k, g, x, y);
    k->expanding = pending.parent;
    return meet(k, l, parts, r);
}

/* Does the call wait for arguments with which it would compute? A record's
 * constructor then meets eta, and so does a recursor on a record, or one
 * that needs no constructor. */
static bool waits(LeanKernel *k, const LeanEndpoint *e) {
    const LeanDecl *d = e->decl;
    if (!d || (d->kind != LD_CTOR && d->kind != LD_REC)) return false;
    uint32_t n = e->arity;
    const LeanDecl *family = lean_find(k, d->family);
    bool eta = family && (family->features & LEAN_ETA);
    if (d->kind == LD_CTOR) return eta && n < d->num_params + d->fields;
    return lean_recursor_computes(k, d) && (eta || d->singleton) &&
           n <= d->num_params + d->motives + d->minors + d->indices;
}

/* Can the type have a single value? It may still have to be evaluated. */
static bool single_valued(LeanKernel *k, LeanTerm context, LeanTerm type) {
    uint32_t depth = 0;
    while (tag(k, type) == L_PI) {
        ++depth;
        type = body_of(k, type);
    }
    uint32_t n;
    LeanTerm head = lean_spine(k, type, &n);
    if (tag(k, head) == L_VAR) {
        /* A bound parameter has no definition. An outer let can
         * expose a record after opening the intervening products. */
        uint32_t i = index_of(k, first(k, head));
        if (i < depth) return false;
        for (i -= depth; i && tag(k, context) == L_SCOPE; --i)
            context = first(k, context);
        return !i && tag(k, context) == L_SCOPE && third(k, context);
    }
    if (tag(k, head) != L_CONST) return tag(k, head) != L_SORT;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d) return true;
    if (d->kind == LD_FAMILY) return d->features & LEAN_ETA;
    return d->kind == LD_DEF || d->kind == LD_REC ||
           (d->kind == LD_QUOT && d->ordinal == 2);
}

/* All values of some types agree: of a record whose fields are proofs or
 * have such a type themselves, and of a function into such a type. Compare
 * two variables of the type, once, and take every other pair as an instance. */
static LeanProof units(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, a = s->a.term, b = s->b.term;
    if (!ordinary(k, a) || !ordinary(k, b)) return 0;
    if (!k->version->extended_eta) {
        /* Compare partially applied constructors pointwise. This
         * path uses ordinary function and record eta at each step. */
        if ((constructor(s->a.decl) && waits(k, &s->a)) || (constructor(s->b.decl) && waits(k, &s->b)))
            return by_parts(k, g, a, b, LE_ETA);
        if (constructor(s->a.decl) || constructor(s->b.decl)) return 0;
        LeanProof l = expansion(k, g, a, LE_STRUCT);
        if (!l) return 0;
        const LeanDecl *ctor = lean_root_decl(k, result(k, l));
        if (!ctor || ctor->fields) return 0;
        LeanProof r = expansion(k, g, b, LE_STRUCT);
        if (!r || lean_root_decl(k, result(k, r)) != ctor) return 0;
        return meet(k, l, lean_compare(k, g, result(k, l), result(k, r)), r);
    }
    if (waits(k, &s->a) || waits(k, &s->b)) return by_parts(k, g, a, b, LE_ETA);
    if (constructor(s->a.decl) || constructor(s->b.decl)) return 0;
    LeanProof p = lean_expose(k, lean_infer(k, g, a), L_NONE);
    if (!p || !single_valued(k, g, result(k, p))) return 0;
    LeanTerm type = result(k, p), outer = first(k, g);
    if (a == var(k, 1) && b == var(k, 0) && tag(k, outer) == L_SCOPE &&
        type == lift(k, second(k, outer), 2) && g == extend_twice(k, first(k, outer), second(k, outer)))
        return by_parts(k, g, a, b, tag(k, type) == L_PI ? LE_ETA : LE_STRUCT);
    if (tc_locally_closed(k->terms, type) == TC_DECIDED_ADMITTED) outer = k->nil;
    else outer = g;
    LeanProof same = lean_compare(k, extend_twice(k, outer, type), var(k, 1), var(k, 0));
    if (!same) return 0;
    LeanProof q = lean_check(k, g, b, type);
    return q ? PROVE(LE_UNIQUE, g, a, b, p, q, same) : 0;
}

/* Stop comparing a constructor spine as soon as two rigid fields
 * visibly disagree. In a proof-valued family distinct constructors need
 * not be distinct proofs. */
static bool distinct_data(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b) return false;
    const LeanDecl *x = lean_root_decl(k, a), *y = lean_root_decl(k, b);
    if (!x || !y || x->kind != LD_CTOR || y->kind != LD_CTOR ||
        x->family != y->family || x->name == y->name) return false;
    return lean_data_family(k, lean_find(k, x->family));
}

static bool clashing_fields(Comparison *s, LeanTerm *conflict) {
    if (!constructor(s->a.decl) || s->a.decl != s->b.decl) return false;
    LeanKernel *k = s->k;
    LeanTerm a = s->a.term, b = s->b.term;
    for (uint32_t j = 0; j < s->a.arity && j < s->b.arity; ++j) {
        if (distinct_data(k, second(k, a), second(k, b))) {
            if (conflict) *conflict = LEAN_TUPLE(k, second(k, a), second(k, b));
            return true;
        }
        a = first(k, a);
        b = first(k, b);
    }
    return false;
}

static bool stuck(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, x = s->a.term, y = s->b.term;
    if (clashing_fields(s, &s->conflict)) return true;
    /* Once comparison of the bases has failed, peeling identical
     * numerals can only repeat that comparison. Leave it undecided. */
    bool addition = s->a.decl && s->a.decl->arithmetic == ADD && lean_is_addition(k, x);
    if (s->similar && addition && same_offset(k, x, y) &&
        tag(k, result(k, lean_whnf(k, g, second(k, x)))) == L_NAT) return true;
    if (addition && first(k, x) == first(k, y)) {
        LeanTerm a = result(k, lean_whnf(k, g, second(k, x)));
        LeanTerm b = result(k, lean_whnf(k, g, second(k, y)));
        if (tag(k, a) == L_NAT && tag(k, b) == L_NAT && a != b) {
            s->conflict = LEAN_TUPLE(k, a, b);
            return true;
        }
    }
    return lean_blocked_case(k, g, s->a.decl, x, s->b.decl, y) || lean_blocked_case(k, g, s->b.decl, y, s->a.decl, x);
}

/* Eta exposes both projections. The first can change only by its
 * checked encoding equation. The second remains the original proof
 * at the first (left) projection, the domain used by application
 * congruence. A name or the literal's spelling proves no equation. */
static LeanProof text_constructor(LeanKernel *k, LeanTerm src) {
    if (!k->version->has_byte_arrays || tag(k, src) != L_STRING) return 0;
    LeanTerm g = k->nil;
    const LeanDecl *sg = lean_find(k, k->string), *ba = lean_find(k, k->byte_array);
    unsigned need = LEAN_ETA | LEAN_PROJECTIONS;
    if (!sg || sg->kind != LD_FAMILY || sg->params != g || sg->num_params ||
        sg->indices || sg->nested || sg->recursive || width(k, sg->members) != 1 ||
        part(k, sg->members, 0) != k->string || (sg->features & need) != need ||
        !ba || ba->kind != LD_FAMILY || (ba->features & need) != need) return 0;
    LeanTerm pred = lean_suffix(k, k->byte_array, "IsValidUTF8");
    LeanTerm pack = lean_suffix(k, k->string, "ofByteArray");
    const LeanDecl *valid = lean_find(k, pred), *ctor = lean_find(k, pack);
    LeanTerm bytes = mono(k, k->byte_array), text = mono(k, k->string);
    LeanTerm type = pi(k, bytes, pi(k, app(k, mono(k, pred), var(k, 0)), text));
    if (!valid || valid->params != g || valid->type != pi(k, bytes, k->prop) ||
        !ctor || ctor->kind != LD_CTOR || ctor->family != k->string || ctor->num_params ||
        ctor->fields != 2 || ctor->params != g || ctor->type != type) return 0;
    LeanProof eta = expansion(k, g, src, LE_STRUCT);
    if (!eta) return 0;
    LeanTerm head = mono(k, pack), a = projection(k, k->string, 0, src);
    LeanTerm b = projection(k, k->string, 1, src), row = result(k, eta);
    if (row != app(k, app(k, head, a), b) || !lean_has_type(k, g, row, text)) return 0;
    LeanProof field = lean_whnf(k, g, a);
    const LeanStep *read = lean_step(k, field);
    if (!read || read->why != LE_FIELD || !(read->directions & LE_FORWARD)) return 0;
    LeanTerm payload = read->b;
    if (!payload || tag(k, payload) != L_BYTES || !lean_has_type(k, g, payload, bytes)) return 0;
    LeanTerm prefix = app(k, head, payload);
    LeanProof first_arg = lean_mk_app_eq(k, g, first(k, row), prefix, lean_refl(k, g, head), field);
    if (!first_arg) return 0;
    LeanProof both = lean_mk_app_eq(k, g, row, app(k, prefix, b), first_arg, lean_refl(k, g, b));
    return both ? lean_trans(k, eta, both) : 0;
}

/* The requested closed argument can occur under several binders.
 * Rebuild only changed paths, never a body of a declaration. Each
 * entry records a conversion in the actual context, or zero for an
 * unchanged node. The traversal owns the memo for one proof graph. */
typedef struct {
    LeanTerm target;
    LeanProof witness;
    TcTermMemo paths;
} Image;

static bool image_at(LeanKernel *k, Image *r, LeanTerm g, LeanTerm t, unsigned depth, LeanProof *out) {
    *out = 0;
    if (t == r->target) {
        if (!r->witness) r->witness = text_constructor(k, t);
        if (!r->witness) return false;
        *out = g == k->nil ? r->witness : lean_mk_weaken(k, g, r->witness, true);
        return *out != 0;
    }
    LeanTag op = tag(k, t);
    if (op != L_APP && op != L_LAM) return true;
    if (depth >= 128 || r->paths.used >= 1024 || !lean_tick(k)) return false;
    uint64_t key = lean_key(g, t);
    uint32_t got = tc_memo_get(&r->paths, key);
    if (got) {
        *out = got - 1;
        return true;
    }
    LeanTerm f = first(k, t), x = op == L_APP ? second(k, t) : body_of(k, t);
    LeanTerm h = op == L_APP ? g : extend(k, g, f);
    LeanProof p = 0, q = 0;
    if ((op == L_APP && !image_at(k, r, g, f, depth+1, &p)) ||
        !image_at(k, r, h, x, depth+1, &q)) return false;
    if (p || q) {
        if (!p) p = lean_refl(k, g, f);
        if (!q) q = lean_refl(k, h, x);
        if (!p || !q) return false;
        LeanTerm u = result(k, p), v = result(k, q);
        *out = op == L_APP ? lean_mk_app_eq(k, g, t, app(k, u, v), p, q)
                           : lean_mk_binder_eq(k, LE_LAM, g, t, lam(k, u, v), p, q);
        if (!*out) return false;
    }
    return tc_memo_put(&r->paths, key, *out + 1);
}

/* No proof search runs inside the evaluator. After a stuck demand,
 * connect the input to an ordinary application and ask the unmodified
 * observation question on that application. A failed trial must not
 * report the intermediate answer as a conflict in the original goal. */
static LeanProof observe_image(LeanKernel *k, LeanTerm call, LeanTerm value, LeanTerm target) {
    uint64_t allowance = k->remaining / 8;
    if (allowance < k->attempt || !lean_is_closed(k, call)) return 0;
    LeanAttempt trial = lean_begin_attempt(k, allowance);
    Image r = {.target = target};
    LeanProof p = 0;
    bool ok = image_at(k, &r, k->nil, call, 0, &p);
    free(r.paths.slots);
    LeanTerm image = ok && p ? lean_converted(k, p, k->nil, call) : 0;
    LeanProof q = image ? lean_observation(k, k->nil, image, value) : 0;
    LeanProof out = q ? lean_trans(k, p, q) : 0;
    lean_take_observation_request(k);
    k->observed = 0;
    return lean_end_attempt(k, trial) ? 0 : out;
}

/* A call opposite a numeral or a truth value can be evaluated outright. */
static LeanProof observe(Comparison *s, LeanTerm call, LeanTerm value, const LeanDecl *head) {
    LeanKernel *k = s->k;
    if (k->status || tag(k, call) != L_APP ||
        !(tag(k, value) == L_NAT || (tag(k, value) == L_CONST && head && head->family == k->boolean))) return 0;
    /* A strictly positive base raised to any natural power cannot
     * be zero. The open recursion equations were checked when
     * arithmetic was installed. Do not construct that power. */
    if (lean_power_nonzero(k, call, value)) {
        s->conflict = LEAN_TUPLE(k, call, value);
        return 0;
    }
    LeanProof p = lean_observation(k, s->context, call, value);
    if (!p && !k->status && !k->observed && k->version->has_byte_arrays) {
        LeanTerm target = lean_take_observation_request(k);
        if (target && s->context == k->nil && lean_default_history(k) &&
            !k->checking_equations && !k->attempts && !k->graph.replay && !k->expanding)
            p = observe_image(k, call, value, target);
    }
    /* Another value settles the question as well. */
    if (!p && !k->status && k->observed && k->observed != value) s->conflict = LEAN_TUPLE(k, k->observed, value);
    return p;
}

static LeanProof current_structure(Comparison *s) {
    /* A shared function is reached by peeling off at most this
     * many arguments. same_call checks that exact common prefix. */
    if (s->similar && s->a.arity && s->a.head == s->b.head && lean_compact_search(s->k))
        return same_call(s->k, s->context, s->a.term, s->b.term, s->a.arity, 0,
                         s->a.op == L_CONST ? s->a.decl : NULL);
    return structural(s->k, s->context, s->a.term, s->b.term);
}

static LeanProof congruent(Comparison *s) {
    LeanKernel *k = s->k;
    if (k->status || clashing_fields(s, NULL)) return 0;
    if (!s->similar || !definition(s->a.decl)) return current_structure(s);
    /* Unfolding is another way, should an argument meet a limit. */
    LeanAttempt try = lean_begin_attempt(k, brief(s->a.decl) ? k->attempt : UINT64_MAX);
    LeanProof p = current_structure(s);
    return lean_end_attempt(k, try) ? 0 : p;
}

/* Ask once if the two can be proofs, after every visible redex is gone. */
static bool proof_candidates(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context;
    if (k->status || !s->unasked || (!s->a.decl && untyped_redex(k, g, &s->a)) ||
        (!s->b.decl && untyped_redex(k, g, &s->b))) return false;
    s->unasked = false;
    return proof_candidate(k, g, &s->a) && proof_candidate(k, g, &s->b);
}

/* Unfold the first of two terms if its definition goes before the other's. */
static LeanProof preferred(Comparison *s, const LeanEndpoint *a, const LeanEndpoint *b) {
    LeanKernel *k = s->k;
    return !k->status && lean_preferred(k, a->decl, a->term, b->decl, b->term) ?
        lean_step_endpoint(k, s->context, a, true) : 0;
}

typedef enum { OPEN, PROVED, MOVE, STOP } Answer;

/* A saturated data constructor exposes its fields already. Ask for
 * the other call's checked head once instead of opening the call a
 * layer at a time. Only a path to this constructor can advance the
 * comparison. Its arguments still require ordinary congruence. */
static LeanProof constructor_value(LeanKernel *k, LeanTerm g, const LeanEndpoint *x, const LeanEndpoint *target) {
    const LeanDecl *ctor = target->decl;
    if (!constructor(ctor) || !ctor->fields || !target->arity ||
        target->arity != (uint64_t)ctor->num_params + ctor->fields ||
        !lean_data_family(k, lean_find(k, ctor->family))) return 0;
    if (x->decl) {
        if (!definition(x->decl) || x->decl->arithmetic || !x->arity) return 0;
    } else if (x->op != L_PROJ && x->op != L_LET && !(x->op == L_LAM && x->arity)) return 0;
    LeanTerm call = x->term;
    LeanAttempt trial = lean_begin_attempt(k, k->attempt);
    LeanProof p = lean_whnf(k, g, call);
    if (lean_end_attempt(k, trial) || !p) return 0;
    LeanTerm v = result(k, p);
    return v && v != call && lean_root_decl(k,v) == ctor ? p : 0;
}

/* One round. What often settles a question at little cost comes first,
 * then a step at an endpoint. Neither side has a step when a term is
 * expanded. */
static Answer search(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, a = s->a.term, b = s->b.term;
    LeanProof p = a == b ? lean_refl(k, g, a) : 0;
    bool direct = k->retain_history && !k->trace && !k->checking_equations &&
                  !k->expanding && k->graph.history && k->graph.history->active;
    bool cong_tried = false, cong_failed = false;
    if (!p && direct) {
        /* Visible beta can decide an open question without inspecting
         * either argument. Keep literal observations and constructor
         * demands in the ordinary order. */
        if (k->graph.support_only && g != k->nil && (!s->a.decl || !s->b.decl)) {
            if (s->a.op == L_LAM && s->a.arity &&
                tag(k, b) != L_NAT && !constructor(s->b.decl))
                s->left = lean_step_endpoint(k, g, &s->a, false);
            if (s->b.op == L_LAM && s->b.arity &&
                tag(k, a) != L_NAT && !constructor(s->a.decl))
                s->right = lean_step_endpoint(k, g, &s->b, false);
            if (s->left || s->right) return MOVE;
        }
        if (s->similar && s->a.decl && s->a.decl == s->b.decl && (s->a.decl->kind == LD_FAMILY ||
            (constructor(s->a.decl) && lean_data_family(k, lean_find(k, s->a.decl->family))))) {
            cong_tried = true;
            p = congruent(s);
            if (p) {
                s->left = p;
                return PROVED;
            }
            if (!k->status) cong_failed = true;
        } else if ((!s->a.decl || definition(s->a.decl)) && constructor(s->b.decl)) {
            s->left = constructor_value(k, g, &s->a, &s->b);
            if (s->left) return MOVE;
        } else if ((!s->b.decl || definition(s->b.decl)) && constructor(s->a.decl)) {
            s->right = constructor_value(k, g, &s->b, &s->a);
            if (s->right) return MOVE;
        }
    }
    /* At two calls of the same definition, even an abbreviation, their arguments
     * can agree before either body is opened. Bound this first attempt,
     * since an unfolding can also discard a difficult argument. */
    if (!p && k->retain_history && !k->trace && s->similar && definition(s->a.decl) &&
        (!brief(s->a.decl) || direct) && tag(k, a) == L_APP) {
        cong_tried = true;
        LeanAttempt try = lean_begin_attempt(k, k->attempt);
        p = congruent(s);
        if (lean_end_attempt(k, try)) p = 0;
        else if (!p && !k->status) cong_failed = true;
    }
    if (!p) p = common(s,direct);
    if (!p && s->initial) p = observe(s, a, b, s->b.decl);
    if (!p && s->initial) p = lean_symm(k, observe(s, b, a, s->a.decl));
    if (!p && s->conflict) return STOP;
    if (!p && proof_candidates(s)) {
        if (s->similar && !cong_tried) {
            LeanAttempt try = lean_begin_attempt(k, k->attempt);
            p = congruent(s);
            if (!lean_end_attempt(k, try) && !p && !k->status) cong_failed = true;
        }
        if (!p) p = lean_proof_equality(k, g, a, b);
    }
    if (!p && !s->unasked && is_proof(s, a)) return STOP;
    if (!p && !s->a.decl && !s->b.decl) p = same_receiver(k, g, a, b);
    if (!p) p = visible_field(k, g, a, b);
    if (!p) p = lean_symm(k, visible_field(k, g, b, a));
    if (!p && s->similar && !cong_failed) p = congruent(s);
    if (!p) {
        if (s->a.decl && s->a.decl->arithmetic == ADD) s->left = offset(k, g, a, b);
        if (s->b.decl && s->b.decl->arithmetic == ADD) s->right = offset(k, g, b, a);
        if (s->left || s->right) return MOVE;
        if (stuck(s)) return STOP;
        /* Two whole constructor terms of a data family have no other
         * form. Eta would only ask for the same fields once more. */
        if (s->similar && s->a.decl == s->b.decl && constructor(s->a.decl) && s->a.arity == s->b.arity &&
            s->a.arity == (uint64_t)s->a.decl->num_params + s->a.decl->fields &&
            lean_data_family(k, lean_find(k, s->a.decl->family))) return STOP;
    }
    if (!p) p = expand(k, g, a, b, EXPAND_STRING, s->b.decl);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_STRING, s->a.decl));
    if (!p) {
        s->left = lean_step_endpoint(k, g, &s->a, false);
        s->right = lean_step_endpoint(k, g, &s->b, false);
        if (s->left || s->right) return MOVE;
        s->left = preferred(s, &s->a, &s->b);
        s->right = preferred(s, &s->b, &s->a);
        if (s->left || s->right) return MOVE;
        if (!s->similar) p = congruent(s);
    }
    if (!p) p = expand(k, g, a, b, EXPAND_ETA, s->b.decl);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_ETA, s->a.decl));
    if (!p) p = units(s);
    if (!p) p = expand(k, g, a, b, EXPAND_NUMBER, s->b.decl);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_NUMBER, s->a.decl));
    s->left = p;
    return p ? PROVED : OPEN;
}

LeanProof lean_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanTerm *residual) {
    LeanProof l = 0, r = 0;
    bool unasked = true;
    LeanEndpoint x = {0}, y = {0};
    while (lean_tick(k)) {
        /* When the endpoints have met syntactically, compose the
         * two issued paths. The middle identity reads no local. */
        if (a == b && (l || r) && lean_compact_search(k) &&
            (!l || lean_step_in_ctx(k, lean_step(k, l), g)) &&
            (!r || lean_step_in_ctx(k, lean_step(k, r), g))) {
            if (!r) return l;
            LeanProof back = lean_symm(k, r);
            return l ? lean_trans(k, l, back) : back;
        }
        /* The same pair may have been decided on another way. */
        if ((l || r) && !k->expanding && !k->trace) {
            LeanTerm at = g != k->nil && lean_fuse_closed_weaken(k) &&
                          lean_is_closed(k, a) && lean_is_closed(k, b) ? k->nil : g;
            LeanProof met = lean_triple_get(k, &k->graph.compared, at, a, b);
            if (!met) met = lean_symm(k, lean_triple_get(k, &k->graph.compared, at, b, a));
            if (met) return meet(k, l, met, r);
            if (k->graph.blocked.used) {
                LeanTerm no = tc_triple_get(&k->graph.blocked, at, a, b);
                if (!no) no = tc_triple_get(&k->graph.blocked, at, b, a);
                if (no) { *residual = no; return 0; }
            }
            if (at != k->nil && lean_can_strengthen(k)) {
                uint64_t decl_work = k->work - k->graph.history->work_before;
                CettaMamStrengthenMode smode = cetta_mam_strengthen_mode(
                    (CettaMamStrengthenPolicy){2048, 32768}, decl_work);
                if (smode != CETTA_MAM_STRENGTHEN_SKIP) {
                    uint32_t d = lean_unused_prefix_2(k, a, b);
                    if (d) {
                        LeanTerm g0 = lean_ancestor_ctx(k, at, d);
                        if (g0) {
                            LeanTerm a0 = 0, b0 = 0;
                            if (smode == CETTA_MAM_STRENGTHEN_FULL_UNSHIFT) {
                                a0 = lean_unshift(k, a, d);
                                b0 = a0 ? lean_unshift(k, b, d) : 0;
                            } else {
                                bool va = false, vb = false;
                                LeanTerm ha = lean_unshift_hint(k, a, d, &va);
                                LeanTerm hb = ha ? lean_unshift_hint(k, b, d, &vb) : 0;
                                if (hb && (va || lift(k, ha, d) == a) && (vb || lift(k, hb, d) == b)) {
                                    a0 = ha;
                                    b0 = hb;
                                }
                            }
                            if (b0) {
                                LeanProof eq0 = lean_compare(k, g0, a0, b0);
                                if (eq0) {
                                    LeanProof eq = lean_weaken_conv_n(k, at, a, b, eq0, d);
                                    if (eq) return meet(k, l, eq, r);
                                } else {
                                    if (!k->status) *residual = LEAN_TUPLE(k, a, b);
                                    return 0;
                                }
                            }
                        }
                    }
                }
            }
        }
        if (a != x.term) x = inspect(k, a);
        if (b != y.term) y = inspect(k, b);
        Comparison s = {.k=k, .context=g, .a=x, .b=y, .initial=!l && !r,
                        .similar=alike(&x, &y), .unasked=unasked};
        Answer answer = search(&s);
        unasked = s.unasked;
        if (answer == PROVED) return meet(k, l, s.left, r);
        if (answer != MOVE || k->status) {
            if (answer == STOP && s.conflict) *residual = s.conflict;
            else if (!k->status && (l || r)) *residual = LEAN_TUPLE(k, a, b);
            break;
        }
        if (s.left) {
            l = extend_path(k, l, s.left);
            if (!l) break;
            a = result(k, l);
        }
        if (s.right) {
            r = extend_path(k, r, s.right);
            if (!r) break;
            b = result(k, r);
        }
    }
    return 0;
}
