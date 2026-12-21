/* Interpret a search for a proof of equality. A search can return a
 * witness, request a step at either endpoint, or leave the question
 * open. The order and composition of the trials are source terms. */
#include "lean_operations.h"

typedef struct {
    LeanKernel *k;
    LeanTerm context, a, b;
    const LeanDecl *f, *h;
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

/* Try a search that may be the short way and may never end. It spends
 * part of the work that is left. Running out is not an answer: keep what
 * was proved and go on another way. */
typedef struct {
    uint64_t left, start;
    bool limited;
} Attempt;

static Attempt begin_attempt(LeanKernel *k, uint64_t size) {
    Attempt t = {.left=k->remaining, .start=k->work, .limited=size < k->remaining};
    if (t.limited) k->remaining = size;
    k->attempts += t.limited;
    return t;
}

/* Did the search end without an answer, so that another may follow? */
static bool end_attempt(LeanKernel *k, Attempt t) {
    uint64_t spent = k->work - t.start;
    k->remaining = spent < t.left ? t.left - spent : 0;
    k->attempts -= t.limited;
    if (k->status != LEAN_RESOURCE || !k->remaining ||
        !(k->limit == LEAN_TOO_LARGE || (k->limit == LEAN_SPENT && t.limited))) return false;
    k->status = LEAN_ACCEPT;
    k->reason = NULL;
    k->limit = LEAN_NO_LIMIT;
    return true;
}

static LeanProof structural(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);

/* Congruence of two calls with n arguments each, given a proof that
 * the functions agree. Never compare partial calls by themselves:
 * unfolding them could force branches that the full call discards. If
 * an argument fails, leave the saturated calls available for reduction.
 *
 * One different argument decides the question. Go through the arguments
 * in order, so that the types come before the terms, and let none of
 * them hold up the others: the allowance grows from round to round. */
static LeanProof same_call(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, uint32_t n, LeanProof p) {
    typedef struct { LeanTerm left, right; LeanProof proof; bool open; } Pair;
    Pair local[16], *spine = n <= 16 ? local : malloc(n * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "congruence spine"); return 0; }
    uint32_t m = 0, open = 0;
    for (; a != b && m < n; a = first(k, a), b = first(k, b)) {
        bool differ = second(k, a) != second(k, b);
        spine[m++] = (Pair){a, b, 0, differ};
        open += differ;
    }
    if (a == b) p = lean_refl(k, g, a);
    for (uint64_t size = k->attempt; p && open > 1; size *= 4) {
        for (uint32_t j = m; p && j; --j) {
            Pair *t = &spine[j-1];
            if (!t->open) continue;
            Attempt try = begin_attempt(k, size);
            LeanProof q = lean_compare(k, g, second(k, t->left), second(k, t->right));
            if (end_attempt(k, try)) {
                if (try.limited) continue;
                open = 1;
                break;
            }
            if (!q) p = 0;
            t->proof = q;
            t->open = false;
            --open;
        }
    }
    while (p && m) {
        Pair t = spine[--m];
        if (k->program.terms) {
            p = lean_procedure(k, LP_APP_EQ, g, t.left, t.right, p, 0);
        } else {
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
        if (k->program.terms) return lean_derive(k, LP_CONST_EQ, g, a, b);
        return lean_mk_const_eq(k, g, a, b);
    case L_SORT:
        if (k->program.terms) return lean_derive(k, LP_SORT_EQ, g, a, b);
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
            return same_call(k, g, a, b, n, structural(k, g, ha, hb));
        }
        if (k->program.terms) return lean_derive(k, LP_APP_EQ, g, a, b);
        LeanProof f = lean_compare(k, g, x, y);
        if (!f) return 0;
        LeanProof arg = lean_compare(k, g, second(k, a), second(k, b));
        return arg ? lean_mk_app_eq(k, g, a, b, f, arg) : 0;
    }
    case L_PI: case L_LAM: {
        if (k->program.terms) return lean_derive(k, op == L_PI ? LP_PI_EQ : LP_LAM_EQ, g, a, b);
        LeanProof d = lean_compare(k, g, x, y);
        if (!d) return 0;
        LeanProof body = lean_compare(k, extend(k, g, x), body_of(k, a), body_of(k, b));
        if (!body) return 0;
        return lean_mk_binder_eq(k, op == L_LAM ? LE_LAM : LE_PI, g, a, b, d, body);
    }
    case L_PROJ: {
        if (k->program.terms) return lean_derive(k, LP_FIELD_EQ, g, a, b);
        if (x != y || second(k, a) != second(k, b)) return 0;
        LeanProof obj = lean_compare(k, g, third(k, a), third(k, b));
        return obj ? lean_mk_proj_eq(k, g, a, b, obj) : 0;
    }
    default: return 0;
    }
}

LeanProof lean_proof_equality(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (k->program.terms) return lean_derive(k, LP_IRREL, g, a, b);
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
    return result(k, p);
}

/* Has this term been typed by a proposition? Two proofs agree exactly
 * when their propositions do, so nothing is left to learn from the
 * proofs after that comparison. */
static bool is_proof(Comparison *s, LeanTerm a) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, type = known_type(k, g, a), sort = known_type(k, g, type);
    if (sort && tag(k, sort) != L_SORT) sort = result(k, lean_whnf(k, g, sort));
    if (!sort || tag(k, sort) != L_SORT || !lean_level_eq(k, first(k, sort), k->zero)) return false;
    LeanTerm other = known_type(k, g, a == s->a ? s->b : s->a);
    if (other && k->graph.blocked.used) {
        LeanTerm bg = (g != k->nil && lean_is_closed(k, type) && lean_is_closed(k, other)) ? k->nil : g;
        s->conflict = tc_triple_get(&k->graph.blocked, bg, type, other);
        if (!s->conflict && bg != g) s->conflict = tc_triple_get(&k->graph.blocked, g, type, other);
    }
    return true;
}

/* A visible redex can discard what it is applied to. Make the step first,
 * unless the redex has been typed before. */
static bool untyped_redex(LeanKernel *k, LeanTerm g, LeanTerm a) {
    uint32_t n;
    LeanTag head = tag(k, lean_spine(k, a, &n));
    if (head != L_LET && (head != L_LAM || !n)) return false;
    if (tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) g = k->nil;
    return !known_type(k, g, a) && !lean_memo_get(k, &k->graph.reusable, a);
}

static LeanProof unfold(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (k->program.terms) return lean_derive(k, LP_DELTA, g, a, 0);
    return lean_mk_delta(k, g, a);
}

static LeanProof expansion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanQuestion q) {
    if (k->program.terms) return lean_derive(k, q, g, a, 0);
    if (q == LP_UNPACK) return lean_computation(k, LE_LITERAL, g, a, 0, 0);
    LeanProof p = lean_expose(k, lean_infer(k, g, a), q == LP_ETA ? L_PI : L_NONE);
    if (!p) return 0;
    if (q == LP_STRUCT) return lean_computation(k, LE_STRUCT, g, a, p, 0);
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
static bool similar(LeanKernel *k, const LeanDecl *f, LeanTerm a, const LeanDecl *h, LeanTerm b) {
    if (tag(k, a) != tag(k, b) || tag(k, a) == L_PROJ) return false;
    if (tag(k, a) != L_APP) return true;
    if (!f || f != h || f->kind == LD_REC) return false;
    uint32_t m, n;
    lean_spine(k, a, &m);
    lean_spine(k, b, &n);
    return m == n;
}

static LeanProof common(Comparison *s) {
    LeanKernel *k = s->k;
    if (!definition(s->f) || !definition(s->h)) return 0;
    if (k->program.terms) {
        LeanProof l = unfold(k, s->context, s->a);
        if (l && result(k, l) == s->b) return l;
        LeanProof r = unfold(k, s->context, s->b);
        if (r && result(k, r) == s->a) return lean_symm(k, r);
        if (l && r && result(k, l) == result(k, r)) return lean_trans(k, l, lean_symm(k, r));
        if (s->similar && s->f == s->h && selects(k, result(k, l), result(k, r))) s->similar = false;
        if (s->initial && s->similar && l && r && tag(k, s->a) == L_APP) {
            Attempt try = begin_attempt(k, k->attempt);
            LeanProof out = 0;
            while (l && r && lean_tick(k)) {
                LeanTerm x = result(k, l), y = result(k, r);
                const LeanDecl *next = lean_root_decl(k, x);
                if (!definition(next) || next != lean_root_decl(k, y)) break;
                l = extend_path(k, l, unfold(k, s->context, x));
                r = extend_path(k, r, unfold(k, s->context, y));
                if (l && r && result(k, l) == result(k, r)) {
                    out = lean_trans(k, l, lean_symm(k, r));
                    break;
                }
            }
            if (!end_attempt(k, try)) return out;
        }
        return 0;
    }
    LeanTerm la = lean_unfold(k, s->a);
    if (la == s->b) return unfold(k, s->context, s->a);
    LeanTerm rb = lean_unfold(k, s->b);
    if (rb == s->a) return lean_symm(k, unfold(k, s->context, s->b));
    if (la && la == rb) {
        LeanProof l = unfold(k, s->context, s->a);
        LeanProof r = unfold(k, s->context, s->b);
        return l && r ? lean_trans(k, l, lean_symm(k, r)) : 0;
    }
    if (s->similar && s->f == s->h && la && rb && selects(k, la, rb)) s->similar = false;
    if (s->initial && s->similar && la && rb && tag(k, s->a) == L_APP) {
        Attempt try = begin_attempt(k, k->attempt);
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
            LeanProof l = unfold(k, s->context, s->a);
            LeanProof r = unfold(k, s->context, s->b);
            for (unsigned i = 0; l && r && i < steps; ++i) {
                l = extend_path(k, l, unfold(k, s->context, xs[i]));
                r = extend_path(k, r, unfold(k, s->context, ys[i]));
            }
            if (l && r && result(k, l) == result(k, r))
                out = lean_trans(k, l, lean_symm(k, r));
        } else if (steps == 32 && x && y && !k->status) {
            LeanProof l = unfold(k, s->context, s->a);
            LeanProof r = unfold(k, s->context, s->b);
            for (unsigned i = 0; l && r && i < steps; ++i) {
                l = extend_path(k, l, unfold(k, s->context, xs[i]));
                r = extend_path(k, r, unfold(k, s->context, ys[i]));
            }
            while (l && r && lean_tick(k)) {
                LeanTerm cx = result(k, l), cy = result(k, r);
                const LeanDecl *next = lean_root_decl(k, cx);
                if (!definition(next) || next != lean_root_decl(k, cy)) break;
                l = extend_path(k, l, unfold(k, s->context, cx));
                r = extend_path(k, r, unfold(k, s->context, cy));
                if (l && r && result(k, l) == result(k, r)) {
                    out = lean_trans(k, l, lean_symm(k, r));
                    break;
                }
            }
        }
        if (!end_attempt(k, try)) return out;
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
        const LeanDecl *f = lean_root_decl(k, x), *h = lean_root_decl(k, y);
        LeanProof p = 0;
        if (x == y || (definition(f) && tag(k, x) == L_APP && similar(k, f, x, h, y))) {
            Attempt try = begin_attempt(k, brief(f) ? k->attempt / 16 : UINT64_MAX);
            p = structural(k, g, x, y);
            if (end_attempt(k, try)) p = 0;
        } else if (!f && !h) p = selection(k, g, x, y);
        if (p) {
            LeanProof obj = meet(k, l, p, r);
            if (!obj) return 0;
            p = u == v ? lean_refl(k, g, u) :
                k->program.terms ? lean_procedure(k, LP_REBUILD, g, u, 0, obj, 0) :
                                   lean_mk_proj_eq(k, g, u, v, obj);
            return same_call(k, g, a, b, n, p);
        }
        /* Look through local names before evaluating either record. In
         * particular, a let alias can denote an entire recursive call. */
        LeanProof a_step = local_value(k, g, x), b_step = local_value(k, g, y);
        if (!a_step && !b_step) {
            if (definition(f) && (!definition(h) || f->height >= h->height)) a_step = unfold(k, g, x);
            if (definition(h) && (!definition(f) || h->height >= f->height)) b_step = unfold(k, g, y);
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

/* Evaluating the record is the other way to compare two calls. Each of
 * the two can be far longer than the other. */
static LeanProof same_receiver(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (tag(k, a) == L_PROJ) return selection(k, g, a, b);
    if (tag(k, a) != L_APP || tag(k, b) != L_APP) return 0;
    Attempt try = begin_attempt(k, k->attempt);
    LeanProof p = selection(k, g, a, b);
    return end_attempt(k, try) ? 0 : p;
}

/* A nested projection of a constructor can be compared using its field.
 * Establishing the type of the whole dependent tuple first may force
 * all the sibling fields and their proofs. */
static LeanProof visible_field(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (tag(k, a) != L_PROJ) return 0;
    LeanTerm obj = third(k, a);
    while (tag(k, obj) == L_PROJ) obj = third(k, obj);
    if (!constructor(lean_root_decl(k, obj))) return 0;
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
    if (!p) return 0;
    return k->program.terms ? lean_procedure(k, LP_OFFSET, g, a, 0, p, 0)
                            : lean_computation(k, LE_OFFSET, g, a, p, 0);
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
static bool proof_candidate(LeanKernel *k, LeanTerm g, LeanTerm x, const LeanDecl *head) {
    if (!ordinary(k, x) || tag(k, x) == L_NAT || tag(k, x) == L_STRING || tag(k, x) == L_BYTES) return false;
    if (k->retain_history && !k->trace) {
        uint32_t n;
        LeanTerm raw = lean_spine(k, x, &n);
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
                    if (!n && tag(k, part(k, ctor->field_levels, slot)) == L_SUCC) return false;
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

static LeanProof expand(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b,
                        unsigned method, const LeanDecl *h) {
    LeanQuestion question;
    switch (method) {
    case EXPAND_STRING:
        if ((tag(k, a) != L_STRING && tag(k, a) != L_BYTES) || tag(k, b) == tag(k, a)) return 0;
        question = LP_UNPACK;
        break;
    case EXPAND_NUMBER:
        if (tag(k, a) != L_NAT || !constructor(h) || h->family != k->nat) return 0;
        question = LP_UNPACK;
        break;
    default:
        if (tag(k, a) == L_LAM || (tag(k, b) != L_LAM && !constructor(h))) return 0;
        question = tag(k, b) == L_LAM ? LP_ETA : LP_STRUCT;
        break;
    }
    LeanProof p = expansion(k, g, a, question);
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
static LeanProof by_parts(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanQuestion question) {
    LeanProof l = expansion(k, g, a, question);
    if (!l) return 0;
    LeanProof r = expansion(k, g, b, question);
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
static bool waits(LeanKernel *k, const LeanDecl *d, LeanTerm a) {
    if (!d || (d->kind != LD_CTOR && d->kind != LD_REC)) return false;
    uint32_t n;
    lean_spine(k, a, &n);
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
    LeanTerm g = s->context, a = s->a, b = s->b;
    if (!ordinary(k, a) || !ordinary(k, b)) return 0;
    if (!k->version->extended_eta) {
        /* Compare partially applied constructors pointwise. This
         * path uses ordinary function and record eta at each step. */
        if ((constructor(s->f) && waits(k, s->f, a)) || (constructor(s->h) && waits(k, s->h, b)))
            return by_parts(k, g, a, b, LP_ETA);
        if (constructor(s->f) || constructor(s->h)) return 0;
        LeanProof l = expansion(k, g, a, LP_STRUCT);
        if (!l) return 0;
        const LeanDecl *ctor = lean_root_decl(k, result(k, l));
        if (!ctor || ctor->fields) return 0;
        LeanProof r = expansion(k, g, b, LP_STRUCT);
        if (!r || lean_root_decl(k, result(k, r)) != ctor) return 0;
        return meet(k, l, lean_compare(k, g, result(k, l), result(k, r)), r);
    }
    if (waits(k, s->f, a) || waits(k, s->h, b)) return by_parts(k, g, a, b, LP_ETA);
    if (constructor(s->f) || constructor(s->h)) return 0;
    LeanProof p = lean_expose(k, lean_infer(k, g, a), L_NONE);
    if (!p || !single_valued(k, g, result(k, p))) return 0;
    LeanTerm type = result(k, p), outer = first(k, g);
    if (a == var(k, 1) && b == var(k, 0) && tag(k, outer) == L_SCOPE &&
        type == lift(k, second(k, outer), 2) && g == extend_twice(k, first(k, outer), second(k, outer)))
        return by_parts(k, g, a, b, tag(k, type) == L_PI ? LP_ETA : LP_STRUCT);
    if (tc_locally_closed(k->terms, type) == TC_DECIDED_ADMITTED) outer = k->nil;
    else outer = g;
    LeanProof same = lean_compare(k, extend_twice(k, outer, type), var(k, 1), var(k, 0));
    if (!same) return 0;
    LeanProof q = lean_check(k, g, b, type);
    return q ? PROVE(LE_UNIQUE, g, a, b, p, q, same) : 0;
}

static bool stuck(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, x = s->a, y = s->b;
    if (lean_clash(k, x, y, &s->conflict)) return true;
    /* Once comparison of the bases has failed, peeling identical
     * numerals can only repeat that comparison. Leave it undecided. */
    if (s->similar && lean_is_addition(k, x) && same_offset(k, x, y) &&
        tag(k, result(k, lean_whnf(k, g, second(k, x)))) == L_NAT) return true;
    if (lean_is_addition(k, x) && first(k, x) == first(k, y)) {
        LeanTerm a = result(k, lean_whnf(k, g, second(k, x)));
        LeanTerm b = result(k, lean_whnf(k, g, second(k, y)));
        if (tag(k, a) == L_NAT && tag(k, b) == L_NAT && a != b) {
            s->conflict = LEAN_TUPLE(k, a, b);
            return true;
        }
    }
    return lean_blocked_case(k, g, s->f, x, s->h, y) || lean_blocked_case(k, g, s->h, y, s->f, x);
}

static uint32_t operation(Comparison *s, unsigned op, LeanTerm u, LeanTerm v) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context;
    if (k->status) return 0;
    const LeanDecl *f = s->a == u ? s->f : s->h, *h = s->b == v ? s->h : s->f;
    switch (op) {
    case IDENTICAL: return u == v ? lean_refl(k, g, u) : 0;
    case COMMON_DEF: return common(s);
    case OBSERVE: {
        if (!s->initial || tag(k, u) != L_APP ||
            !(tag(k, v) == L_NAT || (tag(k, v) == L_CONST && h && h->family == k->boolean))) return 0;
        /* A strictly positive base raised to any natural power cannot
         * be zero. The open recursion equations were checked when
         * arithmetic was installed. Do not construct that power. */
        if (lean_power_nonzero(k, u, v)) {
            s->conflict = LEAN_TUPLE(k, u, v);
            return 0;
        }
        LeanProof p = lean_observation(k, g, u, v);
        /* Another value settles the question as well. */
        if (!p && !k->status && k->observed && k->observed != v) s->conflict = LEAN_TUPLE(k, k->observed, v);
        return p;
    }
    case REDUCE_OFFSET: return offset(k, g, u, v);
    case SAME_RECEIVER: return same_receiver(k, g, u, v);
    case VISIBLE_FIELD: return visible_field(k, g, u, v);
    case SIMILAR: return s->similar;
    case DISSIMILAR: return !s->similar;
    case CONGRUENT: {
        if (lean_clash(k, u, v, NULL)) return 0;
        if (!s->similar || !definition(f)) return structural(k, g, u, v);
        /* Unfolding is another way, should an argument meet a limit. */
        Attempt try = begin_attempt(k, brief(f) ? k->attempt : UINT64_MAX);
        LeanProof p = structural(k, g, u, v);
        return end_attempt(k, try) ? 0 : p;
    }
    case PROOF_CANDIDATE:
        if (!s->unasked || untyped_redex(k, g, u) || untyped_redex(k, g, v)) return 0;
        s->unasked = false;
        return proof_candidate(k, g, u, f) && proof_candidate(k, g, v, h);
    case PROOF_EQUALITY: return lean_proof_equality(k, g, u, v);
    case INCOMPATIBLE: return stuck(s);
    case PREFERRED: return lean_preferred(k, f, u, h, v) ? lean_head_step(k, g, u, true, NULL) : 0;
    case EXPAND_STRING: case EXPAND_NUMBER: case EXPAND_ETA: return expand(k, g, u, v, op, h);
    case UNIT_EQUALITY: return units(s);
    default: return lean_fail(k, LEAN_FAULT, "conversion trial");
    }
}

static uint32_t trial(Comparison *s, TcTerm term) {
    LeanKernel *k = s->k;
    const CettaProofProgram *p = &k->program;
    if (k->status) return 0;
    unsigned op = proof_op(p, term);
    if (op == X) return s->a;
    if (op == Y) return s->b;
    if (op == ATTEMPT) {
        Attempt try = begin_attempt(k, k->attempt);
        uint32_t found = trial(s, proof_arg(p, term, 0));
        end_attempt(k, try);
        return found;
    }
    uint32_t u = trial(s, proof_arg(p, term, 0));
    if (op == FIRST) return u ? u : trial(s, proof_arg(p, term, 1));
    if (!u) return 0;
    if (op == GIVEN) return trial(s, proof_arg(p, term, 1));
    if (op == REVERSE) return lean_symm(k, u);
    if (op == WHNF) return lean_whnf(k, s->context, u);
    if (op == PRINCIPAL) return lean_head_step(k, s->context, u, false, NULL);
    if (op == IS_PROOF) return !s->unasked && is_proof(s, u);
    uint32_t v = trial(s, proof_arg(p, term, 1));
    if (!v) return 0;
    return operation(s, op, u, v);
}

typedef enum { OPEN, PROVED, MOVE, STOP } Answer;

static Answer ask(Comparison *s, TcTerm term) {
    const CettaProofProgram *p = &s->k->program;
    TcTerm first = proof_arg(p, term, 0);
    switch (proof_op(p, term)) {
    case EARLIER: {
        Answer a = ask(s, first);
        if (a != OPEN) return a;
        return s->conflict ? STOP : ask(s, proof_arg(p, term, 1));
    }
    case SOLVE:
        s->left = trial(s, first);
        return s->left ? PROVED : OPEN;
    case ADVANCE:
        s->left = trial(s, first);
        s->right = trial(s, proof_arg(p, term, 1));
        return s->left || s->right ? MOVE : OPEN;
    case STUCK: return trial(s, first) ? STOP : OPEN;
    default: lean_fail(s->k, LEAN_FAULT, "conversion search"); return STOP;
    }
}

/* The native strategy calls the same operations directly. The
 * authored strategies can choose a different order with Earlier. */
static Answer direct(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, a = s->a, b = s->b;
    LeanProof p = a == b ? lean_refl(k, g, a) : 0;
    /* At two calls of the same ordinary definition, their arguments
     * can agree before either body is opened. Bound this first attempt,
     * since an unfolding can also discard a difficult argument. */
    if (!p && k->retain_history && !k->trace && s->similar && definition(s->f) &&
        !brief(s->f) && tag(k, a) == L_APP) {
        Attempt try = begin_attempt(k, k->attempt);
        p = operation(s, CONGRUENT, a, b);
        if (end_attempt(k, try)) p = 0;
    }
    if (!p) p = common(s);
    if (!p && s->initial) p = operation(s, OBSERVE, a, b);
    if (!p && s->initial) p = lean_symm(k, operation(s, OBSERVE, b, a));
    if (!p && s->conflict) return STOP;
    if (!p && operation(s, PROOF_CANDIDATE, a, b)) {
        if (s->similar) {
            Attempt try = begin_attempt(k, k->attempt);
            p = operation(s, CONGRUENT, a, b);
            end_attempt(k, try);
        }
        if (!p) p = lean_proof_equality(k, g, a, b);
    }
    if (!p && !s->unasked && is_proof(s, a)) return STOP;
    if (!p) p = same_receiver(k, g, a, b);
    if (!p) p = visible_field(k, g, a, b);
    if (!p) p = lean_symm(k, visible_field(k, g, b, a));
    if (!p && s->similar) p = operation(s, CONGRUENT, a, b);
    if (!p) {
        s->left = offset(k, g, a, b);
        s->right = offset(k, g, b, a);
        if (s->left || s->right) return MOVE;
        if (stuck(s)) return STOP;
    }
    if (!p) p = expand(k, g, a, b, EXPAND_STRING, s->h);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_STRING, s->f));
    if (!p) {
        s->left = lean_head_step(k, g, a, false, NULL);
        s->right = lean_head_step(k, g, b, false, NULL);
        if (s->left || s->right) return MOVE;
        s->left = operation(s, PREFERRED, a, b);
        s->right = operation(s, PREFERRED, b, a);
        if (s->left || s->right) return MOVE;
        if (!s->similar) p = operation(s, CONGRUENT, a, b);
    }
    if (!p) p = expand(k, g, a, b, EXPAND_ETA, s->h);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_ETA, s->f));
    if (!p) p = units(s);
    if (!p) p = expand(k, g, a, b, EXPAND_NUMBER, s->h);
    if (!p) p = lean_symm(k, expand(k, g, b, a, EXPAND_NUMBER, s->f));
    s->left = p;
    return p ? PROVED : OPEN;
}

LeanProof lean_conversion(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, LeanTerm *residual) {
    LeanProof l = 0, r = 0;
    bool unasked = true;
    while (lean_tick(k)) {
        const LeanDecl *f = lean_root_decl(k, a), *h = lean_root_decl(k, b);
        Comparison s = {.k=k, .context=g, .a=a, .b=b, .f=f, .h=h, .initial=!l && !r,
                        .similar=similar(k, f, a, h, b), .unasked=unasked};
        Answer answer = k->program.terms ? ask(&s, k->program.answers[LP_DEF_EQ]) : direct(&s);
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
