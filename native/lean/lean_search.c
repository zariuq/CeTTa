/* Interpret a search for a proof of equality. A search can return a
 * witness, request a step at either endpoint, or leave the question
 * open. The order and composition of the trials are source terms. */
#include "lean_operations.h"

typedef struct {
    LeanKernel *k;
    LeanTerm context, a, b;
    const LeanDecl *f, *h;
    LeanProof left, right;
    bool initial, similar, head_first;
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
        if (p) p = PROVE(LE_APP, g, frame.a, frame.b, common, p);
    }
    free(frames);
    return p;
}

/* Try congruence along the common spine. If an argument fails, leave
 * the original, saturated applications available for reduction. Unfolding
 * a partial function first can force branches the full call discards. */
static LeanProof same_definition(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b, uint32_t n) {
    typedef struct { LeanTerm left, right; } Pair;
    Pair local[16], *spine = n <= 16 ? local : malloc(n * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "congruence spine"); return 0; }
    uint32_t m = 0;
    while (a != b && m < n) {
        spine[m++] = (Pair){a, b};
        a = first(k, a);
        b = first(k, b);
    }
    LeanProof p = a == b ? lean_refl(k, g, a) : 0;
    while (p && m) {
        Pair t = spine[--m];
        if (k->program.terms) {
            p = lean_procedure(k, LP_APP_EQ, g, t.left, t.right, p, 0);
        } else {
            LeanProof q = lean_compare(k, g, second(k, t.left), second(k, t.right));
            p = q ? PROVE(LE_APP, g, t.left, t.right, p, q) : 0;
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
        return x == y && lean_levels_eq(k, second(k, a), second(k, b))
            ? PROVE(LE_CONST, g, a, b, 0) : 0;
    case L_SORT:
        if (k->program.terms) return lean_derive(k, LP_SORT_EQ, g, a, b);
        return lean_level_eq(k, x, y) ? PROVE(LE_SORT, g, a, b, 0) : 0;
    case L_APP: {
        /* When two eliminators are stuck, compare the scrutinees
         * before searching for equalities between their branches. */
        uint32_t m, n;
        LeanTerm ha = lean_spine(k, a, &m), hb = lean_spine(k, b, &n);
        if (x == y && tag(k, ha) == L_VAR && !lean_lookup(k, g, index_of(k, first(k, ha)), true))
            return neutral_chain(k, g, a, b);
        if (m == n && ha == hb && tag(k, ha) == L_CONST) {
            const LeanDecl *d = lean_find(k, first(k, ha));
            if (d && d->kind == LD_REC && n == d->num_params+d->motives+d->minors+d->indices+1 &&
                second(k, a) != second(k, b) && !lean_compare(k, g, second(k, a), second(k, b)))
                return 0;
            if (d && d->kind == LD_DEF && x != y) return same_definition(k, g, a, b, n);
        }
        if (k->program.terms) return lean_derive(k, LP_APP_EQ, g, a, b);
        LeanProof f = lean_compare(k, g, x, y);
        if (!f) return 0;
        LeanProof arg = lean_compare(k, g, second(k, a), second(k, b));
        return arg ? PROVE(LE_APP, g, a, b, f, arg) : 0;
    }
    case L_PI: case L_LAM: {
        if (k->program.terms) return lean_derive(k, op == L_PI ? LP_PI_EQ : LP_LAM_EQ, g, a, b);
        LeanProof d = lean_compare(k, g, x, y);
        if (!d) return 0;
        LeanProof body = lean_compare(k, extend(k, g, x), body_of(k, a), body_of(k, b));
        if (!body) return 0;
        return PROVE(op == L_LAM ? LE_LAM : LE_PI, g, a, b, d, body);
    }
    case L_PROJ: {
        if (k->program.terms) return lean_derive(k, LP_FIELD_EQ, g, a, b);
        if (x != y || second(k, a) != second(k, b)) return 0;
        LeanProof obj = lean_compare(k, g, third(k, a), third(k, b));
        return obj ? PROVE(LE_PROJ, g, a, b, obj) : 0;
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
    return eq ? PROVE(LE_IRREL, g, a, b, p, q, eq, prop) : 0;
}

static LeanProof unfold(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (k->program.terms) return lean_derive(k, LP_DELTA, g, a, 0);
    LeanTerm b = lean_unfold(k, a);
    return b && b != a ? PROVE(LE_DELTA, g, a, b, 0) : 0;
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
    if (!rec || rec->kind != LD_REC || !lean_saturated(rec, m)) return false;
    const LeanDecl *family = lean_find(k, rec->family);
    return family && !family->recursive &&
           constructor(lean_root_decl(k, second(k, a))) &&
           constructor(lean_root_decl(k, second(k, b)));
}

static LeanProof common(Comparison *s) {
    LeanKernel *k = s->k;
    if (!definition(s->f) || !definition(s->h)) return 0;
    LeanProof l = unfold(k, s->context, s->a);
    if (l && result(k, l) == s->b) return l;
    LeanProof r = unfold(k, s->context, s->b);
    if (r && result(k, r) == s->a) return lean_symm(k, r);
    if (l && r && result(k, l) == result(k, r)) return lean_trans(k, l, lean_symm(k, r));
    if (s->similar && s->f == s->h) {
        /* A higher-order definition may discard its last function.
         * Comparing two different bodies here can unfold a recursive
         * call under every binder. Let the caller reduce first. A stuck
         * call still has the later congruence trial. */
        s->head_first = tag(k, s->a) == L_APP && second(k, s->a) != second(k, s->b) &&
            tag(k, second(k, s->a)) == L_LAM && tag(k, second(k, s->b)) == L_LAM;
        if (s->head_first || selects(k, result(k, l), result(k, r))) s->similar = false;
    }
    return 0;
}

/* A projection need only compute its selected field. Stop this
 * inexpensive receiver comparison before traversing constructor data. */
static LeanProof same_receiver(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (tag(k, a) != L_PROJ || tag(k, b) != L_PROJ || first(k, a) != first(k, b) ||
        second(k, a) != second(k, b)) return 0;
    LeanTerm x = third(k, a), y = third(k, b);
    LeanProof l = 0, r = 0;
    while (lean_tick(k)) {
        const LeanDecl *f = lean_root_decl(k, x), *h = lean_root_decl(k, y);
        if (x == y || (f == h && definition(f) && tag(k, x) == L_APP)) {
            LeanProof p = structural(k, g, x, y);
            if (p) {
                LeanProof obj = meet(k, l, p, r);
                if (!obj) return 0;
                return k->program.terms ? lean_procedure(k, LP_REBUILD, g, a, 0, obj, 0)
                                        : PROVE(LE_PROJ, g, a, b, obj);
            }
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

/* Looking for a proof-irrelevance witness requires inferring both
 * endpoints. Skip this trial when the declared codomain already exposes
 * a sort or a data family. A dependent result stays undecided. */
static bool proof_candidate(LeanKernel *k, LeanTerm x, const LeanDecl *head) {
    if (!ordinary(k, x) || tag(k, x) == L_NAT || tag(k, x) == L_STRING) return false;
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
        if (tag(k, a) != L_STRING || tag(k, b) == L_STRING) return 0;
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
    LeanProof q = method == EXPAND_STRING && first(k, v) != first(k, b)
                ? lean_compare(k, g, v, b) : structural(k, g, v, b);
    return lean_trans(k, p, q);
}

static LeanProof units(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context;
    if (constructor(s->f) || constructor(s->h) ||
        !ordinary(k, s->a) || !ordinary(k, s->b)) return 0;
    LeanProof l = expansion(k, g, s->a, LP_STRUCT);
    if (!l) return 0;
    const LeanDecl *ctor = lean_root_decl(k, result(k, l));
    if (!ctor || ctor->fields) return 0;
    LeanProof r = expansion(k, g, s->b, LP_STRUCT);
    if (!r || lean_root_decl(k, result(k, r)) != ctor) return 0;
    return meet(k, l, lean_compare(k, g, result(k, l), result(k, r)), r);
}

static bool closed_numbers(const Comparison *s);

static bool stuck(Comparison *s) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context, x = s->a, y = s->b;
    if (lean_clash(k, x, y, &s->conflict)) return true;
    if (tag(k, x) == L_CONST && tag(k, y) == L_CONST) {
        s->conflict = lean_separate(k, s->f, s->h);
        if (s->conflict) return true;
    }
    if (closed_numbers(s)) {
        LeanTerm a = result(k, lean_whnf(k, g, x)), b = result(k, lean_whnf(k, g, y));
        if (tag(k, a) == L_NAT && tag(k, b) == L_NAT && a != b) {
            s->conflict = LEAN_TUPLE(k, a, b);
            return true;
        }
    }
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

/* Different inputs to the same numerical operation can compute to
 * the same value. Reducing both closed calls avoids comparing large
 * recursive bodies after argument congruence has failed. */
static bool closed_numbers(const Comparison *s) {
    LeanKernel *k = s->k;
    if (!s->initial || s->context != k->nil || s->f != s->h || !definition(s->f)) return false;
    LeanTerm type = s->f->type, a = s->a, b = s->b, n = mono(k, k->nat);
    if (tag(k, type) != L_PI) return false;
    while (tag(k, type) == L_PI) {
        if (domain(k, type) != n || tag(k, a) != L_APP || tag(k, b) != L_APP) return false;
        type = body_of(k, type);
        a = first(k, a);
        b = first(k, b);
    }
    return type == n && a == b;
}

static LeanProof meet_heads(LeanKernel *k, LeanProof p, LeanProof q) {
    return p && q && result(k, p) == result(k, q) ? lean_trans(k, p, lean_symm(k, q)) : 0;
}

static uint32_t operation(Comparison *s, unsigned op, LeanTerm u, LeanTerm v) {
    LeanKernel *k = s->k;
    LeanTerm g = s->context;
    if (k->status) return 0;
    const LeanDecl *f = s->a == u ? s->f : s->h, *h = s->b == v ? s->h : s->f;
    switch (op) {
    case IDENTICAL: return u == v ? lean_refl(k, g, u) : 0;
    case COMMON_DEF: return common(s);
    case OBSERVE:
        if (s->initial && tag(k, u) == L_APP &&
            (tag(k, v) == L_NAT || (tag(k, v) == L_CONST && h && h->family == k->boolean)))
            return lean_observation(k, g, u, v);
        return 0;
    case REDUCE_OFFSET: return offset(k, g, u, v);
    case SAME_RECEIVER: return same_receiver(k, g, u, v);
    case VISIBLE_FIELD: return visible_field(k, g, u, v);
    case SIMILAR: return s->similar;
    case DISSIMILAR: return !s->similar;
    case CONGRUENT: return lean_clash(k, u, v, NULL) ? 0 : structural(k, g, u, v);
    case CLOSED_NUMBERS: return closed_numbers(s);
    case MEET_HEADS: return meet_heads(k, u, v);
    case PROOF_CANDIDATE:
        return s->initial && proof_candidate(k, u, f) && proof_candidate(k, v, h);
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
    uint32_t u = trial(s, proof_arg(p, term, 0));
    if (op == FIRST) return u ? u : trial(s, proof_arg(p, term, 1));
    if (!u) return 0;
    if (op == GIVEN) return trial(s, proof_arg(p, term, 1));
    if (op == REVERSE) return lean_symm(k, u);
    if (op == WHNF) return lean_whnf(k, s->context, u);
    if (op == PRINCIPAL) return lean_head_step(k, s->context, u, false, NULL);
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
        return a == OPEN ? ask(s, proof_arg(p, term, 1)) : a;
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
    LeanProof p = a == b ? lean_refl(k, g, a) : common(s);
    if (!p && s->initial) p = operation(s, OBSERVE, a, b);
    if (!p && s->initial) p = lean_symm(k, operation(s, OBSERVE, b, a));
    if (!p) {
        s->left = offset(k, g, a, b);
        s->right = offset(k, g, b, a);
        if (s->left || s->right) return MOVE;
        p = same_receiver(k, g, a, b);
    }
    if (!p) p = visible_field(k, g, a, b);
    if (!p) p = lean_symm(k, visible_field(k, g, b, a));
    if (!p && s->similar) p = operation(s, CONGRUENT, a, b);
    if (!p && closed_numbers(s)) {
        LeanProof x = lean_whnf(k, g, a);
        if (x) p = meet_heads(k, x, lean_whnf(k, g, b));
    }
    if (!p && operation(s, PROOF_CANDIDATE, a, b)) p = lean_proof_equality(k, g, a, b);
    if (!p && stuck(s)) return STOP;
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
    bool head_first = false;
    while (lean_tick(k)) {
        const LeanDecl *f = lean_root_decl(k, a), *h = lean_root_decl(k, b);
        bool alike = tag(k, a) == tag(k, b) && tag(k, a) != L_PROJ && (tag(k, a) != L_APP ||
                     (f && f == h && f->kind != LD_REC) || first(k, a) == first(k, b));
        /* Retain the demand through intervening definitions such as
         * conditionals. A recursive comparison starts its own demand. */
        Comparison s = {.k=k, .context=g, .a=a, .b=b, .f=f, .h=h, .initial=!l && !r,
                        .similar=alike && !head_first, .head_first=head_first};
        Answer answer = k->program.terms ? ask(&s, k->program.answers[LP_DEF_EQ]) : direct(&s);
        head_first = s.head_first;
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
