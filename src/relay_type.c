#include "relay_type.h"
#include "tmetta_internal.h"
#include "space_type_evidence.h"
#include "eval.h"
#include "big_integer.h"
#include "abt_places.h"
#include "native/dependent/arguments.h"
#include "native/dependent/checked_term.h"
#include "native/mam/cetta_mam_place_head.h"
#include "native/mam/cetta_mam_read_memo.h"
#include "native/mam/cetta_mam_sym_relation.h"
#include "native/mam/cetta_mam_context_strengthen.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* Bidirectional typing over the same ABTs the Transform machine activates.
 * Types are checked before conversion. There is no call to the evaluator
 * or to a user equation during definitional reduction. */

typedef struct Local {
    Atom *domain; /* in the context before this binder */
    const struct Local *outer;
} Local;

/* The universes are parameters of the recursor and based eliminator.
 * A large sort alone need not use either. An installed definition keeps
 * the requirements of its type and its body, even when opaque. */
typedef struct {
    int64_t recursion, carrier, motive;
    const char *extension;
} Requirements;

typedef struct Defined {
    Atom *name, *annotated;
    bool opaque, mentioned, opened, required;
    Requirements needs;
    struct Defined *older;
} Defined;

typedef enum { READ_NORMAL, READ_ELABORATE, READ_INFER, READ_CHECK, READ_SHAPE, READ_COUNT } ReadOp;

enum { CONV_INTERN_MAX = 8192u };

typedef struct {
    Atom **atoms;
    uint32_t *hashes;
    uint32_t *buckets; /* 1-based IDs into atoms/hashes, power-of-two cap */
    size_t cap, count;
} ConvIntern;

typedef struct {
    CettaMamReadMemo ops[READ_COUNT];
    CettaMamReadClock dependencies;
    CettaMamReadClock names;  /* Even a discarded trial can allocate a name. */
    CettaMamReadFrame *fields;
    CettaMamSymMemo conv_sym;
    ConvIntern conv_atoms;
    uint64_t *conv_debits;
    size_t conv_debit_cap, conv_debit_len;
} ReadMemo;

static void conv_intern_clear(ConvIntern *t) {
    if (!t || !t->buckets || !t->count) return;
    memset(t->buckets, 0, t->cap * sizeof(*t->buckets));
    t->count = 0;
}

static void read_memo_clear_conv(ReadMemo *m) {
    if (!m) return;
    cetta_mam_sym_clear(&m->conv_sym);
    conv_intern_clear(&m->conv_atoms);
    m->conv_debit_len = 0;
}

static void read_memo_free(ReadMemo *m) {
    if (!m) return;
    cetta_mam_sym_free(&m->conv_sym);
    free(m->conv_atoms.atoms);
    free(m->conv_atoms.hashes);
    free(m->conv_atoms.buckets);
    free(m->conv_debits);
    m->conv_atoms = (ConvIntern){0};
    m->conv_debits = NULL;
    m->conv_debit_cap = 0;
    m->conv_debit_len = 0;
}

static uint32_t conv_intern_find(const ConvIntern *t, Atom *x) {
    if (!t || !t->cap || !t->count || !x) return 0;
    uint32_t h = atom_hash(x);
    size_t mask = t->cap - 1u;
    for (size_t i = (size_t)h & mask; t->buckets[i]; i = (i + 1u) & mask) {
        uint32_t id = t->buckets[i];
        if (t->hashes[id - 1u] == h &&
            (t->atoms[id - 1u] == x || atom_eq(t->atoms[id - 1u], x)))
            return id;
    }
    return 0;
}

static uint32_t conv_intern_put(ConvIntern *t, Atom *x) {
    if (!t || !x) return 0;
    uint32_t existing = conv_intern_find(t, x);
    if (existing) return existing;
    if (t->count >= CONV_INTERN_MAX) return 0;
    if (!t->cap || (t->count + 1u) * 2u >= t->cap) {
        size_t next_cap = t->cap ? t->cap * 2u : 64u;
        Atom **na = (Atom **)malloc(next_cap * sizeof(*na));
        uint32_t *nh = (uint32_t *)malloc(next_cap * sizeof(*nh));
        uint32_t *nb = (uint32_t *)calloc(next_cap, sizeof(*nb));
        if (!na || !nh || !nb) {
            free(na); free(nh); free(nb);
            return 0;
        }
        if (t->count) {
            memcpy(na, t->atoms, t->count * sizeof(*na));
            memcpy(nh, t->hashes, t->count * sizeof(*nh));
        }
        size_t mask = next_cap - 1u;
        for (size_t k = 0; k < t->count; ++k) {
            size_t i = (size_t)nh[k] & mask;
            while (nb[i]) i = (i + 1u) & mask;
            nb[i] = (uint32_t)(k + 1u);
        }
        free(t->atoms); free(t->hashes); free(t->buckets);
        t->atoms = na; t->hashes = nh; t->buckets = nb;
        t->cap = next_cap;
    }
    uint32_t h = atom_hash(x);
    uint32_t id = (uint32_t)(t->count + 1u);
    t->atoms[t->count] = x;
    t->hashes[t->count] = h;
    ++t->count;
    size_t mask = t->cap - 1u;
    size_t i = (size_t)h & mask;
    while (t->buckets[i]) i = (i + 1u) & mask;
    t->buckets[i] = id;
    return id;
}

static void conv_sym_record(ReadMemo *m, Atom *type, Atom *a, Atom *b, uint64_t cost) {
    if (!m || m->conv_debit_len >= CONV_INTERN_MAX) return;
    uint32_t id_a = conv_intern_put(&m->conv_atoms, a);
    uint32_t id_b = id_a ? conv_intern_put(&m->conv_atoms, b) : 0u;
    uint32_t id_t = (id_b && type) ? conv_intern_put(&m->conv_atoms, type) : 0u;
    if (!id_a || !id_b || (type && !id_t)) return;
    if (cetta_mam_sym_get(&m->conv_sym, id_t, id_a, id_b).value) return;
    if (m->conv_debit_len == m->conv_debit_cap) {
        size_t ncap = m->conv_debit_cap ? m->conv_debit_cap * 2u : 64u;
        uint64_t *nd = (uint64_t *)realloc(m->conv_debits, ncap * sizeof(*nd));
        if (!nd) return;
        m->conv_debits = nd;
        m->conv_debit_cap = ncap;
    }
    uint32_t slot = (uint32_t)(m->conv_debit_len + 1u);
    m->conv_debits[m->conv_debit_len] = cost;
    if (cetta_mam_sym_put(&m->conv_sym, id_t, id_a, id_b, slot))
        ++m->conv_debit_len;
}

typedef struct EquationReading {
    const TmEquation *rule;
    Atom *function;
    struct EquationReading *next;
} EquationReading;

typedef struct {
    const TmProgram *program;
    EquationReading *read;
    SpaceTheoryReads *dependencies;
    const struct EquationBranch *branch;
} SourceReading;

typedef struct {
    const AbtSignature *signature;
    SourceReading *source;
    struct Family *families;
    Defined *constants;
    Requirements needs;
    bool expand, probing, inserted;
    Atom *obligations, *limit;
    Arena *arena;
    Arena *retained;
    CettaEvalEpisode *episode;
    CettaEvalCStackBoundary stack;
    RelayJudgment result;
    ReadMemo *memo;
} Typing;

/* A trial can copy Typing and start a fresh set of requirements. The
 * shared clock excludes reads whose replay would lose a requirement,
 * even when a previous sibling already supplied the same bound. */
static void observe_dependency(Typing *c) {
    if (c->memo) cetta_mam_observe(&c->memo->dependencies);
}

static void require_levels(Typing *c, Requirements r) {
    if (r.recursion || r.carrier || r.motive || r.extension) observe_dependency(c);
    if (r.recursion > c->needs.recursion) c->needs.recursion = r.recursion;
    if (r.carrier > c->needs.carrier) c->needs.carrier = r.carrier;
    if (r.motive > c->needs.motive) c->needs.motive = r.motive;
    if (!c->needs.extension) c->needs.extension = r.extension;
}

static void require_extension(Typing *c, const char *name) {
    observe_dependency(c);
    if (!c->needs.extension) c->needs.extension = name;
}

static inline __attribute__((always_inline)) bool is(Atom *x, const char *name) {
    return atom_is_symbol(x, name);
}

static inline __attribute__((always_inline)) bool form(Atom *x, const char *name, CettaExprLen arity) {
    return x && x->kind == ATOM_EXPR && x->expr.len == arity + 1 &&
        is(x->expr.elems[0], name);
}

static Atom *arg(Atom *x, unsigned i) { return x->expr.elems[i]; }

static Atom *sym(Typing *c, const char *name) { return atom_symbol(c->arena, name); }

static Atom *one(Typing *c, const char *name, Atom *a) {
    return a ? atom_expr2(c->arena, sym(c, name), a) : NULL;
}

static Atom *two(Typing *c, const char *name, Atom *a, Atom *b) {
    return a && b ? atom_expr3(c->arena, sym(c, name), a, b) : NULL;
}

static Atom *three(Typing *c, const char *name, Atom *a, Atom *b, Atom *d) {
    Atom *xs[] = {sym(c, name), a, b, d};
    return xs[0] && a && b && d ? atom_expr(c->arena, xs, 4) : NULL;
}

static Atom *stop(Typing *c, CettaNikOutcomeV1 status, const char *reason) {
    if (!c->result.reason) {
        c->result.outcome = status;
        c->result.reason = reason;
    }
    return NULL;
}

static Atom *outside(Typing *c, const char *reason) {
    return stop(c, CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT, reason);
}

static Atom *reject(Typing *c, const char *reason) {
    return stop(c, CETTA_NIK_OUTCOME_REFUTED, reason);
}

static bool spend(Typing *c) {
    if (c->result.reason) return false;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    uint64_t used = here > c->stack.anchor ? here - c->stack.anchor : c->stack.anchor - here;
    if (used >= c->stack.budget_bytes)
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_STACK);
    if (eval_native_interrupted())
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_CANCELLED);
    if (c->episode->completion != CETTA_EVAL_COMPLETE || !cetta_eval_episode_step(c->episode, 1)) {
        stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
        return false;
    }
    if (c->result.steps < UINT64_MAX) ++c->result.steps;
    return true;
}

/* When only a prefix is affordable, running that prefix preserves
 * both its interruption point and the exact remaining allowance. */
static bool replay(Typing *c, uint64_t debit) {
    if (c->result.reason || c->episode->completion != CETTA_EVAL_COMPLETE ||
        (c->episode->budget_limited && debit > c->episode->budget_remaining) ||
        eval_native_interrupted() || !cetta_eval_episode_step(c->episode, debit))
        return false;
    c->result.steps = c->result.steps > UINT64_MAX - debit ?
        UINT64_MAX : c->result.steps + debit;
    return true;
}

/* A Local lives on a recursive call's stack. Its address can denote two
 * different binders successively. Every observation of it, including a
 * test for the empty context, goes through this function. */
static const Local *read_context(Typing *c, const Local *ctx) {
    observe_dependency(c);
    return ctx;
}

static int64_t natural(Atom *x) {
    return x && x->kind == ATOM_GROUNDED && x->ground.gkind == GV_INT &&
        x->ground.ival >= 0 ? x->ground.ival : -1;
}

static Atom *sort(Typing *c, int64_t i) {
    return one(c, "Sort", atom_int(c->arena, i));
}

static Atom *weaken(Typing *c, Atom *term, int64_t count) {
    return term ? abt_shift(c->signature, c->arena, count, 0, term) : NULL;
}

static Atom *open_body(Typing *c, Atom *body, Atom *value) {
    return body && value ? abt_subst(c->signature, c->arena, 0, value, body) : NULL;
}

static Atom *infer(Typing *, const Local *, Atom *);
static Atom *elaborate(Typing *, Atom *);
static Atom *fill(Typing *, const Local *, Atom *, Atom *);

static Defined *definition(Typing *c, Atom *name) {
    for (Defined *it = c->constants; it; it = it->older)
        if (atom_eq(it->name, name)) {
            if (c->probing) it->mentioned = true;
            return it;
        }
    return NULL;
}
static bool check(Typing *, const Local *, Atom *, Atom *);
static Atom *normal(Typing *, Atom *);
static bool available(Typing *, Atom *);
static bool integer_atom(Atom *);
static Atom *integer_binary(Arena *, CettaExactIntegerV1Operation, Atom *, Atom *);
static Atom *iota(Typing *, Atom *, Atom *, bool);

static bool arithmetic(Atom *term) {
    return form(term, "+", 2) || form(term, "*", 2);
}

static CettaExactIntegerV1Operation arithmetic_op(Atom *term) {
    return form(term, "*", 2) ? CETTA_EXACT_INTEGER_V1_MUL : CETTA_EXACT_INTEGER_V1_ADD;
}

static bool variable(Atom *x) { return form(x, "idx", 1); }

/* Canonical application and its unambiguous computed-head spelling. */
static bool application(Atom *x, Atom **f, Atom **v) {
    if (form(x, "App", 2)) {
        *f = arg(x, 1);
        *v = arg(x, 2);
        return true;
    }
    if (x->kind == ATOM_EXPR && x->expr.len == 2 && arg(x, 0)->kind == ATOM_EXPR) {
        *f = arg(x, 0);
        *v = arg(x, 1);
        return true;
    }
    return false;
}

/* A pending normal form returns either to a field (index > 0) or
 * to the exact lambda body that demanded the operand (index zero). */
typedef struct NormalReturn {
    struct NormalReturn *outer;
    Atom *term;
    Atom **fields;
    CettaExprIndex index;
    unsigned ready;
} NormalReturn;

typedef struct {
    Atom *input, *done;
    NormalReturn *later, *free;
    bool known;
} NormalWalk;

static bool defer_normal(Typing *c, NormalWalk *walk, Atom *term,
                         CettaExprIndex index, unsigned ready, Atom *input) {
    NormalReturn *frame = walk->free;
    if (frame) walk->free = frame->outer;
    else frame = arena_alloc(c->arena, sizeof *frame);
    if (!frame) return false;
    *frame = (NormalReturn){.outer = walk->later, .term = term, .index = index, .ready = ready};
    walk->later = frame;
    walk->input = input;
    walk->known = index && index == ready;
    return true;
}

static void pop_normal(NormalWalk *walk) {
    NormalReturn *frame = walk->later;
    walk->later = frame->outer;
    frame->outer = walk->free;
    walk->free = frame;
}

typedef struct {
    Typing *typing;
    Atom *term;
    Atom *body;
    NormalWalk *walk;
} Operand;

static Atom *demand(void *raw) {
    Operand *operand = raw;
    if (operand->walk) {
        /* The substitution has just reached the bound variable. A
         * discarded operand never comes here. */
        defer_normal(operand->typing, operand->walk, operand->body, 0, 0, operand->term);
        return NULL;
    }
    return normal(operand->typing, operand->term);
}

/* Keep the exposed discriminant when the eliminator stays neutral.
 * The application case also canonicalizes computed-head notation. */
static Atom *exposed(Typing *c, Atom *x, unsigned i, Atom *value, unsigned *ready) {
    *ready = i;
    if (arg(x, i) == value) return x;
    Atom *fields[7]; /* projection, code operation, J or IndG */
    if (x->expr.len > sizeof fields / sizeof *fields) return NULL;
    for (unsigned j = 0; j < x->expr.len; ++j) fields[j] = arg(x, j);
    fields[i] = value;
    return atom_expr(c->arena, fields, x->expr.len);
}

/* Head reduction exposes a whole elimination spine. Never enter an
 * unselected method or an unused argument. The checker has nevertheless
 * verified their formation and types. */
typedef enum { WEAK_HEAD, NORMAL_HEAD } HeadMode;
static Atom *read_head(Typing *, Atom *, unsigned *, HeadMode, NormalWalk *);

static Atom *head_at(Typing *c, Atom *x, unsigned *ready, HeadMode mode) {
    return read_head(c, x, ready, mode, NULL);
}

static Atom *weak_head(Typing *c, Atom *x) {
    unsigned field;
    return head_at(c, x, &field, WEAK_HEAD);
}

/* Both inference and reduction borrow the same application spine, with
 * the first supplied argument at the top. The head reader has already
 * charged the outer application. */
static bool application_spine(Typing *c, Atom *term, CettaMamPlaceHead *h,
                              bool paid, bool *canonical) {
    Atom *x = term, *fn, *v;
    unsigned n = 0;
    while (application(x, &fn, &v)) {
        if ((!paid && !spend(c)) || n >= UINT_MAX - 1) return false;
        paid = false;
        if (canonical && x->expr.len != 3) *canonical = false;
        ++n;
        x = fn;
    }
    if (n > h->room) {
        if (!cetta_expr_len_mul_fits_size(n, sizeof *h->args)) return false;
        h->args = arena_alloc(c->arena, n * sizeof *h->args);
        if (!h->args) return false;
    }
    h->room = n;
    while (application(term, &fn, &v)) {
        if (!cetta_mam_place_head_push(h, (CettaMamPlace){(uintptr_t)fn, 0},
                                        (CettaMamPlace){(uintptr_t)v, 0})) return false;
        term = fn;
    }
    return h->count != 0;
}

typedef struct {
    Typing *typing;
    HeadMode mode;
    NormalWalk *walk;
} Reduction;

/* A consecutive group of lambdas consumes contiguous argument places.
 * Delay their substitution until the body is needed. The unconsumed
 * arguments and the borrowed prefix always inhabit the caller's scope. */
static CettaMamHeadAction reduce_argument(void *view, CettaMamPlaceHead *h, bool strict,
                                          CettaMamPlace *focus, bool *moved) {
    (void)strict;
    (void)focus;
    Reduction *run = view;
    Typing *c = run->typing;
    Atom *term = (Atom *)(uintptr_t)h->term.syntax;
    unsigned pending = (unsigned)h->term.context;
    if (pending && h->count && (form(term, "Lam", 1) || form(term, "Lam", 2))) {
        const AbtSignatureEntry *entry = abt_signature_lookup(
            c->signature, atom_symbol_current_id(arg(term, 0)), (uint32_t)term->expr.len - 1);
        if (entry && entry->depths[term->expr.len - 2] == 1) {
            if (!spend(c)) return CETTA_MAM_HEAD_DEFER;
            goto consume;
        }
    }
    if (pending) {
        const CettaMamPlace *slots = h->args + h->count;
        if (pending > 1)
            for (unsigned i = 0; i < pending; ++i) {
                Atom *v = (Atom *)(uintptr_t)slots[i].syntax;
                if (!abt_alpha_eq(v, v)) return CETTA_MAM_HEAD_DEFER;
            }
        term = abt_instantiate_places(c->signature, c->arena, slots, pending, term);
        if (!term) return CETTA_MAM_HEAD_DEFER;
        h->term = (CettaMamPlace){(uintptr_t)term, 0};
        pending = 0;
    }
    if (!h->count) return CETTA_MAM_HEAD_READY;
    unsigned child;
    term = head_at(c, term, &child, run->mode);
    if (!term) return CETTA_MAM_HEAD_DEFER;
    if (!form(term, "Lam", 1) && !form(term, "Lam", 2)) {
        h->term = (CettaMamPlace){(uintptr_t)term, 0};
        return CETTA_MAM_HEAD_READY;
    }
consume:
    --h->count;
    *moved = true;
    Atom *body = arg(term, (unsigned)term->expr.len - 1);
    if (run->mode == NORMAL_HEAD) {
        Atom *v = (Atom *)(uintptr_t)h->args[h->count].syntax;
        body = normal(c, body);
        if (!body) return CETTA_MAM_HEAD_DEFER;
        Operand operand = {c, v, body, h->count ? NULL : run->walk};
        body = abt_subst_demand(c->signature, c->arena, 0, demand, &operand, body);
        if (!body) return CETTA_MAM_HEAD_DEFER;
        h->term = (CettaMamPlace){(uintptr_t)body, 0};
    } else {
        h->term = (CettaMamPlace){(uintptr_t)body, pending + 1};
    }
    return CETTA_MAM_HEAD_NEXT;
}

static __attribute__((noinline)) Atom *reduce_spine(Typing *c, Atom *x, unsigned *ready,
                                                   HeadMode mode, NormalWalk *walk) {
    CettaMamPlace local[4];
    CettaMamPlaceHead h = {.args = local, .room = 4};
    bool canonical = true, moved = false;
    if (!application_spine(c, x, &h, true, &canonical)) return NULL;
    CettaMamPlace before = h.term;
    Reduction run = {c, mode, walk};
    if (!cetta_mam_place_head_run(&run, &h, &moved, NULL, 0, h.count + 1, reduce_argument, NULL))
        return NULL;
    Atom *out = (Atom *)(uintptr_t)h.term.syntax;
    if (!h.count) return out;
    *ready = 1;
    if (!moved && canonical && cetta_mam_place_same(before, h.term)) return x;
    while (out && h.count) out = two(c, "App", out, (Atom *)(uintptr_t)h.args[--h.count].syntax);
    return out;
}

static Atom *read_head(Typing *c, Atom *x, unsigned *ready, HeadMode mode, NormalWalk *walk) {
    *ready = 0;
    unsigned child;
    while (x) {
        if (walk) walk->input = x;
        if (!spend(c)) return NULL;
        if (x->kind != ATOM_EXPR || !x->expr.len) return x;
        Atom *f, *v;
        if (form(x, "Ref", 1)) {
            Defined *d = definition(c, arg(x, 1));
            if (!d) return outside(c, "unknown-definition");
            if (d->opaque) return x;
            if (c->probing) d->opened = true;
            x = arg(d->annotated, 2);
        } else if (form(x, "Ann", 2)) {
            x = arg(x, 2);
        } else if (application(x, &f, &v)) {
            x = reduce_spine(c, x, ready, mode, walk);
            if (*ready) return x;
        } else if (form(x, "Fst", 1) || form(x, "Snd", 1)) {
            Atom *pair = head_at(c, arg(x, 1), &child, mode);
            if (!pair) return NULL;
            if (!form(pair, "Pair", 2)) return exposed(c, x, 1, pair, ready);
            x = arg(pair, form(x, "Fst", 1) ? 1 : 2);
        } else if (form(x, "J", 6)) {
            Atom *path = head_at(c, arg(x, 6), &child, mode);
            if (!path) return NULL;
            if (!form(path, "Refl", 1)) return exposed(c, x, 6, path, ready);
            x = arg(x, 4);
        } else if (form(x, "IndG", 6)) {
            Atom *scrutinee = head_at(c, arg(x, 6), &child, mode);
            if (!scrutinee) return NULL;
            Atom *step = iota(c, x, scrutinee, false);
            if (step == x) return exposed(c, x, 6, scrutinee, ready);
            x = step;
        } else if (arithmetic(x) && available(c, arg(x, 0))) {
            Atom *a = head_at(c, arg(x, 1), &child, mode);
            Atom *b = a ? head_at(c, arg(x, 2), &child, mode) : NULL;
            if (!b) return NULL;
            if (integer_atom(a) && integer_atom(b)) return integer_binary(c->arena, arithmetic_op(x), a, b);
            return a == arg(x, 1) && b == arg(x, 2) ? x : atom_expr3(c->arena, arg(x, 0), a, b);
        } else if (form(x, "Unquote", 1)) {
            Atom *code = head_at(c, arg(x, 1), &child, mode);
            if (!code) return NULL;
            if (form(code, "CodeApp", 2)) {
                x = two(c, "App", one(c, "Unquote", arg(code, 1)),
                                   one(c, "Unquote", arg(code, 2)));
                continue;
            }
            if (!form(code, "quote", 1)) return exposed(c, x, 1, code, ready);
            x = elaborate(c, arg(code, 1));
        } else if (form(x, "CodeApp", 2)) {
            Atom *op = head_at(c, arg(x, 1), &child, mode);
            if (!op) return NULL;
            if (!form(op, "quote", 1)) return exposed(c, x, 1, op, ready);
            Atom *input = head_at(c, arg(x, 2), &child, mode);
            if (!input) return NULL;
            if (!form(input, "quote", 1)) {
                *ready = 2;
                return op == arg(x, 1) && input == arg(x, 2) ? x : two(c, "CodeApp", op, input);
            }
            /* Build syntax. This application belongs to the next stage. */
            return one(c, "quote", two(c, "App", arg(op, 1), arg(input, 1)));
        } else return x;
    }
    return NULL;
}

/* On an exposed path the next discriminator is already in head form.
 * Only the other children need a new head search. */
static Atom *normal_head(Typing *c, Atom *x, bool known, unsigned *ready, NormalWalk *walk) {
    if (!known) return read_head(c, x, ready, NORMAL_HEAD, walk);
    if (!spend(c)) return NULL;
    *ready = form(x, "J", 6) || form(x, "IndG", 6) ? 6 :
        form(x, "App", 2) || form(x, "Fst", 1) || form(x, "Snd", 1) ||
        form(x, "Unquote", 1) ? 1 :
        form(x, "CodeApp", 2) ? (form(arg(x, 1), "quote", 1) ? 2 : 1) : 0;
    return x;
}

static bool normal_children(Atom *x) {
    return x && x->kind == ATOM_EXPR && x->expr.len > 1 && !variable(x) && !form(x, "quote", 1);
}

static bool put_normal_field(Typing *c, Atom *x, Atom ***fields, CettaExprIndex i, Atom *y) {
    if (y != x->expr.elems[i] && !*fields) {
        if (x->expr.len > SIZE_MAX / sizeof(Atom *)) return false;
        *fields = arena_alloc(c->arena, x->expr.len * sizeof **fields);
        if (!*fields) return false;
        memcpy(*fields, x->expr.elems, i * sizeof **fields);
    }
    if (*fields) (*fields)[i] = y;
    return true;
}

static Atom *finish_normal(Typing *c, Atom *x, bool known) {
    unsigned ready;
    x = normal_head(c, x, known, &ready, NULL);
    if (!normal_children(x)) return x;
    if (x->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **fields = NULL;
    for (CettaExprIndex i = 1; i < x->expr.len; ++i) {
        Atom *field = x->expr.elems[i];
        Atom *y = i == ready ? finish_normal(c, field, true) : normal(c, field);
        if (!y || !put_normal_field(c, x, &fields, i, y)) return NULL;
    }
    return fields ? atom_expr(c->arena, fields, x->expr.len) : x;
}

static Atom *continue_normal(Typing *c, NormalWalk *walk, Atom *type) {
    if (walk->done) return walk->done;
    if (!walk->input) walk->input = type;
    for (;;) {
        unsigned ready;
        NormalReturn *before = walk->later;
        Atom *x = normal_head(c, walk->input, walk->known, &ready, walk);
        if (!x) {
            if (walk->later == before || c->result.reason ||
                c->episode->completion != CETTA_EVAL_COMPLETE) return NULL;
            continue;
        }
        if (normal_children(x)) {
            if (!defer_normal(c, walk, x, 1, ready, arg(x, 1))) return NULL;
            continue;
        }
        for (;;) {
            NormalReturn *f = walk->later;
            if (!f) {
                walk->done = x;
                return x;
            }
            if (!f->index) {
                walk->input = open_body(c, f->term, x);
                if (!walk->input) return NULL;
                walk->known = false;
                pop_normal(walk);
                break;
            }
            if (!put_normal_field(c, f->term, &f->fields, f->index, x)) return NULL;
            if (++f->index < f->term->expr.len) {
                walk->input = f->term->expr.elems[f->index];
                walk->known = f->index == f->ready;
                break;
            }
            x = f->fields ? atom_expr(c->arena, f->fields, f->term->expr.len) : f->term;
            if (!x) return NULL;
            pop_normal(walk);
        }
    }
}

static bool same(Typing *, const Local *, Atom *, Atom *);
static bool equal_at(Typing *, const Local *, Atom *, Atom *, Atom *);

static int64_t level_of(Typing *c, Atom *type) {
    if (!type) return -1;
    Atom *u = normal(c, type);
    if (!u) return -1;
    if (!form(u, "Sort", 1) || natural(arg(u, 1)) < 0) {
        reject(c, "expected-type");
        return -1;
    }
    return natural(arg(u, 1));
}

static int64_t level(Typing *c, const Local *ctx, Atom *a) {
    return level_of(c, infer(c, ctx, a));
}

/* Motive domains are determined by the family, including its indices,
 * or by the endpoint and path of J. A normalized motive may have lost
 * its surrounding annotation. Check lambda introductions from this
 * telescope; a neutral motive must synthesize the same telescope. */
static bool motive_ok(Typing *c, const Local *ctx, unsigned n, Atom *indices,
                      Atom *last, Atom *motive, const char *index_error, int64_t *result) {
    if (!last || !motive || !spend(c)) return false;
    Atom *types = NULL;
    for (;;) {
        if (n && !form(indices, "Pi", 2)) return false;
        Atom *domain = n ? arg(indices, 1) : last;
        Atom *written = NULL;
        if (motive && (form(motive, "Lam", 1) || form(motive, "Lam", 2))) {
            if (form(motive, "Lam", 2)) {
                written = arg(motive, 1);
                if (level(c, ctx, written) < 0) return false;
            }
            motive = arg(motive, (unsigned)motive->expr.len - 1);
        } else {
            if (!types) types = normal(c, infer(c, ctx, motive));
            if (!form(types, "Pi", 2)) {
                reject(c, n ? index_error : "motive");
                return false;
            }
            written = arg(types, 1);
            types = arg(types, 2);
            motive = NULL;
        }
        if (written && !same(c, ctx, written, domain)) {
            reject(c, n ? index_error : "motive");
            return false;
        }
        Local *bound = arena_alloc(c->arena, sizeof *bound);
        if (!bound) return false;
        *bound = (Local){domain, ctx};
        ctx = bound;
        if (!n) break;
        --n;
        indices = arg(indices, 2);
    }
    if (!types) types = normal(c, infer(c, ctx, motive));
    if (form(types, "Sort", 1) && (*result = natural(arg(types, 1))) >= 0) return true;
    reject(c, "motive");
    return false;
}

/* While reading a motive, its index domains and final argument are
 * known, but its result universe is still to be inferred. Retain every
 * written domain. The ordinary motive check follows this proposal. */
static Atom *fill_motive(Typing *c, const Local *ctx, unsigned n, Atom *indices,
                         Atom *last, Atom *motive) {
    if (!last || !motive || !spend(c)) return NULL;
    bool bare = form(motive, "Lam", 1);
    if (!bare && !form(motive, "Lam", 2)) return fill(c, ctx, motive, NULL);
    if (n && !form(indices, "Pi", 2)) return NULL;
    Local inner = {n ? arg(indices, 1) : last, ctx};
    Atom *domain = bare ? NULL : fill(c, ctx, arg(motive, 1), NULL);
    if (!bare && !domain) return NULL;
    Atom *body = arg(motive, bare ? 1 : 2);
    body = n ? fill_motive(c, &inner, n - 1, arg(indices, 2), last, body)
             : fill(c, &inner, body, NULL);
    return bare ? one(c, "Lam", body) : two(c, "Lam", domain, body);
}

/* Keep the whole substitution and the unvisited operands of a checked
 * application. Successive fields reuse this same stack of places. */
typedef struct CheckReturn {
    struct CheckReturn *outer;
    Atom *expected, *right;
    CettaMamPlaceHead spine;
    CettaMamPlace places[];
} CheckReturn;

typedef struct {
    Atom *prefix;
    int64_t successors;
    uint64_t bits;
} Numeral;

typedef struct {
    Atom *left, *right, *type;
    CheckReturn *later;
    bool different;
} IndexComparison;

/* The failed literal reading is still the verdict if filling changes
 * nothing. Keep it with the original input and the current written
 * field, before proposing anything to the checker. */
typedef struct {
    RelayJudgment original;
    Atom *term, *expected, *target;
    Atom *input, *domain, *obligations;
    bool inserted;
    struct Fields *later, *free;
    Numeral numeral;
} FillReading;

struct RelayCheckCursor {
    const TmProgram *program;
    uint32_t texts;
    bool admitted;
    Atom *source, *target;
    FillReading *reading;
    Atom *proposal, *type;
    Atom *input, *domain, *shape;
    CheckReturn *later;
    NormalWalk normal;
    IndexComparison comparison;
    Requirements needs;
    uint64_t steps;
};

static inline Atom *read_term(Typing *, ReadOp, const Local *, Atom *, Atom *, RelayCheckCursor *);
static Atom *declared_spine(Typing *, const Local *, Atom *, Atom *, Atom *, unsigned, RelayCheckCursor *);
static Atom *continue_spine(Typing *, CheckReturn *, RelayCheckCursor *);
static Atom *type_shape(Typing *, Atom *);

#include "relay_family.inc"
#include "relay_conversion.inc"

/* J A x P d y p, with P indexed by endpoint AND path. Its codomain
 * is inspected under the two binders. No inference of p = refl, and no
 * deletion of the intensional motive. */
static Atom *identity_elimination(Typing *c, const Local *ctx, Atom *x, bool reading) {
    Atom *a = arg(x, 1), *base = arg(x, 2), *motive = arg(x, 3);
    Atom *endpoint = arg(x, 5), *path = arg(x, 6);
    if (reading) {
        a = fill(c, ctx, a, NULL);
        base = a ? fill(c, ctx, base, a) : NULL;
        if (!base) return NULL;
    }
    int64_t carrier = level(c, ctx, a), result;
    if (carrier < 0 || !check(c, ctx, base, a)) return NULL;
    Atom *id = three(c, "Id", weaken(c, a, 1), weaken(c, base, 1), local_index(c, 0));
    Atom *indices = two(c, "Pi", a, id);
    if (reading) motive = fill_motive(c, ctx, 1, indices, id, motive);
    if (!motive_ok(c, ctx, 1, indices, id, motive, "motive", &result)) return NULL;
    require_levels(c, (Requirements){.carrier = carrier, .motive = result});
    Atom *reflexive = two(c, "App", two(c, "App", motive, base), one(c, "Refl", base));
    if (reading) {
        Atom *at = type_shape(c, reflexive);
        Atom *branch = at ? fill(c, ctx, arg(x, 4), at) : NULL;
        endpoint = branch ? fill(c, ctx, endpoint, a) : NULL;
        Atom *wanted = three(c, "Id", a, base, endpoint);
        path = wanted ? fill(c, ctx, path, wanted) : NULL;
        Atom *parts[] = {arg(x, 0), a, base, motive, branch, endpoint, path};
        return path ? atom_expr(c->arena, parts, 7) : NULL;
    }
    if (!check(c, ctx, arg(x, 4), reflexive) || !check(c, ctx, endpoint, a) ||
        !check(c, ctx, path, three(c, "Id", a, base, endpoint))) return NULL;
    return two(c, "App", two(c, "App", motive, endpoint), path);
}

/* A call inside a lambda may introduce its own arguments before the
 * rest of the outer call. Each segment belongs to its original context.
 * Only a synthesized domain, never the operand, crosses those binders. */
typedef struct { Atom *term, *inferred; } Applied;
typedef struct Supplied {
    const Local *caller;
    Applied *args;
    size_t count;
    int64_t depth;
    const struct Supplied *later;
} Supplied;

static Atom *infer_application(Typing *, const Local *, Atom *, int64_t, const Supplied *, RelayCheckCursor *);

static Atom *infer_applied_head(Typing *c, const Local *ctx, Atom *head,
                                int64_t depth, const Supplied *pending) {
    if (!pending) return infer(c, ctx, head);
    Atom *f, *v;
    if (application(head, &f, &v))
        return infer_application(c, ctx, head, depth, pending, NULL);
    if (!lambda(head)) return infer(c, ctx, head);
    if (!spend(c) || depth == INT64_MAX) return NULL;
    Atom *domain;
    if (form(head, "Lam", 1)) {
        Applied *a = pending->args;
        a->inferred = infer(c, pending->caller, a->term);
        if (!a->inferred) return NULL;
        int64_t lift = depth - pending->depth;
        domain = lift ? weaken(c, a->inferred, lift) : a->inferred;
    } else domain = arg(head, 1);
    if (level(c, ctx, domain) < 0) return NULL;
    Local inner = {domain, ctx};
    Supplied rest = *pending;
    ++rest.args;
    --rest.count;
    return two(c, "Pi", domain, infer_applied_head(c, &inner,
        arg(head, (unsigned)head->expr.len - 1), depth + 1, rest.count ? &rest : rest.later));
}

static bool operand_fits(Typing *c, const Local *ctx, Atom *domain, Applied argm) {
    if (!argm.inferred) return check(c, ctx, argm.term, domain);
    if (same(c, ctx, argm.inferred, domain)) return true;
    reject(c, "domain");
    return false;
}

static Atom *apply_operand(Typing *c, const Local *ctx, Atom *pi, Applied argm) {
    if (!operand_fits(c, ctx, arg(pi, 1), argm)) return NULL;
    return open_body(c, arg(pi, 2), argm.term);
}

/* The cost of comparing the next two operands includes reading
 * the complete preceding function type. Charge even a reused prefix.
 * At a cut, leave exactly the allowance of the ordinary visitor. */
static bool charge_prefix(Typing *c, uint64_t cost) {
    while (cost) {
        uint64_t take = cost;
        if (c->episode->budget_limited && take > c->episode->budget_remaining)
            take = c->episode->budget_remaining;
        if (take && replay(c, take)) cost -= take;
        else {
            /* The ordinary single visit reports the stopping reason
             * for an exhausted, interrupted or cancelled request. */
            if (!spend(c)) return false;
            --cost;
        }
    }
    return true;
}

static bool next_domain(Typing *c, NeutralCall *call, unsigned i) {
    if (!i) return true;
    if (i > call->common && !charge_prefix(c, call->cost)) return false;
    /* Expose i applications and one neutral head, then inspect the
     * application. The type itself may need arbitrary computation. */
    uint64_t here = (uint64_t)i + call->head_cost + 1;
    call->cost += here;
    return charge_prefix(c, here);
}

/* All arguments in one application segment share the caller's context.
 * The popped suffix of the argument stack is the substitution, newest
 * binder first. A place borrows it until a domain, computed head or
 * final result actually needs the corresponding term. */
typedef struct {
    Typing *typing;
    const Local *caller;
    Applied *args; /* Only a computed function can supply inferred domains. */
    Atom *right;   /* Compare with these arguments at the left-hand types. */
    NeutralCall *neutral;
    RelayCheckCursor *check;
    CheckReturn *frame;
} AppliedHead;

static CettaMamHeadAction applied_step(void *view, CettaMamPlaceHead *h, bool strict,
                                       CettaMamPlace *focus, bool *moved) {
    (void)strict;
    (void)focus;
    AppliedHead *run = view;
    Typing *c = run->typing;
    unsigned i = h->room - h->count;
    if (run->neutral && !next_domain(c, run->neutral, i)) return CETTA_MAM_HEAD_DEFER;
    Atom *term = (Atom *)(uintptr_t)h->term.syntax;
    const CettaMamPlace *slots = h->args + h->count;
    unsigned pending = (unsigned)h->term.context;
    if (!h->count || !form(term, "Pi", 2)) {
        term = abt_instantiate_places(c->signature, c->arena, slots, pending, term);
        if (!term) return CETTA_MAM_HEAD_DEFER;
        pending = 0;
        if (!h->count) {
            h->term = (CettaMamPlace){(uintptr_t)term, 0};
            return CETTA_MAM_HEAD_READY;
        }
    }
    uint64_t before = c->result.steps;
    Atom *pi = run->args || run->neutral ? weak_head(c, term) : term;
    if (run->neutral) run->neutral->cost += c->result.steps - before;
    if (!pi) return CETTA_MAM_HEAD_DEFER;
    if (!form(pi, "Pi", 2)) {
        if (!run->right && !run->neutral) reject(c, run->args ? "not-function" : "telescope");
        return CETTA_MAM_HEAD_DEFER;
    }
    if (!run->neutral || i >= run->neutral->common) {
        Atom *domain = abt_instantiate_places(c->signature, c->arena, slots, pending, arg(pi, 1));
        if (!domain) return CETTA_MAM_HEAD_DEFER;
        Atom *value = (Atom *)(uintptr_t)h->args[h->count-1].syntax;
        Atom *other = run->neutral ? run->neutral->right[h->count-1] :
            run->right ? arg(run->right, i+1) : NULL;
        if (run->check && !run->caller &&
            (!run->args || (h->count == 1 && !run->args[i].inferred))) {
            CheckReturn *frame = run->frame;
            if (!frame) {
                size_t bytes = (size_t)h->room * sizeof(CettaMamPlace);
                if (!h->room || bytes / h->room != sizeof(CettaMamPlace) ||
                    bytes > SIZE_MAX - sizeof(CheckReturn)) return CETTA_MAM_HEAD_DEFER;
                frame = arena_alloc(c->arena, sizeof *frame + bytes);
                if (!frame) return CETTA_MAM_HEAD_DEFER;
                frame->outer = other ? run->check->comparison.later : run->check->later;
                frame->expected = run->check->shape;
                frame->right = run->right;
                frame->spine = *h;
                frame->spine.args = frame->places;
                memcpy(frame->places, h->args, bytes);
            }
            --frame->spine.count;
            frame->spine.term = (CettaMamPlace){(uintptr_t)arg(pi, 2), pending + 1};
            if (other) {
                IndexComparison *pair = &run->check->comparison;
                *pair = (IndexComparison){.left = value, .right = other,
                                          .type = domain, .later = frame};
                return CETTA_MAM_HEAD_DEFER;
            }
            run->check->later = frame;
            run->check->input = value;
            run->check->domain = domain;
            return CETTA_MAM_HEAD_DEFER;
        }
        bool ok = other ? equal_at(c, run->caller, domain, value, other) :
            operand_fits(c, run->caller, domain, run->args ? run->args[i] : (Applied){value, NULL});
        if (!ok) return CETTA_MAM_HEAD_DEFER;
        if (run->neutral && h->count == 1) return CETTA_MAM_HEAD_READY;
    }
    --h->count;
    h->term = (CettaMamPlace){(uintptr_t)arg(pi, 2), pending + 1};
    *moved = true;
    return CETTA_MAM_HEAD_NEXT;
}

static Atom *advance_head(AppliedHead *run, CettaMamPlaceHead *h) {
    bool moved = false;
    if (!cetta_mam_place_head_run(run, h, &moved, NULL, 0, h->count + 1, applied_step, NULL))
        return NULL;
    return (Atom *)(uintptr_t)h->term.syntax;
}

static Atom *apply_head(AppliedHead *run, CettaMamPlaceHead *h, Atom *type) {
    if (!type || !h->count) return type;
    h->term = (CettaMamPlace){(uintptr_t)type, 0};
    return advance_head(run, h);
}

static Atom *continue_spine(Typing *c, CheckReturn *frame, RelayCheckCursor *task) {
    AppliedHead run = {.typing = c, .right = frame->right, .check = task, .frame = frame};
    return advance_head(&run, &frame->spine);
}

/* A function can be blocked on a projection, elimination or unquote.
 * Keep the whole exposed head, including its discriminant, and require
 * the same written head on both sides. A different head still needs
 * the ordinary comparison of its motives, methods or projections. */
static bool compare_call(Typing *c, const Local *ctx, Atom *left, Atom *right, bool *equal) {
    CettaMamCallSpan match = cetta_mam_align_calls(NULL, (uintptr_t)left, (uintptr_t)right,
        UINT_MAX, read_call, same_argument, NULL, NULL);
    if (!match.suffix || !same_argument(match.left, match.right)) return false;
    Atom *head = (Atom *)(uintptr_t)match.left;
    unsigned n = match.count;
    while (form(head, "App", 2)) {
        if (n == UINT_MAX) return false;
        ++n;
        head = arg(head, 1);
    }
    if (n == UINT_MAX || !(variable(head) || form(head, "Ref", 1) ||
        form(head, "Fst", 1) || form(head, "Snd", 1) || form(head, "J", 6) ||
        form(head, "IndG", 6) || form(head, "Unquote", 1))) return false;
    CettaMamPlace local[8];
    Atom *other[8];
    if (!cetta_expr_len_mul_fits_size(n, sizeof *local)) return false;
    CettaMamPlaceHead h = {.room = n, .count = n,
        .args = n <= 8 ? local : arena_alloc(c->arena, n * sizeof *local)};
    NeutralCall call = {.common = n - match.suffix,
        .right = n <= 8 ? other : arena_alloc(c->arena, n * sizeof *other)};
    if (!h.args || !call.right) return false;
    /* Each differing prefix exposes both copies of this head. Measure
     * one actual visit, the one needed to recover its type below. */
    *equal = false;
    uint64_t start = c->result.steps;
    Atom *base = weak_head(c, head);
    if (!base) return true;
    call.head_cost = c->result.steps - start;
    for (unsigned i = 0; i < n; ++i) {
        h.args[i] = (CettaMamPlace){(uintptr_t)arg(left, 2), 0};
        call.right[i] = arg(right, 2);
        left = arg(left, 1);
        right = arg(right, 1);
        if (i && i < match.suffix &&
            !charge_prefix(c, 1 + 2 * (n - i + call.head_cost))) return true;
    }
    if (!spend(c)) return true; /* The literal common prefix. */
    start = c->result.steps;
    Atom *type = neutral_head_type(c, ctx, base);
    call.cost = call.head_cost + (c->result.steps - start);
    AppliedHead run = {.typing = c, .caller = ctx, .neutral = &call};
    *equal = apply_head(&run, &h, type) != NULL;
    return true;
}

/* A family, a constructor and the parameter and index lists of an
 * eliminator all supply an uncurried sequence to the same walker. */
static Atom *declared_spine(Typing *c, const Local *ctx, Atom *type,
                            Atom *left, Atom *right, unsigned count, RelayCheckCursor *task) {
    if (!count || !type) return type;
    if (count == UINT_MAX || !cetta_expr_len_mul_fits_size(count, sizeof(CettaMamPlace)))
        return NULL;
    CettaMamPlace local[4];
    CettaMamPlaceHead h = {.room = count, .count = count,
        .args = count <= 4 ? local : arena_alloc(c->arena, count * sizeof *local)};
    if (!h.args) return NULL;
    for (unsigned i = 0; i < count; ++i)
        h.args[i] = (CettaMamPlace){(uintptr_t)arg(left, count-i), 0};
    AppliedHead run = {.typing = c, .caller = ctx, .right = right, .check = task};
    return apply_head(&run, &h, type);
}

static Atom *infer_application(Typing *c, const Local *ctx, Atom *term,
                               int64_t depth, const Supplied *later, RelayCheckCursor *task) {
    CettaMamPlace places[4];
    CettaMamPlaceHead h = {.args = places, .room = 4};
    if (!application_spine(c, term, &h, false, NULL)) return NULL;
    unsigned count = h.count;
    Atom *head = (Atom *)(uintptr_t)h.term.syntax;
    if (!cetta_expr_len_mul_fits_size(count, sizeof(Applied))) return NULL;
    Applied local[4];
    Applied *args = count <= 4 ? local : arena_alloc(c->arena, count * sizeof *args);
    if (!args) return NULL;
    for (unsigned i = 0; i < count; ++i)
        args[i] = (Applied){(Atom *)(uintptr_t)h.args[count - i - 1].syntax, NULL};
    Supplied segment = {ctx, args, count, depth, later};
    Atom *result = infer_applied_head(c, ctx, head, depth, &segment);
    AppliedHead run = {.typing = c, .caller = ctx, .args = args, .check = task};
    return apply_head(&run, &h, result);
}

/* Ordinary reads can borrow a temporary term. A scoped frame also
 * remembers which entries were already live at the start of a trial. */
static void discard_reads(Typing *c, ArenaMark mark, uint64_t serial) {
    if (c->arena->head == mark.head) return;
    memset(c->memo->ops, 0, sizeof c->memo->ops);
    read_memo_clear_conv(c->memo);
    if (c->memo->fields) cetta_mam_probe_rewind(c->memo->fields, serial);
    arena_reset(c->arena, mark);
}

/* An annotation returns its written type. While the theory is fixed,
 * the derivation of the body cannot contribute syntax to that result.
 * Discard completed reads that could borrow a reclaimed block. Retain
 * their work charges and observations in the caller's clocks. */
static __attribute__((noinline)) Atom *read_annotation(Typing *c, const Local *ctx, Atom *term) {
    Atom *type = arg(term, 1);
    ArenaMark mark = arena_mark(c->arena);
    uint64_t serial = c->memo && c->memo->fields ? c->memo->fields->serial : 0;
    bool ok = level(c, ctx, type) >= 0 && check(c, ctx, arg(term, 2), type);
    if (c->memo && !c->source && !c->probing && !c->retained)
        discard_reads(c, mark, serial);
    return ok ? type : NULL;
}

static Atom *infer_body(Typing *c, const Local *ctx, Atom *x, RelayCheckCursor *task) {
    if (!x || !spend(c)) return NULL;
    if (x->kind == ATOM_VAR) return outside(c, "unknown");
    if (x->kind == ATOM_GROUNDED) {
        require_extension(c, "ground-type");
        switch (x->ground.gkind) {
        case GV_INT: case GV_BIGINT: case GV_RATIONAL: case GV_FLOAT: return sym(c, "Number");
        case GV_BOOL: return sym(c, "Bool");
        case GV_STRING: return sym(c, "String");
        default: return outside(c, "opaque-value");
        }
    }
    if (is(x, "Number") || is(x, "String") || is(x, "Bool") || is(x, "Unit")) {
        require_extension(c, "ground-type");
        return sort(c, 0);
    }
    if (x->kind == ATOM_EXPR && !x->expr.len) {
        require_extension(c, "ground-type");
        return sym(c, "Unit");
    }
    if (variable(x)) {
        int64_t i = natural(arg(x, 1));
        if (i < 0 || i == INT64_MAX) return reject(c, "bad-index");
        const Local *it = read_context(c, ctx);
        for (int64_t n = 0; n < i && it; ++n) it = it->outer;
        return it ? weaken(c, it->domain, i + 1) : reject(c, "unbound-index");
    }
    if (form(x, "Sort", 1)) {
        int64_t n = natural(arg(x, 1));
        return n < 0 || n == INT64_MAX ? outside(c, "level") : sort(c, n + 1);
    }
    if (form(x, "Pi", 2) || form(x, "Sigma", 2)) {
        Local inner = {arg(x, 1), ctx};
        int64_t u = level(c, ctx, inner.domain);
        if (u < 0) return NULL;
        int64_t v = level(c, &inner, arg(x, 2));
        if (v < 0) return NULL;
        return sort(c, u > v ? u : v);
    }

    if (form(x, "Ref", 1)) {
        Defined *d = definition(c, arg(x, 1));
        if (d) require_levels(c, d->needs);
        return d ? arg(d->annotated, 1) : outside(c, "unknown-definition");
    }
    if (form(x, "Ann", 2)) return read_annotation(c, ctx, x);
    if (form(x, "Lam", 1)) return outside(c, "domain-required");
    if (form(x, "Lam", 2)) {
        Local inner = {arg(x, 1), ctx};
        if (level(c, ctx, inner.domain) < 0) return NULL;
        return two(c, "Pi", inner.domain, infer(c, &inner, arg(x, 2)));
    }
    Atom *f, *v;
    if (application(x, &f, &v)) return infer_application(c, ctx, x, 0, NULL, task);
    if (form(x, "Pair", 2)) {
        Atom *a = infer(c, ctx, arg(x, 1));
        if (!a) return NULL;
        Atom *b = infer(c, ctx, arg(x, 2));
        /* In the empty context a checked type has no outer index
         * to lift. Both fields are checked even for Fst. */
        return two(c, "Sigma", a, read_context(c, ctx) ? weaken(c, b, 1) : b);
    }
    if (form(x, "Fst", 1) || form(x, "Snd", 1)) {
        Atom *sigma = weak_head(c, infer(c, ctx, arg(x, 1)));
        if (!sigma) return NULL;
        if (!form(sigma, "Sigma", 2)) return reject(c, "not-pair");
        if (form(x, "Fst", 1)) return arg(sigma, 1);
        return open_body(c, arg(sigma, 2), one(c, "Fst", arg(x, 1)));
    }
    if (form(x, "Id", 3)) {
        int64_t u = level(c, ctx, arg(x, 1));
        if (u < 0 || !check(c, ctx, arg(x, 2), arg(x, 1)) ||
            !check(c, ctx, arg(x, 3), arg(x, 1))) return NULL;
        return sort(c, u);
    }
    if (form(x, "Refl", 1)) {
        Atom *a = infer(c, ctx, arg(x, 1));
        return three(c, "Id", a, arg(x, 1), arg(x, 1));
    }
    if (form(x, "J", 6)) return identity_elimination(c, ctx, x, false);
    if (form(x, "IndG", 6)) return elimination(c, ctx, x, false);
    /* Host arithmetic has a Number result. Only exact integer operands
     * compute here. The Nat reading uses the recursor in fill(). */
    if (arithmetic(x) && available(c, arg(x, 0))) {
        for (unsigned i = 1; i <= 2; ++i) {
            Atom *t = weak_head(c, infer(c, ctx, arg(x, i)));
            if (!t) return NULL;
            if (!is(t, "Number")) return outside(c, "unknown");
        }
        require_extension(c, "ground-type");
        return sym(c, "Number");
    }
    if (form(x, "quote", 1)) {
        require_extension(c, "staging");
        /* Conversion respects substitution of *values*, not inspection
         * of their source. A quoted program may bind its own variables
         * but must not capture an ordinary proof variable. */
        Atom *body = arg(x, 1);
        if (!abt_scope_check(c->signature, 0, body)) return reject(c, "stage-capture");
        return one(c, "Code", infer(c, NULL, elaborate(c, body)));
    }
    if (form(x, "Unquote", 1) || form(x, "CodeApp", 2)) {
        require_extension(c, "staging");
        Atom *code = normal(c, infer(c, ctx, arg(x, 1)));
        if (!code) return NULL;
        if (!form(code, "Code", 1)) return reject(c, "expected-code");
        Atom *payload = arg(code, 1);
        if (form(x, "Unquote", 1)) return payload;
        if (!form(payload, "Pi", 2)) return reject(c, "not-function-code");
        Atom *input = arg(x, 2);
        if (!check(c, ctx, input, one(c, "Code", arg(payload, 1)))) return NULL;
        return one(c, "Code", open_body(c, arg(payload, 2), one(c, "Unquote", input)));
    }
    if (form(x, "Code", 1)) {
        require_extension(c, "staging");
        int64_t u = level(c, ctx, arg(x, 1));
        return u < 0 ? NULL : sort(c, u);
    }
    return declared_type(c, ctx, x, task);
}

/* Cumulative use is directional. Both sides must already be formed.
 * A consumer of a larger universe can accept a smaller result; the
 * reverse is not an equality, and an arbitrary family is invariant. */
static bool subsumes(Typing *c, const Local *ctx, Atom *actual, Atom *expected,
                     RelayCheckCursor *task) {
    if (task ? continue_comparison(c, actual, expected, task) :
               same(c, ctx, actual, expected)) return true;
    Atom *u = weak_head(c, actual), *v = weak_head(c, expected);
    if (!u || !v) return false;
    if (form(u, "Sort", 1) && form(v, "Sort", 1))
        return natural(arg(u, 1)) <= natural(arg(v, 1));
    if (form(u, "Pi", 2) && form(v, "Pi", 2)) {
        Local inner = {arg(u, 1), ctx};
        return same(c, ctx, inner.domain, arg(v, 1)) &&
            subsumes(c, &inner, arg(u, 2), arg(v, 2), NULL);
    }
    if (form(u, "Sigma", 2) && form(v, "Sigma", 2)) {
        Local inner = {arg(u, 1), ctx};
        return subsumes(c, ctx, inner.domain, arg(v, 1), NULL) &&
            subsumes(c, &inner, arg(u, 2), arg(v, 2), NULL);
    }
    if (form(u, "Id", 3) && form(v, "Id", 3)) {
        /* Conversion already failed. Widening a path at its carrier
         * needs an explicit action in the intensional theory. */
        bool included = subsumes(c, ctx, arg(u, 1), arg(v, 1), NULL) &&
            equal_at(c, ctx, arg(v, 1), arg(u, 2), arg(v, 2)) &&
            equal_at(c, ctx, arg(v, 1), arg(u, 3), arg(v, 3));
        if (included) require_extension(c, "identity-inclusion");
        return included;
    }
    return false;
}

/* Visit both types in a product or pair, counting shared occurrences
 * separately. Leave indices and path endpoints to typed conversion.
 * Keep this recursion out of read_term so every other recursive read
 * does not reserve a frame large enough for both child results. */
static __attribute__((noinline)) Atom *expose_shape(Typing *c, Atom *type) {
    Atom *t = weak_head(c, type);
    if (!form(t, "Pi", 2) && !form(t, "Sigma", 2)) return t;
    Atom *left = type_shape(c, arg(t, 1));
    Atom *right = left ? type_shape(c, arg(t, 2)) : NULL;
    if (!right) return NULL;
    if (left == arg(t, 1) && right == arg(t, 2)) return t;
    return atom_expr3(c->arena, arg(t, 0), left, right);
}

static bool fits_shape(Typing *c, const Local *ctx, Atom *actual, Atom *expected,
                       RelayCheckCursor *task) {
    if (!actual) return false;
    if (subsumes(c, ctx, actual, expected, task)) {
        if (task) task->comparison = (IndexComparison){0};
        return true;
    }
    reject(c, "type-mismatch");
    return false;
}

static bool check_body(Typing *c, const Local *ctx, Atom *x, Atom *expected, RelayCheckCursor *task) {
    if (!x || !expected || !spend(c)) return false;
    Atom *t = type_shape(c, expected);
    if (!t) return false;
    if (form(t, "Pi", 2) && (form(x, "Lam", 1) || form(x, "Lam", 2))) {
        Local inner = {arg(t, 1), ctx};
        if (form(x, "Lam", 2)) {
            if (level(c, ctx, arg(x, 1)) < 0) return false;
            if (!same(c, ctx, arg(x, 1), inner.domain)) {
                reject(c, "domain");
                return false;
            }
        }
        return check(c, &inner, arg(x, (unsigned)x->expr.len - 1), arg(t, 2));
    }
    if (form(t, "Sigma", 2) && form(x, "Pair", 2))
        return check(c, ctx, arg(x, 1), arg(t, 1)) &&
            check(c, ctx, arg(x, 2), open_body(c, arg(t, 2), arg(x, 1)));
    if (form(t, "Id", 3) && form(x, "Refl", 1)) {
        Atom *z = arg(x, 1);
        if (!check(c, ctx, z, arg(t, 1))) return false;
        if (equal_at(c, ctx, arg(t, 1), z, arg(t, 2)) &&
            equal_at(c, ctx, arg(t, 1), z, arg(t, 3))) return true;
        reject(c, "endpoints");
        return false;
    }
    if (task) task->shape = t;
    return fits_shape(c, ctx, read_term(c, READ_INFER, ctx, x, NULL, task), t, NULL);
}

/* Propose terms of the existing calculus. A constructor split is
 * admitted only if it covers the whole family without overlap. Choosing
 * the first matching equation would silently discard Relay answers. */
typedef struct EquationBranch {
    const TmEquation *rule;
    unsigned split, indices, parameters;
    Constructor *ctor;
    Atom **hypotheses, **domains;
} EquationBranch;

static Atom *equation_type(Typing *c, const TmDeclaration *decl) {
    Atom *type = decl->type;
    if (!abt_scope_check(c->signature, 0, type)) return outside(c, "equation-scope");
    if (!decl->dependent) {
        type = arg(decl->type, decl->count + 1);
        for (uint32_t i = decl->count; i; --i) {
            if (!spend(c)) return NULL;
            type = two(c, "Pi", arg(decl->type, i), type);
            if (!type) return NULL;
        }
    }
    SourceReading *saved = c->source;
    c->source = NULL;
    type = elaborate(c, type);
    c->source = saved;
    return type;
}

/* Keep the declared domains on the generated lambdas. The eliminator
 * supplies the earlier method binders, including the recursive hypotheses.
 * A split already closed its names in each branch. */
static Atom *equation_binders(Typing *c, Atom *body, Atom **names, size_t count,
                              Atom *type, size_t declared) {
    if (!body) return NULL;
    if (names && !abt_scope_check(c->signature, 0, body)) return outside(c, "equation-scope");
    Atom **domains = NULL;
    if (declared) {
        if (declared > count || declared > SIZE_MAX / sizeof *domains) return NULL;
        domains = arena_alloc(c->arena, declared * sizeof *domains);
        if (!domains) return NULL;
        for (size_t i = 0; i < declared; ++i) {
            if (!form(type, "Pi", 2)) return outside(c, "equation-signature");
            domains[i] = arg(type, 1);
            type = arg(type, 2);
        }
    }
    while (count) {
        --count;
        if (!spend(c)) return NULL;
        if (names && names[count]) body = abt_close(c->signature, c->arena, names[count], body);
        body = declared ? two(c, "Lam", domains[--declared], body) : one(c, "Lam", body);
        if (!body) return NULL;
    }
    return atom_has_vars(body) ? outside(c, "open-equation") : body;
}

/* A recursive call must keep its prefix and descend to a direct child.
 * Later operands apply the child's induction hypothesis. They can vary. */
static Atom *equation_descent(Typing *c, const EquationBranch *branch, Atom *term) {
    Atom *lhs = branch->rule->left;
    if (inputs(term) != inputs(lhs)) return outside(c, "recursive-equation");
    unsigned j = branch->split;
    for (unsigned i = 1; i < j - branch->indices; ++i)
        if (!atom_eq(arg(lhs, i), arg(term, i))) return outside(c, "recursive-equation");
    Atom *pattern = arg(lhs, j);
    Atom *result = NULL;
    for (unsigned i = branch->parameters; i < branch->ctor->arity; ++i) {
        if (!branch->ctor->fields[i]) continue;
        if (branch->ctor->fields[i]->shape == CHILD && atom_eq(arg(pattern, i+1), arg(term, j))) {
            /* An IH must never erase a different explicit index argument. */
            for (unsigned m = 0; m < branch->indices; ++m)
                if (!atom_eq(arg(branch->domains[i], branch->parameters + 1 + m),
                             arg(term, j - branch->indices + m)))
                    return outside(c, "recursive-index");
            result = branch->hypotheses[i];
            break;
        }
    }
    if (!result) return outside(c, "recursive-equation");
    for (unsigned i = j + 1; result && i <= inputs(term); ++i)
        result = two(c, "App", result, elaborate(c, arg(term, i)));
    return result;
}

static Atom *equation_in_branch(Typing *c, Atom *t, Atom *lhs, unsigned count) {
    while (count && t) {
        if (!spend(c)) return NULL;
        t = open_body(c, t, arg(lhs, count--));
    }
    return t;
}

/* In telescope order: the common prefix, the subject, constructor
 * fields, recursive hypotheses and the arguments after the split.
 * Close them all before peeling off the common outer binders. */
static Atom *equation_method(Typing *c, const TmEquation *eq, unsigned j,
                             Atom *pi, Family *f, Constructor *k) {
    Atom *lhs = eq->left, *pattern = arg(lhs, j);
    unsigned n = inputs(lhs), p = f->parameters, indices = f->arity - p;
    if (inputs(pattern) != k->arity || (!k->arity && pattern->kind != ATOM_SYMBOL))
        return outside(c, "equation-pattern");
    for (unsigned i = 1; i < j - indices; ++i)
        if (arg(lhs, i)->kind != ATOM_VAR) return outside(c, "equation-pattern");
    if (p) {
        Atom *applied = equation_in_branch(c, arg(pi, 1), lhs, j - 1);
        if (!applied) return NULL;
        for (unsigned i = 1; i <= p; ++i)
            if (!atom_eq(arg(applied, i), arg(pattern, i))) return outside(c, "equation-parameters");
    }
    size_t capacity = (size_t)n + 4u * (size_t)k->arity;
    if (capacity > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **names = arena_alloc(c->arena, capacity * sizeof *names);
    if (!names) return NULL;
    size_t count = 0;
    for (unsigned i = 1; i < j - indices; ++i) names[count++] = arg(lhs, i);
    for (unsigned i = 0; i <= indices; ++i) names[count++] = NULL;
    for (unsigned i = p; i < k->arity; ++i) names[count++] = arg(pattern, i+1);
    Atom **domains = names + capacity - k->arity;
    Atom **hyps = domains - k->arity;
    Atom *tail = k->type;
    for (unsigned i = 0; i < k->arity; ++i) {
        if (!spend(c)) return NULL;
        if (indices) {
            domains[i] = arg(tail, 1);
            tail = open_body(c, arg(tail, 2), arg(pattern, i+1));
            if (!tail) return NULL;
        }
        if (!k->fields[i]) { hyps[i] = NULL; continue; }
        VarId id;
        if (!fresh_var_id_try(&id)) return NULL;
        hyps[i] = atom_var_with_id(c->arena, "ih", id);
        if (!hyps[i]) return NULL;
    }
    for (unsigned i = 0; i < indices; ++i)
        if (!atom_eq(arg(tail, p+1+i), arg(lhs, j-indices+i)))
            return outside(c, "equation-indices");
    for (unsigned i = p; i < k->arity; ++i)
        if (hyps[i]) names[count++] = hyps[i];
    for (unsigned i = j + 1; i <= n; ++i) names[count++] = arg(lhs, i);
    for (size_t i = 0; i < count; ++i) {
        if (!names[i]) continue;
        if (names[i]->kind != ATOM_VAR) return outside(c, "equation-pattern");
        for (size_t m = 0; m < i; ++m)
            if (names[m] && atom_eq(names[m], names[i])) return outside(c, "equation-pattern");
    }
    EquationBranch branch = {eq, j, indices, p, k, hyps, domains};
    c->source->branch = &branch;
    Atom *body = elaborate(c, eq->body->source);
    c->source->branch = NULL;
    /* A later domain can refer to the matched constructor. Substitute
     * the pattern before closing the fields and induction hypotheses. */
    Atom *tail_type = n > j ? equation_in_branch(c, arg(pi, 2), lhs, j) : NULL;
    body = equation_binders(c, body, names, count, tail_type, n - j);
    for (unsigned i = 0; body && i < j; ++i) body = arg(body, 1);
    return body ? two(c, "Case", k->name, body) : NULL;
}

static Atom *equation_split(Typing *c, const TmEquation *first, Atom *type,
                            size_t start, size_t end) {
    unsigned j = inputs(first->left);
    while (j && arg(first->left, j)->kind == ATOM_VAR) --j;
    if (!j) return outside(c, "equation-pattern");
    Atom *pi = type;
    for (unsigned i = 1; i < j; ++i) {
        if (!form(pi, "Pi", 2)) return outside(c, "equation-pattern");
        pi = arg(pi, 2);
    }
    if (!form(pi, "Pi", 2)) return outside(c, "equation-pattern");
    Atom *domain = arg(pi, 1);
    Family *f = family(c, operator_name(domain));
    if (!f || inputs(domain) != f->arity) return outside(c, "equation-pattern");
    unsigned width = f->arity - f->parameters;
    if (j <= width) return outside(c, "equation-indices");
    for (unsigned i = 0; i < width; ++i) {
        Atom *slot = arg(domain, f->parameters + i + 1);
        if (!variable(slot) || natural(arg(slot, 1)) != width-1-i)
            return outside(c, "equation-indices");
    }
    Atom **cases = arena_alloc(c->arena, ((size_t)f->size + 1) * sizeof *cases);
    if (!cases) return NULL;
    memset(cases, 0, ((size_t)f->size + 1) * sizeof *cases);
    cases[0] = sym(c, "Cases");
    if (!cases[0]) return NULL;
    const TmProgram *program = c->source->program;
    for (size_t i = start; i < end; ++i) {
        const TmEquation *eq = program->equations[program->by_head[i].ordinal];
        if (inputs(eq->left) != inputs(first->left)) continue;
        if (!spend(c)) return NULL;
        Constructor *k = constructor(f, operator_name(arg(eq->left, j)));
        if (!k || !eq->local || eq->home) return outside(c, "equation-pattern");
        size_t slot = (size_t)(k - f->constructors) + 1;
        if (cases[slot]) return outside(c, "equation-overlap");
        size_t lo, hi;
        if (c->source->dependencies)
            space_theory_reads_note(c->source->dependencies, atom_symbol_current_id(k->name));
        tm_equation_range(program, atom_symbol_current_id(k->name), &lo, &hi);
        if (lo != hi) return outside(c, "equation-head");
        cases[slot] = equation_method(c, eq, j, pi, f, k);
        if (!cases[slot]) return NULL;
    }
    for (unsigned i = 0; i < f->size; ++i)
        if (!cases[i+1]) return outside(c, "equation-coverage");
    Atom *params = atom_unit(c->arena);
    if (f->parameters)
        params = atom_expr(c->arena, domain->expr.elems + 1, f->parameters);
    Atom *indices = sym(c, "Indices"), *motive = arg(pi, 2);
    if (!params || !indices) return NULL;
    Atom **args = arena_alloc(c->arena, ((size_t)width+1) * sizeof *args);
    if (!args) return NULL;
    args[0] = indices;
    for (unsigned i = 0; i < width; ++i) {
        args[i+1] = local_index(c, width-i);
        if (!args[i+1]) return NULL;
    }
    for (unsigned i = 0; motive && i <= width; ++i) motive = one(c, "Lam", motive);
    Atom *fields[] = {sym(c, "IndG"), f->name,
        weaken(c, atom_expr_prepend(c->arena, sym(c, "Params"), params), 1),
        weaken(c, motive, (int64_t)width + 1),
        atom_expr(c->arena, cases, (size_t)f->size + 1),
        atom_expr(c->arena, args, (size_t)width + 1), local_index(c, 0)};
    for (unsigned i = 0; i < 7; ++i) if (!fields[i]) return NULL;
    return equation_binders(c, atom_expr(c->arena, fields, 7), NULL, j, type, j);
}

static Atom *read_equation_function(Typing *c, const TmEquation *eq,
                                    const TmDeclaration *decl, bool split,
                                    size_t start, size_t end) {
    SourceReading *source = c->source;
    for (EquationReading *r = source->read; r; r = r->next)
        if (r->rule == eq)
            return r->function ? r->function : outside(c, "recursive-equation");
    EquationReading *entry = arena_alloc(c->arena, sizeof *entry);
    if (!entry) return NULL;
    *entry = (EquationReading){.rule = eq, .next = source->read};
    source->read = entry;
    Atom *type = decl ? equation_type(c, decl) : NULL;
    if (decl && !type) return NULL;
    const EquationBranch *saved = source->branch;
    source->branch = NULL;
    Atom *body;
    if (split) {
        body = equation_split(c, eq, type, start, end);
    } else {
        unsigned n = inputs(eq->left);
        body = equation_binders(c, elaborate(c, eq->body->source),
                                eq->left->expr.elems + 1, n, type, type ? n : 0);
    }
    source->branch = saved;
    if (!body) return NULL;
    entry->function = decl ? two(c, "Ann", type, body) : body;
    return entry->function;
}

/* A closed development installs its checked function and its ordinary
 * equations together. Read the latter only at the declared telescope.
 * The body is reconstructed from the current rules, never from the
 * previously admitted definition of that name. */
static bool source_callable(Typing *c, const TmProgram *program, Atom *head) {
    if (available(c, head)) return true;
    const TmDeclaration *decl = tm_declaration(program, head);
    Defined *d = decl && !decl->schema ? definition(c, head) : NULL;
    if (!d || d->opaque) return false;
    /* A previously written arrow type stays on the ordinary
     * equation. Compare its telescope using the same reading as the
     * body, without installing a second type under the name. */
    Atom *type = decl->dependent ? decl->type : equation_type(c, decl);
    return type && atom_eq(type, arg(d->annotated, 1));
}

/* Keep the equation lookup and its temporaries off the recursive path
 * through every mathematical binder. The original term means no rule. */
static __attribute__((noinline)) Atom *read_equation_call(Typing *c, Atom *term) {
    const TmProgram *program = c->source->program;
    Atom *head = arg(term, 0);
    size_t first, end;
    /* A missing head can become callable. The shared head clocks also
     * cover open rules, which can affect every lookup in the reading. */
    if (c->source->dependencies)
        space_theory_reads_note(c->source->dependencies, atom_symbol_current_id(head));
    tm_equation_range(program, atom_symbol_current_id(head), &first, &end);
    if (first == end) return term;
    unsigned n = inputs(term);
    if (!n || n == UINT32_MAX || !source_callable(c, program, head) ||
        cetta_relay_word_has_meaning(c->signature, atom_symbol_current_id(head)))
        return outside(c, "equation-head");
    const EquationBranch *branch = c->source->branch;
    if (branch && atom_symbol_current_id(head) == branch->rule->head)
        return equation_descent(c, branch, term);
    const TmDeclaration *decl = tm_declaration(program, head);
    if (decl && (decl->schema || decl->next != UINT32_MAX ||
        (decl->dependent ? decl->count < n : decl->count != n)))
        return outside(c, "equation-signature");
    for (const TmStrategy *s = program->strategies; s; s = s->next)
        if (s->head == atom_symbol_current_id(head)) return outside(c, "equation-demand");
    const TmEquation *selected = NULL;
    bool split = false;
    for (size_t i = first; i < end; ++i) {
        const TmEquation *eq = program->equations[program->by_head[i].ordinal];
        if (inputs(eq->left) != n) continue;
        if (!eq->local || eq->home)
            return outside(c, "equation-pattern");
        if (selected || !eq->projection) split = true;
        if (!selected) selected = eq;
    }
    if (!selected) return outside(c, "equation-arity");
    Atom *result = read_equation_function(c, selected, decl, split, first, end);
    for (unsigned i = 1; result && i <= n; ++i) {
        if (!spend(c)) return NULL;
        result = two(c, "App", result, elaborate(c, arg(term, i)));
    }
    return result;
}

/* A reference has a small head in the current, already checked
 * signature. Bare names are never equations. Keep the written syntax
 * of code; check it in the same signature when entering the modality. */
static Atom *elaborate_body(Typing *c, Atom *term) {
    if (!term || term->kind != ATOM_EXPR || !term->expr.len || form(term, "quote", 1))
        return term;
    if (!spend(c)) return NULL;
    if (c->source && arg(term, 0)->kind == ATOM_SYMBOL) {
        Atom *call = read_equation_call(c, term);
        if (call != term) return call;
    }
    /* A runtime closure binds its captured values outside the
     * parameter. Open those binders in lexical order, exactly as
     * application does. This gives no typing privilege to Closure:
     * the resulting term still has to check at the requested type. */
    if (form(term, "Closure", 2) || form(term, "Closure", 3)) {
        Atom *env = arg(term, 1), *body = arg(term, 2);
        if (env->kind != ATOM_EXPR || !env->expr.len || !is(arg(env, 0), "Env") ||
            env->expr.len >= UINT32_MAX) return reject(c, "malformed-closure");
        for (CettaExprIndex i = 1; i < env->expr.len; ++i) {
            if (!form(body, "Lam", 1)) return reject(c, "malformed-closure");
            if (!spend(c)) return NULL;
            body = open_body(c, arg(body, 1), env->expr.elems[i]);
            if (!body) return NULL;
        }
        if (!form(body, "Lam", 1) && !form(body, "Lam", 2))
            return reject(c, "malformed-closure");
        return elaborate(c, body);
    }
    if (term->expr.len >= 2 && is(arg(term, 0), "Ref")) {
        Atom *name = arg(term, 1);
        Defined *it = definition(c, name);
        if (!it) return outside(c, "unknown-definition");
        Atom *result = c->expand && !it->opaque ? it->annotated :
                       term->expr.len == 2 ? term : one(c, "Ref", name);
        for (CettaExprIndex i = 2; result && i < term->expr.len; ++i)
            result = two(c, "App", result, elaborate(c, term->expr.elems[i]));
        return result;
    }
    Atom **fields = NULL;
    for (CettaExprIndex i = 0; i < term->expr.len; ++i) {
        Atom *child = term->expr.elems[i];
        Atom *expanded = elaborate(c, child);
        if (!expanded) return NULL;
        if (expanded != child && !fields) {
            if (term->expr.len > SIZE_MAX / sizeof *fields) return NULL;
            fields = arena_alloc(c->arena, term->expr.len * sizeof *fields);
            if (!fields) return NULL;
            memcpy(fields, term->expr.elems, i * sizeof *fields);
        }
        if (fields) fields[i] = expanded;
    }
    return fields ? atom_expr(c->arena, fields, term->expr.len) : term;
}

/* Read omissions only after the written judgment has failed. Each
 * proposal returns to the ordinary checker with the entire telescope.
 * The expected type and the types of supplied fields constrain the same
 * parameter slots. No assignment escapes the current binder context. */
static bool require_field(Typing *c, const Local *ctx, Atom *equation) {
    /* A field under a binder has a dependent obligation. Close it in its
     * actual telescope so no free object index reaches the observer. */
    for (const Local *at = read_context(c, ctx); at && equation; at = at->outer)
        equation = two(c, "Under", at->domain, one(c, "Lam", equation));
    Atom *rest = c->obligations ? c->obligations : atom_unit(c->arena);
    c->obligations = equation && rest ? atom_expr_prepend(c->arena, equation, rest) : NULL;
    return c->obligations != NULL;
}

static bool require_equality(Typing *c, const Local *ctx, Atom *domain, Atom *a, Atom *b) {
    if (!domain || !a || !b) return false;
    if ((!atom_has_vars(a) && !atom_has_vars(b)) || atom_eq(a, b)) return true;
    Atom *args[] = {sym(c, "type:equal"), domain, a, b, c->limit};
    return args[0] && require_field(c, ctx, atom_expr(c->arena, args, c->limit ? 5 : 4));
}

/* A constructor can fix one index even with an unresolved parameter.
 * Project only syntax from the declared result. Neither an untyped
 * operand nor the resulting proposal is sent to reduction. */
static Atom *result_hint(Typing *c, Atom *term) {
    if (!term) return NULL;
    for (Family *f = c->families; f; f = f->older) {
        Constructor *k = constructor(f, operator_name(term));
        if (!k || inputs(term) != k->arity) continue;
        Atom *pi = k->type;
        for (unsigned j = 1; j <= k->arity; ++j) {
            if (!spend(c)) return NULL;
            pi = open_body(c, arg(pi, 2), arg(term, j));
            if (!pi) return NULL;
        }
        return pi;
    }
    return NULL;
}

/* A requested head constrains the form of a proposal only. The
 * declaration's variables do not belong to the caller's context. */
typedef enum { TYPE_PREFIX, DATA_RESULT, PROJECT_FIELDS } ArgumentLayout;

typedef struct {
    Atom *hint, *temporary, *candidate, *obligations, *required_head;
    bool full_only;
} FieldProbe;

static Atom *propose_arguments(Typing *, const Local *, Atom *, RelaySolution **,
                               ArgumentLayout, bool *, FieldProbe *);

static Atom *probe_field(Typing *c, const Local *ctx, Atom *term, FieldProbe *field) {
    Typing probe = *c;
    probe.obligations = NULL;
    Atom *type = infer(&probe, ctx, term);
    Atom *proposed = term;
    if (!type && probe.result.reason && c->episode->completion == CETTA_EVAL_COMPLETE) {
        probe.result = (RelayJudgment){.steps = probe.result.steps};
        /* A partial reading is a product and cannot be the requested
         * rigid data type. Check a full proposal before inferring an
         * unused function from the very same operands. */
        if (field && field->required_head && !atom_has_vars(term)) {
            Typing full = probe;
            Atom *candidate = propose_arguments(&full, ctx, term, NULL, PROJECT_FIELDS, NULL, field);
            Atom *t = candidate ? weak_head(&full, infer(&full, ctx, candidate)) : NULL;
            probe.result.steps = full.result.steps;
            if (t && !full.result.reason && !full.obligations &&
                cetta_dependent_same_head(field->required_head, t)) {
                type = t;
                proposed = candidate;
            }
        }
        if (!type && !(field && field->full_only) && c->episode->completion == CETTA_EVAL_COMPLETE) {
            proposed = fill(&probe, ctx, term, field ? field->hint : NULL);
            if (proposed && proposed != term && !atom_has_vars(proposed))
                type = infer(&probe, ctx, proposed);
        }
    }
    if (type) type = weak_head(&probe, type);
    c->result.steps = probe.result.steps;
    if (c->episode->completion != CETTA_EVAL_COMPLETE)
        return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    if (field) {
        field->candidate = proposed;
        field->obligations = probe.obligations;
    }
    if (type && !probe.result.reason) return type;
    return field ? result_hint(c, proposed) : NULL;
}

static bool same_input(const void *a, const void *b) {
    return atom_eq((Atom *)a, (Atom *)b);
}

/* Asking for a domain exports only the type, or the absence of a hint.
 * A caller asking for the proposed term or its obligations still needs
 * its own probe. A missing hint cannot refute the enclosing judgment. */
static Atom *field_type(Typing *c, const Local *ctx, Atom *term) {
    CettaMamReadFrame *frame = c->memo ? c->memo->fields : NULL;
    if (!frame || frame->scope != ctx || c->result.reason || c->probing ||
        c->source || c->retained || !atom_is_exact_data(term) || term->kind != ATOM_EXPR)
        return probe_field(c, ctx, term, NULL);

    uint32_t hash = atom_hash(term);
    const CettaMamProbe *hit = cetta_mam_probe_find(frame, ctx, hash, term, same_input);
    if (hit && replay(c, hit->debit)) {
        /* Enclosing reads may outlive this particular binder. */
        observe_dependency(c);
        return hit->result;
    }
    uint64_t start = c->result.steps, serial = frame->serial;
    CettaMamReadClock names = c->memo->names;
    ArenaMark mark = arena_mark(c->arena);
    Atom *answer = probe_field(c, ctx, term, NULL);
    if (!answer) discard_reads(c, mark, serial);
    if (!c->result.reason && c->episode->completion == CETTA_EVAL_COMPLETE &&
        c->result.steps != UINT64_MAX && (!answer || atom_is_exact_data(answer)))
        cetta_mam_probe_save(frame, ctx, names, c->memo->names, hash, term, answer,
                             c->result.steps - start);
    return answer;
}

/* Rigid family and constructor applications expose their arguments.
 * Never project through a binder or invert an arbitrary function. */
static CettaExprLen rigid_fields(void *context, Atom *term) {
    Typing *c = context;
    Atom *head = arg(term, 0);
    for (Family *f = c->families; f; f = f->older)
        if (atom_eq(f->name, head) || constructor(f, head)) return term->expr.len - 1;
    return 0;
}

static int64_t parameter_index(Atom *term) {
    return variable(term) ? natural(arg(term, 1)) : -1;
}

static bool parameter_visit(void *context) {
    return spend(context);
}

static Atom *parameter_head(void *context, Atom *term) {
    Typing *c = context;
    if (!form(term, "App", 2) && !form(term, "Ref", 1) && !form(term, "Ann", 2)) return NULL;
    Typing probe = *c;
    Atom *exposed = weak_head(&probe, term);
    c->result.steps = probe.result.steps;
    return exposed;
}

static Atom *read_parameter(Typing *c, Atom *domain, Atom *actual, unsigned index) {
    const CettaDependentProjection projection =
        {c, parameter_visit, parameter_index, rigid_fields, parameter_head};
    return cetta_dependent_project(&projection, domain, actual, index);
}

/* Every omitted index must be visible in the result or the type of
 * a written field. A hidden field cannot justify another omission.
 * In particular, a vector tail says nothing about the missing head. */
static Atom *constructor_result(Typing *c, const Family *f, const Constructor *k, unsigned missing) {
    Atom *tail = k->type;
    for (unsigned i = 0; i < missing; ++i) tail = arg(tail, 2);
    Atom *result = tail;
    for (unsigned i = missing; i < k->arity; ++i) result = arg(result, 2);
    for (unsigned i = f->parameters; i < missing; ++i) {
        if (read_parameter(c, result, result, k->arity - i - 1)) continue;
        Atom *pi = tail;
        unsigned j = missing;
        for (; j < k->arity; ++j, pi = arg(pi, 2)) {
            Atom *type = arg(pi, 1);
            if (read_parameter(c, type, type, j - i - 1)) break;
        }
        if (j == k->arity) return NULL;
    }
    return result;
}

static Atom *temporary_index(Typing *c) {
    VarId id;
    if (c->memo) cetta_mam_observe(&c->memo->names);
    return fresh_var_id_try(&id) ? atom_var_with_id(c->arena, "index", id) : NULL;
}

/* Field types stored with a declaration may still name definitions.
 * Export a recovered field just as if it had been written. */
static Atom *projected_field(Typing *c, Atom *value) {
    return c->expand ? elaborate(c, value) : value;
}

/* Open the telescope with the constructor's written suffix or the known
 * arguments of a function. A provisional slot can expose the element type
 * of a tail or the carrier of a path. Only closed proposals survive. */
static Atom *field_hint(Typing *c, Atom *pi, Atom *term, unsigned slot, unsigned missing,
                        unsigned field, Atom **temporary, const Applied *args) {
    for (unsigned j = slot; j < field; ++j) {
        if (!spend(c)) return NULL;
        Atom *value = args ? args[j].term : j < missing ? NULL : arg(term, j - missing + 1);
        if (!value) *temporary = value = temporary_index(c);
        if (!value) return NULL;
        pi = open_body(c, arg(pi, 2), value);
        if (!pi) return NULL;
    }
    return arg(pi, 1);
}

typedef struct Fields {
    struct Fields *outer;
    Atom *term, *expected, *result, **args;
    unsigned arity, missing, parameters, level_parameter;
    unsigned pending_field;
    Atom *pending;
    Atom *pi;
    unsigned next;
    bool changed;
} Fields;

static Atom *parameter_at(Typing *c, const Local *ctx, Fields *s, Atom *pi, unsigned slot) {
    unsigned missing = s->missing, arity = s->arity;
    Atom *suggested = read_parameter(c, s->result, s->expected, arity - slot - 1);
    if (suggested || c->result.reason) return suggested;
    Atom *scan = pi;
    for (unsigned j = slot; j < missing; ++j) scan = arg(scan, 2);
    for (unsigned i = missing; i < arity; ++i, scan = arg(scan, 2)) {
        Atom *domain = arg(scan, 1);
        unsigned index = i - slot - 1;
        if (!read_parameter(c, domain, domain, index)) continue;
        Atom *written = s->args[i + 1] ? s->args[i + 1] : arg(s->term, i - missing + 1);
        FieldProbe field = {0};
        if (slot && !variable(domain))
            field.hint = field_hint(c, pi, s->term, slot, missing, i, &field.temporary, NULL);
        Atom *actual = probe_field(c, ctx, written, &field);
        Atom *found = read_parameter(c, domain, actual, index);
        if (found && field.candidate && !atom_has_vars(field.candidate))
            s->args[i + 1] = field.candidate;
        if (found && !atom_has_vars(found))
            return slot >= s->parameters ? projected_field(c, found) : found;
        /* In the last index there is at most one provisional slot.
         * Keep the open tail together with its projected length and
         * obligations. Re-reading inferred successors as fresh source
         * would ask once per successor for the same missing length. */
        if (found && slot >= s->parameters && slot + 1 == missing && field.candidate &&
            (!field.temporary || (free_of(field.candidate, field.temporary) &&
                                  (!field.obligations || free_of(field.obligations, field.temporary)) &&
                                  free_of(found, field.temporary)))) {
            s->args[i + 1] = field.candidate;
            s->pending_field = i;
            s->pending = field.obligations;
            c->inserted = true;
            return found;
        }
        if (c->result.reason) return NULL;
    }
    return NULL;
}

/* A returning field has already paid for its place in the telescope.
 * Substitute it before reading the next domain, even if the previous
 * visit ended inside a nested constructor. */
static Atom *fill_fields(Typing *c, const Local *ctx, Fields *s,
                         FillReading *reading, Atom *ready) {
    for (; s->next < s->arity; ++s->next) {
        unsigned i = s->next;
        if (!ready && (!form(s->pi, "Pi", 2) || !spend(c))) return NULL;
        Atom *domain = arg(s->pi, 1);
        Atom *x;
        if (i < s->missing) {
            x = parameter_at(c, ctx, s, s->pi, i);
            if (!x && !c->result.reason) {
                if (!s->result) return s->term;
                VarId id;
                if (c->memo) cetta_mam_observe(&c->memo->names);
                if (!fresh_var_id_try(&id)) return NULL;
                x = atom_var_with_id(c->arena, i < s->parameters ? "parameter" : "index", id);
                Atom *need = s->level_parameter == i
                    ? one(c, "IsType", x) : two(c, "Has", x, domain);
                if (!require_field(c, ctx, need)) return NULL;
                c->inserted = true;
            }
        } else if (s->missing && s->args[i + 1]) {
            x = s->args[i + 1];
            if (i == s->pending_field && s->pending) {
                if (!c->obligations) c->obligations = s->pending;
                else for (CettaExprIndex j = s->pending->expr.len; j; --j)
                    if (!require_field(c, NULL, arg(s->pending, j - 1))) return NULL;
            }
        } else {
            Atom *written = arg(s->term, i - s->missing + 1);
            if (ready) {
                x = ready;
                ready = NULL;
            } else if (written->kind == ATOM_VAR && s->level_parameter == i) {
                if (!require_field(c, ctx, one(c, "IsType", written))) return NULL;
                x = written;
            } else if (reading) {
                reading->input = written;
                reading->domain = domain;
                return NULL;
            } else x = fill(c, ctx, written, domain);
            s->changed |= x != written;
        }
        if (!x) return NULL;
        s->args[i + 1] = x;
        if (i + 1 < s->arity) s->pi = open_body(c, arg(s->pi, 2), x);
    }
    return s->changed ? atom_expr(c->arena, s->args, (size_t)s->arity + 1) : s->term;
}

static Atom *fill_spine(Typing *c, const Local *ctx, Atom *term, Atom *expected,
                        const Family *f, const Constructor *k, FillReading *reading) {
    unsigned arity = k ? k->arity : f->arity;
    unsigned supplied = inputs(term);
    if (!arity || supplied > arity) return term;
    unsigned missing = arity - supplied;
    /* A product target asks for a function. Its binders supply the
     * trailing arguments. Only the remaining leading slots can be
     * implicit. Lift the whole written prefix under the new binders
     * and check the resulting lambda at the original target. */
    if (missing && form(expected, "Pi", 2)) {
        unsigned slots = 0;
        for (Atom *rest = expected; slots < missing && form(rest, "Pi", 2); rest = arg(rest, 2)) {
            if (!spend(c)) return NULL;
            ++slots;
        }
        Atom *args = supplied ? term : atom_expr(c->arena, &term, 1);
        Atom *body = args ? head_spine(c, operator_name(term), args, slots) : NULL;
        for (unsigned j = 0; j < slots && body; ++j) body = one(c, "Lam", body);
        if (!body) return NULL;
        c->inserted = true;
        return fill(c, ctx, body, expected);
    }
    Atom *result = missing && k ? constructor_result(c, f, k, missing) : NULL;
    /* A family produces a sort, so only its supplied indices can
     * determine an omitted parameter. Never guess a missing index. */
    if (missing && (k ? !result : missing > f->parameters)) return term;
    Atom *pi = k ? k->type : f->type;
    Atom **args = arena_alloc(c->arena, ((size_t)arity + 1) * sizeof *args);
    if (!args) return NULL;
    if (missing) memset(args, 0, ((size_t)arity + 1) * sizeof *args);
    Fields fields = {.term = term, .expected = expected, .result = result, .args = args,
                     .arity = arity, .missing = missing, .parameters = f->parameters,
                     .level_parameter = f->base ? f->level_parameter : UINT_MAX,
                     .pi = pi, .changed = missing != 0};
    args[0] = operator_name(term);
    /* A provisional slot belongs to its solver. Only an explicitly
     * supplied telescope outside a binder can yield a written field. */
    if (!reading || ctx || missing) return fill_fields(c, ctx, &fields, NULL, NULL);
    Fields *frame = reading->free;
    if (frame) reading->free = frame->outer;
    else frame = arena_alloc(c->arena, sizeof *frame);
    if (!frame) return NULL;
    fields.outer = reading->later;
    *frame = fields;
    reading->later = frame;
    return NULL;
}

/* Arithmetic at Nat elaborates to the existing eliminator. The step
 * body is under the predecessor and the induction hypothesis. */
static Atom *nat_iterate(Typing *c, Atom *left, Atom *base, Atom *body) {
    Atom *step = one(c, "Lam", one(c, "Lam", body));
    Atom *cases = two(c, "Cases", two(c, "Case", sym(c, "zero"), base),
                      two(c, "Case", sym(c, "succ"), step));
    Atom *params = sym(c, "Params"), *indices = sym(c, "Indices");
    if (!params || !indices) return NULL;
    Atom *parts[] = {sym(c, "IndG"), sym(c, "Nat"), atom_expr(c->arena, &params, 1),
                     one(c, "Lam", sym(c, "Nat")), cases, atom_expr(c->arena, &indices, 1), left};
    for (unsigned i = 0; i < 7; ++i) if (!parts[i]) return NULL;
    return atom_expr(c->arena, parts, 7);
}

static Atom *nat_addition(Typing *c, Atom *left, Atom *right) {
    return nat_iterate(c, left, right, one(c, "succ", local_index(c, 0)));
}

static Atom *nat_product(Typing *c, Atom *left, Atom *right) {
    Atom *step = nat_addition(c, weaken(c, right, 2), local_index(c, 0));
    return nat_iterate(c, left, sym(c, "zero"), step);
}

static bool integer_atom(Atom *x) {
    return x && x->kind == ATOM_GROUNDED &&
        (x->ground.gkind == GV_INT || x->ground.gkind == GV_BIGINT);
}

/* Sharing a half with a lambda costs roughly as much syntax as sixteen
 * successors. Below twice that cost the unary prefix is smaller. */
enum { UNARY_PREFIX = 32 };

/* Read high bits first. Each step builds one actual constructor or
 * doubling application. The same prefix that repeated halving would
 * reach is now available without keeping a recursion stack or a bignum. */
static Atom *read_numeral(Typing *c, Atom *term, Numeral *n) {
    int64_t small = natural(term);
    if (term->ground.gkind == GV_INT && small < 0) return term;
    bool compact = small < 0 || small > UNARY_PREFIX;
    CettaBigInteger value, high;
    cetta_big_init(&value);
    cetta_big_init(&high);
    Atom *result = NULL;
    if (compact && !cetta_big_set_atom(&value, term)) goto end;
    if (compact && cetta_big_sign(&value) < 0) { result = term; goto end; }
    if (!n->prefix) {
        n->successors = small;
        if (compact) {
            if (!spend(c) || !cetta_big_bit_length(&value, &n->bits)) goto end;
            for (unsigned k = UNARY_PREFIX; k && n->bits; k >>= 1) --n->bits;
            if (!cetta_big_fdiv_2exp(&high, &value, n->bits) ||
                !cetta_big_fits_i64(&high, &n->successors)) goto end;
            if (n->successors > UNARY_PREFIX) {
                ++n->bits;
                n->successors /= 2;
            }
        }
        n->prefix = sym(c, "zero");
        if (!n->prefix) goto end;
    }
    while (n->successors > 0) {
        if (!spend(c)) goto end;
        n->prefix = one(c, "succ", n->prefix);
        if (!n->prefix) goto end;
        --n->successors;
    }
    while (n->bits) {
        if (!spend(c) || !cetta_big_fdiv_2exp(&high, &value, n->bits - 1)) goto end;
        Atom *x = local_index(c, 0);
        Atom *twice = two(c, "Lam", sym(c, "Nat"), nat_addition(c, x, x));
        Atom *doubled = two(c, "App", twice, n->prefix);
        n->prefix = cetta_big_mod_u64(&high, 2) ? one(c, "succ", doubled) : doubled;
        if (!n->prefix) goto end;
        --n->bits;
    }
    result = n->prefix;
end:
    cetta_big_free(&high);
    cetta_big_free(&value);
    return result;
}

/* Numeric notation in a type has no host dispatch. Use the same exact
 * integer operations for machine-sized and larger operands. */
static Atom *integer_binary(Arena *arena, CettaExactIntegerV1Operation op, Atom *a, Atom *b) {
    CettaBigInteger x, y;
    cetta_big_init(&x);
    cetta_big_init(&y);
    Atom *result = cetta_big_set_atom(&x, a) && cetta_big_set_atom(&y, b) &&
        cetta_big_operation(op, &x, &x, &y)
        ? cetta_big_atom(arena, &x) : NULL;
    cetta_big_free(&y);
    cetta_big_free(&x);
    return result;
}

/* Only the closed grammar of numerals, successor, sums and products has
 * a direct arithmetic comparison. Anything else goes back to ordinary
 * elaboration and conversion, including open and quoted syntax. */
static bool index_value(Typing *c, Atom *x, CettaBigInteger *out) {
    if (!spend(c)) return false;
    if (integer_atom(x))
        return cetta_big_set_atom(out, x) && cetta_big_sign(out) >= 0;
    if (is(x, "zero")) return cetta_big_set_i64(out, 0);
    bool next = form(x, "succ", 1);
    if (!next && !(arithmetic(x) && available(c, arg(x, 0)))) return false;
    if (!index_value(c, arg(x, 1), out)) return false;
    CettaBigInteger y;
    cetta_big_init(&y);
    bool ok = (next ? cetta_big_set_i64(&y, 1) : index_value(c, arg(x, 2), &y)) &&
              cetta_big_operation(next ? CETTA_EXACT_INTEGER_V1_ADD : arithmetic_op(x), out, out, &y);
    cetta_big_free(&y);
    return ok;
}

/* Match the resident natural family, including both constructor types.
 * index_value checks each operator against the current signature. */
static bool natural_arithmetic(Typing *c, Atom *type) {
    if (!is(type, "Nat")) return false;
    Family *f = family(c, type);
    return f && f->natural;
}

static bool compare_indices(Typing *c, Atom *type, Atom *a, Atom *b) {
    if (!a || !b || !natural_arithmetic(c, type)) return false;
    CettaBigInteger x, y;
    cetta_big_init(&x);
    cetta_big_init(&y);
    bool known = index_value(c, a, &x) && index_value(c, b, &y);
    if (known && cetta_big_cmp(&x, &y) != 0) reject(c, "not-convertible");
    cetta_big_free(&y);
    cetta_big_free(&x);
    return known;
}

typedef struct { Atom *value; bool used; } FieldDependency;

static Atom *use_field(void *context) {
    FieldDependency *field = context;
    field->used = true;
    return field->value;
}

/* Preserve the native literals used by ordinary equations. A field
 * mentioned by the rest of the constructor's type is also an index.
 * It must match the same checked witness in a dependent pattern. */
static Atom *export_fields(Typing *c, Atom *source, Atom *checked) {
    if (source == checked || !source || !checked) return checked;
    if (integer_atom(source)) return source;
    if (source->kind != ATOM_EXPR || checked->kind != ATOM_EXPR ||
        !source->expr.len || source->expr.len != checked->expr.len ||
        !atom_eq(arg(source, 0), arg(checked, 0))) return checked;
    Atom *head = arg(checked, 0);
    if (head->kind != ATOM_SYMBOL) return checked;
    Constructor *ctor = NULL;
    for (Family *f = c->families; f && !ctor; f = f->older) ctor = constructor(f, head);
    if (!ctor && !form(checked, "Pair", 2)) return checked;
    Atom *rest = ctor ? ctor->type : NULL;
    if (!spend(c)) return NULL;
    Atom **fields = NULL;
    for (CettaExprIndex i = 1; i < checked->expr.len; ++i) {
        if (rest) rest = form(rest, "Pi", 2) ? arg(rest, 2) : NULL;
        Atom *field = export_fields(c, arg(source, i), arg(checked, i));
        if (!field) return NULL;
        if (field == arg(checked, i)) continue;
        if (rest) {
            FieldDependency use = {arg(checked, i), false};
            if (!abt_subst_demand(c->signature, c->arena, 0, use_field, &use, rest)) return NULL;
            if (use.used) continue;
        }
        if (!fields) {
            fields = arena_alloc(c->arena, checked->expr.len * sizeof *fields);
            if (!fields) return NULL;
            memcpy(fields, checked->expr.elems, checked->expr.len * sizeof *fields);
        }
        fields[i] = field;
    }
    return fields ? atom_expr(c->arena, fields, checked->expr.len) : checked;
}

/* Elaboration can turn a numeral into a constructor tree or arithmetic
 * into an eliminator. Keep that witness for dependent substitution, while
 * passing the native number on to the next ordinary arithmetic operation. */
static void export_number(Typing *c, Atom *source) {
    if (!c->result.normal) return;
    if (!is(c->result.type, "Nat")) {
        Atom *value = export_fields(c, source, c->result.normal);
        if (value != c->result.normal) {
            c->result.witness = c->result.normal;
            c->result.normal = value;
        }
        return;
    }
    Atom *number = NULL;
    if (integer_atom(source)) number = source;
    else if (arithmetic(source) && natural_arithmetic(c, c->result.type)) {
        CettaBigInteger value;
        cetta_big_init(&value);
        if (index_value(c, source, &value)) number = cetta_big_atom(c->arena, &value);
        cetta_big_free(&value);
    }
    if (number && number != c->result.normal) {
        c->result.witness = c->result.normal;
        c->result.normal = number;
    }
}

/* Constructors inspect the outside of the number. Exposing one layer
 * leaves the predecessor in the same representation as the input. This
 * works for a compact numeral without expanding its entire unary tree.
 * A repeated slot or a structured sibling may constrain the predecessor
 * elsewhere, so those patterns keep the whole checked witness. */
static Atom *natural_view(const TmProgram *program, Arena *arena, Atom *call,
                          unsigned position, Atom *number, Atom *witness,
                          CettaEvalEpisode *episode, RelayInputCursor *cursor) {
    if (!integer_atom(number)) return number;
    if (!cursor->end) {
        size_t i, end;
        tm_equation_range(program, SYMBOL_ID_NONE, &i, &end);
        if (i != end) return witness;
        tm_equation_range(program, tm_equation_head(call), &cursor->i, &cursor->end);
    }
    for (; cursor->i < cursor->end; ++cursor->i) {
        if (!cetta_eval_episode_step(episode, 1)) return NULL;
        const TmEquation *eq = program->equations[program->by_head[cursor->i].ordinal];
        Atom *lhs = eq->left;
        if (eq->projection || lhs->kind != ATOM_EXPR || lhs->expr.len != call->expr.len)
            continue;
        Atom *pattern = arg(lhs, position);
        if (integer_atom(pattern)) continue;
        if (pattern->kind == ATOM_VAR) {
            for (CettaExprIndex j = 1; j < lhs->expr.len; ++j)
                if (j != position && !free_of(lhs->expr.elems[j], pattern)) return witness;
            continue;
        }
        bool next = form(pattern, "succ", 1) && arg(pattern, 1)->kind == ATOM_VAR;
        if (!next && !is(pattern, "zero")) return witness;
        for (CettaExprIndex j = 1; j < lhs->expr.len; ++j) {
            if (j == position) continue;
            Atom *sibling = lhs->expr.elems[j];
            if (sibling->kind != ATOM_VAR || (next && atom_eq(sibling, arg(pattern, 1))))
                return witness;
        }
        cursor->expose = true;
    }
    if (!cursor->expose) return number;
    if (natural(number) == 0) return atom_symbol(arena, "zero");
    Atom *tail = integer_binary(arena, CETTA_EXACT_INTEGER_V1_ADD, number, atom_int(arena, -1));
    return tail ? atom_expr2(arena, atom_symbol(arena, "succ"), tail) : NULL;
}

Atom *relay_natural_argument(const TmProgram *program, Arena *arena, Atom *call,
                            unsigned position, Atom *number, Atom *witness) {
    return natural_view(program, arena, call, position, number, witness, NULL,
                        &(RelayInputCursor){0});
}

/* A dependent result can be lost when a pair or reflexivity proof
 * synthesizes a constant fibre or a smaller carrier. Read the actual
 * telescope of a fully supplied lambda prefix and check its body at
 * the caller's result type. Try weakening first, then abstract the
 * actual operands in the result. The function ascription remains
 * visible, including any dependencies on those operands. */
static Atom *ascribe_call(Typing *c, const Local *ctx, Atom *term, Atom *expected,
                          Atom *head, size_t count, bool dependent, bool naturals) {
    typedef struct { Local binder; bool written; Atom *input; } Slot;
    if (count > SIZE_MAX / sizeof(Slot) || count > INT64_MAX) return NULL;
    Slot *slots = arena_alloc(c->arena, count * sizeof *slots);
    if (!slots) return NULL;
    for (size_t i = count; i; --i) {
        if (!application(term, &term, &slots[i-1].input)) return NULL;
    }
    const Local *inner = ctx;
    for (size_t i = 0; i < count; ++i) {
        if (!lambda(head) || !spend(c)) return NULL;
        Atom *domain, *at;
        slots[i].written = form(head, "Lam", 2);
        if (slots[i].written) {
            domain = fill(c, inner, arg(head, 1), NULL);
            if (!domain || level(c, inner, domain) < 0) return NULL;
            at = domain;
            for (size_t j = i; j && at; --j) {
                if (!spend(c)) return NULL;
                at = open_body(c, at, weaken(c, slots[j-1].input, (int64_t)(j-1)));
            }
            if (!at) return NULL;
            slots[i].input = fill(c, ctx, slots[i].input, at);
            if (!slots[i].input || !check(c, ctx, slots[i].input, at)) return NULL;
        } else {
            Atom *value = slots[i].input;
            Atom *hint = naturals && (integer_atom(value) || arithmetic(value))
                ? sym(c, "Nat") : NULL;
            slots[i].input = fill(c, ctx, value, hint);
            at = slots[i].input ? infer(c, ctx, slots[i].input) : NULL;
            domain = at && i ? weaken(c, at, (int64_t)i) : at;
            if (!domain || level(c, inner, domain) < 0) return NULL;
        }
        slots[i].binder = (Local){domain, inner};
        inner = &slots[i].binder;
        head = arg(head, (unsigned)head->expr.len - 1);
    }
    Atom *goal = weaken(c, expected, (int64_t)count);
    if (!goal) return NULL;
    if (dependent) {
        uint64_t ambient = 0;
        for (const Local *at = read_context(c, ctx); at; at = at->outer) ++ambient;
        Atom *target = expected;
        for (size_t i = 0; i < count; ++i) {
            if (!spend(c)) return NULL;
            Atom *key = i ? weaken(c, slots[i].input, (int64_t)i) : slots[i].input;
            if (!key || atom_has_vars(key)) return NULL;
            target = abt_abstract_at(c->signature, c->arena, ambient + i, key, target);
            if (!target) return NULL;
        }
        if (atom_eq(target, goal) || level(c, inner, target) < 0) return NULL;
        goal = target;
    }
    Atom *body = fill(c, inner, head, goal);
    if (!body) return NULL;
    /* Retain the source's bare and written binders separately. */
    for (size_t i = count; i; --i) {
        Atom *domain = slots[i-1].binder.domain;
        goal = two(c, "Pi", domain, goal);
        body = slots[i-1].written ? two(c, "Lam", domain, body) : one(c, "Lam", body);
        if (!goal || !body) return NULL;
    }
    body = two(c, "Ann", goal, body);
    for (size_t i = 0; body && i < count; ++i) body = two(c, "App", body, slots[i].input);
    return body;
}

static bool implicit_path(Requirements r) {
    return r.extension && !strcmp(r.extension, "identity-inclusion");
}

/* A dependent product determines its domain. Reading its codomain
 * would cross a binder, which this projection never does. */
static CettaExprLen domain_fields(void *context, Atom *term) {
    if (form(term, "Id", 3)) return 3;
    return form(term, "Pi", 2) ? 1 : rigid_fields(context, term);
}

static CettaDependentProjection domain_projection(Typing *c) {
    return (CettaDependentProjection){c, parameter_visit, parameter_index, domain_fields, parameter_head};
}

/* The inferred type of a written operand takes priority over an equal
 * but differently spelled endpoint in the goal. The optional telescope
 * gives a nested call the slots that have already been determined. */
static Atom *from_later_input(Typing *c, const Local *ctx, Atom *pi,
                              Applied *args, unsigned count, unsigned slot, Atom *telescope) {
    const CettaDependentProjection p = domain_projection(c);
    bool needs_hint = false;
    for (unsigned j = slot + 1; j < count; ++j) {
        pi = weak_head(c, arg(pi, 2));
        if (!form(pi, "Pi", 2)) return NULL;
        if (!args[j].term || args[j].term->kind == ATOM_VAR) continue;
        Atom *domain = weak_head(c, arg(pi, 1));
        unsigned index = j - slot - 1;
        if (!cetta_dependent_project(&p, domain, domain, index)) continue;
        Atom *actual = args[j].inferred;
        if (!actual) {
            FieldProbe field = {0};
            if (!variable(domain) && !form(domain, "Pi", 2)) field.required_head = domain;
            if (telescope && slot && field.required_head)
                field.hint = field_hint(c, telescope, NULL, 0, 0, j, &field.temporary, args);
            actual = probe_field(c, ctx, args[j].term, &field);
            if (telescope && field.required_head && !cetta_dependent_same_head(domain, actual))
                needs_hint = true;
            if (actual && field.candidate && !atom_has_vars(field.candidate) && !field.obligations)
                args[j] = (Applied){field.candidate, actual};
        }
        Atom *value = cetta_dependent_project(&p, domain, actual, index);
        if (value && !atom_has_vars(value)) {
            /* A later field can supply the missing input of an earlier
             * operand. On export that operand must see the same open
             * definitions it would have seen at a written argument. */
            return needs_hint ? projected_field(c, value) : value;
        }
        if (c->result.reason) return NULL;
    }
    return NULL;
}

static bool propose_slot(Typing *c, RelaySolution **solutions, Atom *slot, Atom *value) {
    if (!value || atom_has_vars(value) || !abt_scope_check(c->signature, 0, value)) return false;
    for (RelaySolution *it = *solutions; it; it = it->next)
        if (var_id_eq(slot->var_id, it->slot->var_id)) return atom_eq(value, it->value);
    RelaySolution *next = arena_alloc(c->arena, sizeof *next);
    if (!next) return false;
    *next = (RelaySolution){slot, value, *solutions};
    *solutions = next;
    return true;
}

/* The ordinary prefix reading has priority. The complete layout is
 * a second proposal when later operands determine additional fields.
 * A named slot is a logical variable, so retain its solution for the
 * calling branch. No such solution may escape a local object binder. */
static Atom *propose_arguments(Typing *c, const Local *ctx, Atom *term,
                               RelaySolution **solutions, ArgumentLayout layout, bool *retry,
                               FieldProbe *probe) {
    Atom *expected = probe ? probe->hint : NULL;
    unsigned supplied = 0;
    Atom *head = term, *fn, *operand;
    while (application(head, &fn, &operand)) {
        if (!spend(c) || supplied == UINT_MAX) return NULL;
        ++supplied;
        head = fn;
    }
    if (!supplied) return NULL;
    Atom *pi;
    if (form(head, "Ref", 1)) {
        Defined *it = definition(c, arg(head, 1));
        if (!it) return NULL;
        pi = arg(it->annotated, 1);
    } else if (form(head, "Ann", 2)) {
        pi = infer(c, ctx, head);
        if (!pi) return NULL;
    } else return NULL;
    Atom *telescope = pi, *result = NULL, *guidance = NULL;
    unsigned missing = 0;
    bool *hidden = NULL;
    if (!solutions) {
        unsigned arity = 0, prefix = 0;
        for (Atom *p = pi; form(p, "Pi", 2); p = arg(p, 2)) {
            if (!spend(c) || arity == UINT_MAX) return NULL;
            if (prefix == arity && form(arg(p, 1), "Sort", 1)) ++prefix;
            ++arity;
        }
        if (arity <= supplied) return NULL;
        missing = arity - supplied;
        if (layout == PROJECT_FIELDS || (layout == DATA_RESULT && missing > prefix)) {
            if (!cetta_expr_len_mul_fits_size(arity, sizeof(Atom *))) return NULL;
            Atom **domains = arena_alloc(c->arena, (size_t)arity * sizeof *domains);
            hidden = arena_alloc(c->arena, (size_t)arity * sizeof *hidden);
            if (!domains || !hidden) return NULL;
            memset(hidden, 0, (size_t)arity * sizeof *hidden);
            Atom *p = pi;
            for (unsigned i = 0; i < arity; ++i, p = arg(p, 2)) domains[i] = arg(p, 1);
            const CettaDependentProjection projection = domain_projection(c);
            /* With no goal, a shorter prefix still returns a Pi, and a
             * complete call returns the required rigid data head. No
             * partial reading of the same operands can supply a field. */
            bool rigid = p->kind == ATOM_EXPR && p->expr.len &&
                         (form(p, "Id", 3) || rigid_fields(c, p));
            if (probe && !expected && missing > prefix && rigid &&
                cetta_dependent_same_head(p, probe->required_head))
                probe->full_only = true;
            /* A computed result can still expose new binders. Pass
             * solved arguments on as hints only at a fixed data head
             * or when the caller supplied the result. */
            if (expected || rigid) guidance = telescope;
            if (expected) result = p;
            if (!cetta_dependent_layout(&projection, domains, arity, supplied, hidden,
                                        result, expected)) return NULL;
            /* Equal counts need not mean equal positions. In (A, x : A,
             * p : Id (Alias A) x x), p supplies x while A stays written.
             * Skip only a prefix we have already tried. */
            if (!result && retry && *retry && missing <= prefix) {
                unsigned i = 0;
                while (i < missing && hidden[i]) ++i;
                if (i == missing) return NULL;
            }
        } else {
            /* With just one supplied operand it must be the last one.
             * Otherwise a written type may precede a hidden one. */
            if (retry) *retry = missing > prefix || supplied > 1;
            if (!prefix) return NULL;
            if (missing > prefix) missing = prefix;
        }
    }
    unsigned count = supplied + missing;
    if (!cetta_expr_len_mul_fits_size(count, sizeof(Applied))) return NULL;
    Applied *args = arena_alloc(c->arena, (size_t)count * sizeof *args);
    if (!args) return NULL;
    memset(args, 0, (size_t)count * sizeof *args);
    for (unsigned i = count; i; --i) {
        if (hidden ? hidden[i-1] : i <= missing) continue;
        if (!application(term, &fn, &args[i-1].term)) return NULL;
        term = fn;
    }
    for (unsigned i = 0; i < count; ++i, pi = arg(pi, 2)) {
        pi = weak_head(c, pi);
        if (!form(pi, "Pi", 2)) return NULL;
        Atom *slot = args[i].term;
        if (slot && slot->kind != ATOM_VAR) continue;
        if (!hidden && !form(arg(pi, 1), "Sort", 1)) return NULL;
        Atom *x = NULL;
        if (slot && solutions)
            for (RelaySolution *it = *solutions; it; it = it->next)
                if (var_id_eq(slot->var_id, it->slot->var_id)) { x = it->value; break; }
        if (x) { args[i].term = x; continue; }
        x = from_later_input(c, ctx, pi, args, count, i, guidance);
        if (!x && result && !c->result.reason) {
            const CettaDependentProjection p = domain_projection(c);
            x = cetta_dependent_project(&p, result, expected, count - i - 1);
            if (x && atom_has_vars(x)) return NULL;
        }
        if (!x || c->result.reason) return NULL;
        if (slot && (!solutions || ctx || !propose_slot(c, solutions, slot, x))) return NULL;
        args[i].term = x;
    }
    /* Revisit only the written operands. A generated field is never
     * another request to insert arguments, even if its sort is too high. */
    Atom *proposed = head;
    for (unsigned i = 0; i < count && proposed; ++i) {
        telescope = weak_head(c, telescope);
        if (!form(telescope, "Pi", 2)) return NULL;
        Atom *x = args[i].term;
        if (!(hidden ? hidden[i] : i < missing) && !args[i].inferred)
            x = fill(c, ctx, x, arg(telescope, 1));
        if (!x || atom_has_vars(x)) return NULL;
        proposed = two(c, "App", proposed, x);
        if (i + 1 < count) telescope = open_body(c, arg(telescope, 2), x);
    }
    return proposed;
}

/* Keep ordinary elaboration first. A failed trial must leave its
 * equations private and still charge the caller for the work. */
static __attribute__((noinline)) Atom *omitted_arguments(Typing *c, const Local *ctx,
        Atom *term, Atom *expected) {
    bool retry = false;
    /* A type prefix that leaves another Pi cannot meet a rigid goal. */
    ArgumentLayout layout = expected && expected->kind == ATOM_EXPR && expected->expr.len &&
        (form(expected, "Id", 3) || form(expected, "Sigma", 2) || rigid_fields(c, expected))
        ? DATA_RESULT : TYPE_PREFIX;
    /* Try the goal only after the layouts determined by the source.
     * This preserves prior partial calls and their exact proof terms. */
    bool target = layout == DATA_RESULT;
    FieldProbe field = {0};
    for (unsigned pass = 0; pass < 3; ++pass) {
        Typing trial = *c;
        trial.obligations = NULL;
        Atom *candidate = propose_arguments(&trial, ctx, term, NULL, layout, &retry, &field);
        if (candidate && !trial.result.reason) {
            Typing written = trial;
            if (infer(&written, ctx, term)) {
                c->result.steps = written.result.steps;
                return NULL;
            }
            trial.result.steps = written.result.steps;
            if (expected ? check(&trial, ctx, candidate, expected) :
                           infer(&trial, ctx, candidate) != NULL) {
                c->result.steps = trial.result.steps;
                c->inserted = true;
                return candidate;
            }
        }
        c->result.steps = trial.result.steps;
        if (c->episode->completion != CETTA_EVAL_COMPLETE) break;
        if (!retry || layout == PROJECT_FIELDS) {
            if (!target || field.hint) break;
            field.hint = expected;
        }
        layout = PROJECT_FIELDS;
    }
    return NULL;
}

static Atom *fill_call(Typing *c, const Local *ctx, Atom *term, Atom *fn, Atom *argm,
                       Atom *expected) {
    if (!atom_has_vars(term)) {
        Atom *completed = omitted_arguments(c, ctx, term, expected);
        if (completed) return completed;
        if (c->episode->completion != CETTA_EVAL_COMPLETE)
            return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    }
    Typing trial = *c;
    Atom *before = c->obligations;
    Atom *f = fill(c, ctx, fn, NULL);
    Atom *pi = f ? field_type(c, ctx, f) : NULL;
    Atom *domain = form(pi, "Pi", 2) ? arg(pi, 1) : NULL;
    Atom *ordinary = f ? two(c, "App", f, fill(c, ctx, argm, domain)) : NULL;
    if (!expected || c->episode->completion != CETTA_EVAL_COMPLETE) return ordinary;
    trial.result.steps = c->result.steps;
    size_t count = 1;
    bool numeral = integer_atom(argm) || arithmetic(argm);
    Atom *head = fn, *child, *value;
    while (application(head, &child, &value)) {
        if (!spend(&trial)) goto keep;
        ++count;
        numeral |= integer_atom(value) || arithmetic(value);
        head = child;
    }
    if (!lambda(head)) goto keep;
    trial.needs = (Requirements){0};
    /* Prefer the synthesized codomain if it already checks. It may
     * depend essentially on an argument, even when the goal is closed. */
    if (level(&trial, ctx, expected) < 0) goto keep;
    Typing test = trial;
    if (ordinary && !c->result.reason && check(&test, ctx, ordinary, expected) &&
        !implicit_path(test.needs)) {
        trial.result.steps = test.result.steps;
        goto keep;
    }
    trial.result.steps = test.result.steps;
    /* A bare operand can spell a host integer or a natural. Try the
     * latter only if reading it as supplied did not fit this goal. */
    for (unsigned pass = 0; pass < (numeral ? 4u : 2u); ++pass) {
        Typing proposal = trial;
        Atom *candidate = ascribe_call(&proposal, ctx, term, expected, head, count,
                                       pass % 2 != 0, pass >= 2);
        if (candidate && !proposal.result.reason) {
            Atom *pending = proposal.obligations;
            if (check(&proposal, ctx, candidate, expected) ||
                (pending != before && proposal.result.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT)) {
                c->result = (RelayJudgment){.steps = proposal.result.steps};
                c->obligations = pending;
                c->inserted = true;
                return candidate;
            }
        }
        trial.result.steps = proposal.result.steps;
        if (c->episode->completion != CETTA_EVAL_COMPLETE) break;
    }
keep:
    c->result.steps = trial.result.steps;
    if (c->episode->completion != CETTA_EVAL_COMPLETE)
        return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    return ordinary;
}

/* The caller owns ctx for the complete descent through this application.
 * A different binder, even one occupying the same stack address later,
 * cannot reach the frame after this call returns. */
static __attribute__((noinline)) Atom *fill_scoped_call(Typing *c, const Local *ctx,
        Atom *term, Atom *fn, Atom *argm, Atom *expected) {
    CettaMamReadFrame frame = {.scope = ctx};
    c->memo->fields = &frame;
    Atom *answer = fill_call(c, ctx, term, fn, argm, expected);
    c->memo->fields = NULL;
    return answer;
}

/* In a dependent pair the type of the second field can name the
 * first. A temporary opening guides its elaboration, but only a
 * concrete projection may be submitted to the ordinary pair check. */
static Atom *fill_pair(Typing *c, const Local *ctx, Atom *term, Atom *sigma) {
    Atom *body = arg(sigma, 2);
    const CettaDependentProjection p = domain_projection(c);
    if (!cetta_dependent_project(&p, body, body, 0)) return term;
    FieldProbe field = {0};
    field.temporary = temporary_index(c);
    if (!field.temporary) return NULL;
    field.hint = open_body(c, body, field.temporary);
    if (!field.hint) return NULL;
    if (!variable(body)) field.required_head = body;
    Atom *actual = probe_field(c, ctx, arg(term, 1), &field);
    if (!actual || !field.candidate || field.obligations || atom_has_vars(field.candidate))
        return term;
    Atom *first = cetta_dependent_project(&p, body, actual, 0);
    if (!first || atom_has_vars(first)) return term;
    first = projected_field(c, first);
    if (!first) return NULL;
    c->inserted = true;
    return two(c, "Pair", first, field.candidate);
}

static Atom *fill_at(Typing *c, const Local *ctx, Atom *term, Atom *expected, FillReading *reading) {
    if (!term || !spend(c)) return NULL;
    if (term->kind == ATOM_VAR && expected &&
        !require_field(c, ctx, two(c, "Has", term, expected))) return NULL;
    if (form(term, "quote", 1) || form(term, "Sort", 1) || variable(term)) return term;
    /* A preceding argument can determine the next domain by computation.
     * Expose just its head, and only after checking that it is a type.
     * The final judgment still checks the original written domain. */
    if ((form(expected, "Ref", 1) || form(expected, "App", 2) || form(expected, "Ann", 2) ||
         form(expected, "IndG", 6) || form(expected, "J", 6) || form(expected, "Fst", 1) ||
         form(expected, "Snd", 1)) && form(field_type(c, ctx, expected), "Sort", 1)) {
        expected = weak_head(c, expected);
        if (!expected) return NULL;
    }
    if (is(expected, "Nat") && integer_atom(term))
        return read_numeral(c, term, reading ? &reading->numeral : &(Numeral){0});
    Atom *fn, *argm;
    if (application(term, &fn, &argm)) {
        if (c->memo && !c->memo->fields && !c->retained && !c->probing && !c->source &&
            atom_is_exact_data(term))
            return fill_scoped_call(c, ctx, term, fn, argm, expected);
        return fill_call(c, ctx, term, fn, argm, expected);
    }
    Atom *head = operator_name(term);
    if (head->kind != ATOM_SYMBOL) return term;
    for (Family *f = c->families; f; f = f->older) {
        if (atom_eq(head, f->name)) return fill_spine(c, ctx, term, expected, f, NULL, reading);
        Constructor *k = constructor(f, head);
        if (k) return fill_spine(c, ctx, term, expected, f, k, reading);
    }
    if (arithmetic(term) && available(c, head)) {
        /* A bound Nat operand fixes the reading even if the caller
         * proposed the wrong result. The enclosing check decides it. */
        for (unsigned i = 1; i <= 2 && !is(expected, "Nat"); ++i) {
            Atom *operand = arg(term, i);
            if (variable(operand) && is(field_type(c, ctx, operand), "Nat"))
                expected = sym(c, "Nat");
        }
        Atom *a = fill(c, ctx, arg(term, 1), expected);
        Atom *b = fill(c, ctx, arg(term, 2), expected);
        if (!a || !b) return NULL;
        if (is(expected, "Nat")) {
            /* A supplied answer may itself use numeral notation. Keep
             * its expected domain visible to the reader on resumption. */
            if (atom_has_vars(a) || atom_has_vars(b)) return atom_expr3(c->arena, head, a, b);
            return form(term, "*", 2) ? nat_product(c, a, b) : nat_addition(c, a, b);
        }
        if ((!expected || is(expected, "Number")) && integer_atom(a) && integer_atom(b))
            return integer_binary(c->arena, arithmetic_op(term), a, b);
        return term;
    }
    if (form(term, "Id", 3)) {
        Atom *t = fill(c, ctx, arg(term, 1), NULL);
        Atom *a = t ? fill(c, ctx, arg(term, 2), t) : NULL;
        Atom *b = a ? fill(c, ctx, arg(term, 3), t) : NULL;
        return three(c, "Id", t, a, b);
    }
    if (form(term, "Refl", 1)) {
        Atom *carrier = form(expected, "Id", 3) ? arg(expected, 1) : NULL;
        Atom *point = fill(c, ctx, arg(term, 1), carrier);
        if (carrier && (!require_equality(c, ctx, carrier, point, arg(expected, 2)) ||
            (!atom_eq(arg(expected, 2), arg(expected, 3)) &&
             !require_equality(c, ctx, carrier, point, arg(expected, 3))))) return NULL;
        return one(c, "Refl", point);
    }
    if (form(term, "Ann", 2)) {
        Atom *type = fill(c, ctx, arg(term, 1), NULL);
        return type ? two(c, "Ann", type, fill(c, ctx, arg(term, 2), type)) : NULL;
    }
    if (form(term, "J", 6)) return identity_elimination(c, ctx, term, true);
    if (form(term, "IndG", 6)) return elimination(c, ctx, term, true);
    if (form(term, "Fst", 1) || form(term, "Snd", 1)) {
        Atom *pair = fill(c, ctx, arg(term, 1), NULL);
        if (!pair || pair == arg(term, 1)) return pair ? term : NULL;
        return atom_expr2(c->arena, head, pair);
    }
    if (form(term, "Pair", 1) && form(expected, "Sigma", 2))
        return fill_pair(c, ctx, term, expected);
    if (form(term, "Pair", 2) && form(expected, "Sigma", 2)) {
        Atom *x = fill(c, ctx, arg(term, 1), arg(expected, 1));
        Atom *domain = x ? open_body(c, arg(expected, 2), x) : NULL;
        return domain ? two(c, "Pair", x, fill(c, ctx, arg(term, 2), domain)) : NULL;
    }
    if (form(term, "Pi", 2) || form(term, "Sigma", 2) || lambda(term)) {
        bool bare = form(term, "Lam", 1);
        Atom *pi = lambda(term) && form(expected, "Pi", 2) ? expected : NULL;
        if (bare && !pi) return term;
        Atom *domain = bare ? arg(pi, 1) : fill(c, ctx, arg(term, 1), NULL);
        if (!domain) return NULL;
        Local inner = {domain, ctx};
        Atom *body = fill(c, &inner, arg(term, bare ? 1 : 2), pi ? arg(pi, 2) : NULL);
        if (!body) return NULL;
        return bare ? one(c, "Lam", body) : atom_expr3(c->arena, head, domain, body);
    }
    return term;
}

static Atom *fill(Typing *c, const Local *ctx, Atom *term, Atom *expected) {
    return fill_at(c, ctx, term, expected, NULL);
}

static Atom *continue_fill(Typing *c, Atom *term, Atom *expected, FillReading *r) {
    if (!r) return fill(c, NULL, term, expected);
    if (!r->input && !r->later) {
        r->input = term;
        r->domain = expected;
    }
    Atom *value = NULL;
    for (;;) {
        if (r->input) {
            Fields *outer = r->later;
            Requirements needs = c->needs;
            Atom *pending = c->obligations;
            bool inserted = c->inserted;
            value = r->numeral.prefix ? read_numeral(c, r->input, &r->numeral) :
                fill_at(c, NULL, r->input, r->domain, r);
            /* An inconclusive projection can return the written term.
             * When the projection was interrupted that is no verdict,
             * and the incomplete field must never enter a parent. */
            if (c->episode->completion != CETTA_EVAL_COMPLETE) {
                r->later = outer;
                value = NULL;
            }
            if (!value && r->later == outer) {
                /* A probe for an omitted argument starts afresh on
                 * interruption. Keep the obligations of earlier fields
                 * exactly once. A numeral has its own continuation. */
                if (!r->numeral.prefix && c->episode->completion == CETTA_EVAL_INCOMPLETE_FUEL) {
                    c->needs = needs;
                    c->obligations = pending;
                    c->inserted = inserted;
                }
                return NULL;
            }
            r->input = NULL;
            r->numeral = (Numeral){0};
        }
        Fields *frame = r->later;
        if (!frame) return value;
        value = fill_fields(c, NULL, frame, r, value);
        if (value) {
            r->later = frame->outer;
            frame->outer = r->free;
            r->free = frame;
        } else if (!r->input) return NULL;
    }
}

static Atom *judge_terms(Typing *c, Atom *term, Atom *expected, Atom *other) {
    Atom *type = expected;
    if (expected) {
        if (level(c, NULL, expected) < 0 || !check(c, NULL, term, expected)) return NULL;
    } else type = infer(c, NULL, term);
    if (type && other) {
        if (!check(c, NULL, other, type)) return NULL;
        if (!equal_at(c, NULL, type, term, other)) return reject(c, "not-convertible");
    }
    return type;
}

/* A closed operand uses the ordinary checking operation. The shared
 * application walker can hand us the next operand in place of a recursive
 * call. Each completed operand then owes its caller the instantiated
 * codomain comparison. Neither direction carries a borrowed Local. */
static Atom *continue_check(Typing *c, RelayCheckCursor *task) {
    if (!task->domain) {
        /* Form the promised type before checking its inhabitant. Its
         * last argument can be just as expensive as the value's. */
        Atom *sort = read_term(c, READ_INFER, NULL, task->type, NULL, task);
        if (!task->later) {
            if (level_of(c, sort) < 0) return NULL;
            task->input = task->proposal;
            task->domain = task->type;
        }
    }
    while (task->input || task->later) {
        if (task->input) {
            CheckReturn *previous = task->later;
            if (read_term(c, READ_CHECK, NULL, task->input, task->domain, task)) {
                task->input = NULL;
            } else if (task->later == previous || c->result.reason ||
                       c->episode->completion != CETTA_EVAL_COMPLETE) return NULL;
            continue;
        }
        CheckReturn *frame = task->later;
        Atom *actual = continue_spine(c, frame, task);
        if (task->input) continue;
        if (frame->expected) {
            if (!fits_shape(c, NULL, actual, frame->expected, task)) return NULL;
        } else {
            if (level_of(c, actual) < 0) return NULL;
            task->input = task->proposal;
            task->domain = task->type;
        }
        task->later = frame->outer;
    }
    return task->type;
}

static Atom *reread_terms(Typing *c, Atom **term, Atom **expected, Atom *other,
                          RelayCheckCursor *task) {
    FillReading initial;
    FillReading *reading = task ? task->reading : NULL;
    if (task && !reading && !other && *expected &&
        atom_is_exact_data(*term) && atom_is_exact_data(*expected)) {
        initial = (FillReading){.original = c->result, .term = *term, .expected = *expected};
        reading = &initial;
    }
    RelayJudgment original = reading ? reading->original : c->result;
    c->result = (RelayJudgment){.steps = c->result.steps};
    c->obligations = reading ? reading->obligations : NULL;
    c->inserted = reading && reading->inserted;
    Atom *target = reading && reading->target ? reading->target :
        *expected ? continue_fill(c, *expected, NULL, reading) : NULL;
    if (reading) reading->target = target;
    Atom *candidate = !*expected || target ? continue_fill(c, *term, target, reading) : NULL;
    if (reading) {
        if (!candidate && c->episode->completion == CETTA_EVAL_INCOMPLETE_FUEL) {
            reading->obligations = c->obligations;
            reading->inserted = c->inserted;
            if (!task->reading) {
                task->reading = arena_alloc(c->arena, sizeof *task->reading);
                if (task->reading) *task->reading = *reading;
            }
        } else task->reading = NULL;
    }
    Atom *rhs = candidate && other ? fill(c, NULL, other, target) : NULL;
    if (!candidate || (other && !rhs)) goto unresolved;
    if (rhs && target && !require_equality(c, NULL, target, candidate, rhs)) return NULL;
    if (candidate == *term && target == *expected && rhs == other) {
        original.steps = c->result.steps;
        c->result = original;
        goto unresolved;
    }
    /* A failed guess may have seen a machine integer before reading
     * a natural. Count only the final derivation of the filled terms. */
    c->needs = (Requirements){0};
    Atom *type;
    if (task && target && !rhs && !c->obligations &&
        atom_is_exact_data(candidate) && atom_is_exact_data(target)) {
        task->proposal = candidate;
        task->type = target;
        type = continue_check(c, task);
    } else type = judge_terms(c, candidate, target, rhs);
    if (type) {
        *term = candidate;
        *expected = target;
        c->obligations = NULL;
        return type;
    }
unresolved:
    if (c->obligations && c->result.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT &&
        candidate && (!other || rhs)) {
        c->result.residual = atom_expr_prepend(c->arena, sym(c, "Equations"), c->obligations);
        if (c->inserted) {
            RelayRetry *retry = arena_alloc(c->arena, sizeof *retry);
            if (!retry) return NULL;
            *retry = (RelayRetry){candidate, target, rhs};
            c->result.retry = retry;
        }
    }
    c->obligations = NULL;
    return NULL;
}

static Atom *read_terms(Typing *c, Atom **term, Atom **expected, Atom *other, RelayCheckCursor *task) {
    if (task && task->reading) return reread_terms(c, term, expected, other, task);
    c->needs = (Requirements){0};
    if (other && compare_indices(c, *expected, *term, other))
        return c->result.reason ? NULL : *expected;
    if (c->result.reason) return NULL;
    Atom *type = judge_terms(c, *term, *expected, other);
    if (c->episode->completion != CETTA_EVAL_COMPLETE) return type;
    if (!type && c->result.reason) return reread_terms(c, term, expected, other, task);
    if (!type || !implicit_path(c->needs)) return type;

    /* A reflexivity introduction in a lambda body may check directly
     * at the requested carrier. Keep the original reading if the
     * alternative still requires an extension. */
    Typing trial = *c;
    Atom *candidate = *term, *goal = *expected;
    Atom *direct = reread_terms(&trial, &candidate, &goal, other, NULL);
    c->result.steps = trial.result.steps;
    if (c->episode->completion != CETTA_EVAL_COMPLETE)
        return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    if (!direct || trial.needs.extension) return type;
    c->needs = trial.needs;
    *term = candidate;
    *expected = goal;
    return direct;
}

/* Each table belongs to exactly one operation in one established
 * theory. A successful check is recorded by its input. A failure still
 * runs the diagnostic path at the occurrence where it is observed. */
static inline Atom *read_term(Typing *c, ReadOp op, const Local *ctx,
                             Atom *input, Atom *parameter, RelayCheckCursor *task) {
    CettaMamRead *slot = NULL;
    /* A transparency probe records which names were opened and resets
     * its arena. A family admission temporarily changes the signature. */
    if (c->memo && !c->probing && !c->retained &&
        atom_is_exact_data(input) && input->kind == ATOM_EXPR &&
        (!parameter || atom_is_exact_data(parameter))) {
        slot = cetta_mam_read_slot(&c->memo->ops[op], input, parameter);
        if (cetta_mam_read_matches(slot, input, parameter) && replay(c, slot->debit))
            return slot->result;
    }
    CettaMamReadClock initial = slot ? c->memo->dependencies : (CettaMamReadClock){0};
    uint64_t steps = c->result.steps;
    Atom *result;
    switch (op) {
    case READ_NORMAL: result = finish_normal(c, input, false); break;
    case READ_SHAPE: result = expose_shape(c, input); break;
    case READ_ELABORATE: result = elaborate_body(c, input); break;
    case READ_INFER: result = infer_body(c, ctx, input, task); break;
    case READ_CHECK: result = check_body(c, ctx, input, parameter, task) ? input : NULL; break;
    default: return NULL;
    }
    if (slot && !c->result.reason && c->episode->completion == CETTA_EVAL_COMPLETE) {
        uint64_t cost = c->result.steps == UINT64_MAX ? UINT64_MAX : c->result.steps - steps;
        cetta_mam_read_save(slot, initial, c->memo->dependencies, input, parameter, result, cost);
    }
    return result;
}

static Atom *normal(Typing *c, Atom *input) {
    return read_term(c, READ_NORMAL, NULL, input, NULL, NULL);
}

static Atom *type_shape(Typing *c, Atom *input) {
    return read_term(c, READ_SHAPE, NULL, input, NULL, NULL);
}

static Atom *elaborate(Typing *c, Atom *term) {
    return read_term(c, READ_ELABORATE, NULL, term, NULL, NULL);
}

static Atom *infer(Typing *c, const Local *ctx, Atom *term) {
    return read_term(c, READ_INFER, ctx, term, NULL, NULL);
}

static bool check(Typing *c, const Local *ctx, Atom *term, Atom *expected) {
    return read_term(c, READ_CHECK, ctx, term, expected, NULL) != NULL;
}

typedef struct {
    CettaDependentCheck term;
    Requirements needs;
} Checked;

static void release_checked(Checked *saved) {
    if (!saved) return;
    cetta_dependent_check_free(&saved->term);
    free(saved);
}

/* A complete reading of a lambda is evidence for its exact written
 * question under one immutable mathematical prefix. On a shorter
 * allowance, run the ordinary checker up to the interruption point. */
static bool can_reuse(Typing *c, const Checked *saved, Atom *body, Atom *type) {
    if (!saved || !cetta_dependent_check_matches(&saved->term, body, type) ||
        !replay(c, saved->term.read.debit)) return false;
    c->needs = saved->needs;
    return true;
}

static Atom *check_definition(Typing *c, Atom *spec, const Checked *saved) {
    Atom *type = arg(spec, 1), *body = arg(spec, 2);
    if (can_reuse(c, saved, body, type))
        return atom_deep_copy(c->retained, saved->term.read.result);

    /* Between elaboration and publication this one definition reads a
     * fixed signature. Give it a fresh read table. No pointer outlives
     * the current declaration's scratch arena, even on refusal. */
    ReadMemo reads = {0};
    Typing fixed = *c;
    fixed.retained = NULL;
    fixed.memo = &reads;
    bool ok = read_terms(&fixed, &body, &type, NULL, NULL) != NULL;
    read_memo_free(&reads);
    c->result = fixed.result;
    c->needs = fixed.needs;
    if (!ok) return NULL;
    if (type != arg(spec, 1) || body != arg(spec, 2)) {
        type = atom_deep_copy(c->retained, type);
        body = atom_deep_copy(c->retained, body);
        if (!type || !body) return NULL;
    }
    Atom *ann = atom_symbol(c->retained, "Ann");
    return ann ? atom_expr3(c->retained, ann, type, body) : NULL;
}

static bool admit_math(Typing *c, const RelayDeclaration *d, const Checked *saved) {
    Arena *work = c->arena;
    c->arena = c->retained;
    Atom *spec = elaborate(c, d->spec);
    c->arena = work;
    if (!spec) return false;
    if (spec->kind == ATOM_EXPR && spec->expr.len && is(arg(spec, 0), "FromParameter"))
        return admit_levels(c, d->name, spec);
    bool opaque = spec->kind == ATOM_EXPR && spec->expr.len && is(arg(spec, 0), "Opaque");
    if (!opaque && (spec->kind != ATOM_EXPR || !spec->expr.len || !is(arg(spec, 0), "Definition"))) {
        RelayDeclaration expanded = {.name = d->name, .spec = spec};
        return admit(c, &expanded, true);
    }
    if (!available(c, d->name) || spec->expr.len != 3) {
        reject(c, "definition");
        return false;
    }
    if (atom_has_vars(spec)) {
        outside(c, "open-definition");
        return false;
    }
    Atom *checked = check_definition(c, spec, saved);
    if (!checked) return false;
    Defined *link = arena_alloc(c->retained, sizeof *link);
    if (!link) return false;
    *link = (Defined){.name = d->name, .annotated = checked, .opaque = opaque,
                      .needs = c->needs, .older = c->constants};
    c->constants = link;
    return true;
}

/* What the declarations of one text were admitted as, after those of the
 * texts BEFORE it. Families, constants and steps include theirs. */
struct RelayAdmission {
    struct RelayAdmission *before;
    Checked *candidate;
    Arena retained;
    Family *families;
    Defined *constants;
    uint64_t steps;
    _Atomic size_t refs;
};

static struct RelayAdmission *relay_admission_retain(struct RelayAdmission *a) {
    if (a) atomic_fetch_add_explicit(&a->refs, 1, memory_order_relaxed);
    return a;
}

void relay_admission_release(struct RelayAdmission *a) {
    while (a && atomic_fetch_sub_explicit(&a->refs, 1, memory_order_acq_rel) == 1) {
        struct RelayAdmission *before = a->before;
        release_checked(a->candidate);
        arena_free(&a->retained);
        free(a);
        a = before;
    }
}

/* Take up an admission where this one stands, at its original cost. If the
 * budget cannot cover it, do the original work instead, so the exact
 * interrupted prefix has the same cost and status. */
static bool resume(Typing *c, const struct RelayAdmission *saved) {
    if (!saved || saved->steps < c->result.steps ||
        !replay(c, saved->steps - c->result.steps)) return false;
    c->families = saved->families;
    c->constants = saved->constants;
    return true;
}

/* One successful closed reading may be offered to the next declaration.
 * Logical variables, live handles and observations of source equations
 * must stay in the episode where they were requested. */
static void remember_check(Typing *c, struct RelayAdmission *prefix, Atom *input,
                           Atom *goal, Atom *term, Atom *type, Requirements needs, uint64_t debit) {
    if (!atom_is_exact_data(term) || !atom_is_exact_data(type)) return;
    Atom *answer = two(c, "Ann", type, term);
    Checked *next = answer ? malloc(sizeof *next) : NULL;
    if (next && cetta_dependent_check_init(&next->term, input, goal, answer, debit)) {
        next->needs = needs;
        release_checked(prefix->candidate);
        prefix->candidate = next;
    } else free(next);
}

static struct RelayAdmission *admit_text(Typing *c, const TmText *text,
                                         struct RelayAdmission *before) {
    if (c->result.reason) return NULL;
    struct RelayAdmission *fresh = calloc(1, sizeof *fresh);
    if (fresh && !arena_try_init_detached(&fresh->retained)) {
        free(fresh);
        fresh = NULL;
    }
    if (fresh) {
        arena_set_block_growth(&fresh->retained, 1024);
        atomic_init(&fresh->refs, 1);
        fresh->before = relay_admission_retain(before);
        c->retained = &fresh->retained;
        /* Only the first declaration sees exactly the preceding theory.
         * Consume this hint even on a miss, so there is no history of
         * proposals hanging from an extending signature. */
        Checked *candidate = before ? before->candidate : NULL;
        if (before) before->candidate = NULL;
        for (const RelayDeclaration *d = text->math_declarations; d; d = d->next) {
            ArenaMark boundary = arena_mark(c->arena);
            bool ok = admit_math(c, d, candidate) && !c->result.reason && !tm_capacity_failed();
            release_checked(candidate);
            candidate = NULL;
            arena_reset(c->arena, boundary);
            if (ok) continue;
            c->result.declaration = d->name;
            relay_admission_release(fresh);
            fresh = NULL;
            break;
        }
        c->retained = NULL;
    }
    if (fresh) {
        fresh->families = c->families;
        fresh->constants = c->constants;
        fresh->steps = c->result.steps;
    } else if (!c->result.reason) {
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
        stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
    }
    return fresh;
}

/* The declarations of a text are admitted once after those of the same
 * earlier texts. The program retains what its judgments may refer to. */
static bool establish_at(Typing *c, TmProgram *program, RelayCheckCursor *task) {
    if ((!task || !task->texts) && resume(c, program->admission)) return true;
    struct RelayAdmission *last = NULL;
    for (uint32_t i = 0; i < program->text_count; ++i) {
        TmText *text = program->texts[i];
        if (!text->math_declarations) continue;
        /* Texts can be shared by different programs. An earlier visit
         * finished this prefix only if its admissions still form the
         * same chain. No pointer into a replaceable admission is saved. */
        bool linked = text->admission && text->admission->before == last;
        if (linked && task && i < task->texts) {
            c->families = text->admission->families;
            c->constants = text->admission->constants;
            c->result.steps = text->admission->steps;
        } else if (!linked || !resume(c, text->admission)) {
            if (task) task->texts = i;
            struct RelayAdmission *fresh = admit_text(c, text, last);
            if (!fresh) return false;
            relay_admission_release(text->admission);
            text->admission = fresh;
        }
        last = text->admission;
        if (task && task->texts <= i) task->texts = i + 1;
    }
    if (!last) return true;
    if (!program->admission) program->admission = relay_admission_retain(last);
    c->families = program->admission->families;
    c->constants = program->admission->constants;
    return true;
}

static bool establish(Typing *c, TmProgram *program) {
    return establish_at(c, program, NULL);
}

/* A continuation already paid for this exact pinned prefix in the
 * current check. A distinct request starts at establish as usual. */
static void established(Typing *c, const TmProgram *program) {
    if (!program->admission) return;
    c->families = program->admission->families;
    c->constants = program->admission->constants;
}

/* A pure function crossing into the equation evaluator keeps its
 * domain and result family. Ann is ordinary, inspectable syntax, never
 * an authorization token. Applying it checks it again. Keep the same
 * checks when the function travels inside a dependent pair. */
static Atom *export_value(Typing *c, Atom *type, Atom *value) {
    if (!type || !value || !spend(c)) return NULL;
    if (form(type, "Pi", 2))
        return form(value, "Ann", 2) && atom_eq(type, arg(value, 1)) ?
            value : two(c, "Ann", type, value);
    if (form(type, "Sigma", 2) && form(value, "Pair", 2)) {
        Atom *left = export_value(c, arg(type, 1), arg(value, 1));
        if (!left) return NULL;
        Atom *right_type = normal(c, open_body(c, arg(type, 2), arg(value, 1)));
        Atom *right = export_value(c, right_type, arg(value, 2));
        if (left != arg(value, 1) || right != arg(value, 2))
            return two(c, "Pair", left, right);
    }
    return value;
}

/* A counterfactual transparency test, not an admission of a different
 * module. Recheck the types of mentioned names, and the bodies only
 * of opened names. Their dependencies were declared earlier, so one
 * newest-first walk closes the demand. Do not normalize for printing
 * here. Only a successful trial may shrink the next one. */
static bool uses_trial(Typing *c, Defined *view, Atom *term, Atom *expected) {
    ArenaMark mark = arena_mark(c->arena);
    Typing test = *c;
    test.constants = view;
    test.probing = true;
    for (Defined *d = view; d; d = d->older) {
        d->mentioned = d->required;
        d->opened = d->required;
    }
    bool ok = expected ? level(&test, NULL, expected) >= 0 && check(&test, NULL, term, expected)
                       : infer(&test, NULL, term) != NULL;
    for (Defined *d = view; ok && d; d = d->older) {
        if (!d->mentioned) continue;
        Atom *type = arg(d->annotated, 1);
        ok = level(&test, NULL, type) >= 0 &&
             (!d->opened || check(&test, NULL, arg(d->annotated, 2), type));
    }
    c->result.steps = test.result.steps;
    arena_reset(c->arena, mark);
    if (tm_capacity_failed() || (!ok && !test.result.reason))
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
    if (c->episode->completion != CETTA_EVAL_COMPLETE) {
        stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
        return false;
    }
    if (!ok || test.result.reason) return false;
    for (Defined *d = view; d; d = d->older)
        if (!d->opened) d->opaque = true;
    return true;
}

/* Shadow only the declaration links, never mutate a shared admission.
 * The result proposes names to the independent presentation checker.
 * A failed attempt at omission is not proof of mathematical necessity. */
static Atom *uses(Typing *c, Atom *term, Atom *expected, Atom *except) {
    Defined *view = NULL, **next = &view;
    for (Defined *d = c->constants; d; d = d->older) {
        if (!spend(c)) return NULL;
        *next = arena_alloc(c->arena, sizeof **next);
        if (!*next) return NULL;
        **next = *d;
        next = &(*next)->older;
    }
    /* A caller about to unfold a name needs the body to check even if
     * synthesizing the call sees only its declared type. */
    if (form(except, "Opening", 2)) {
        Atom *required = arg(except, 1);
        if (required->kind != ATOM_EXPR) return outside(c, "expected-openings");
        for (CettaExprIndex i = 0; i < required->expr.len; ++i) {
            if (!spend(c)) return NULL;
            Defined *d = view;
            while (d && !atom_eq(d->name, required->expr.elems[i])) d = d->older;
            if (!d) return outside(c, "unknown-definition");
            if (d->opaque) return outside(c, "opaque-definition");
            if (d->required) return outside(c, "duplicate-opening");
            d->required = true;
        }
        except = arg(except, 2);
    }
    if (except) {
        if (!form(except, "Without", 1) || arg(except, 1)->kind != ATOM_EXPR)
            return outside(c, "expected-exclusions");
        Atom *xs = arg(except, 1);
        for (CettaExprIndex i = 0; i < xs->expr.len; ++i) {
            if (!spend(c)) return NULL;
            Defined *d = view;
            while (d && !atom_eq(d->name, xs->expr.elems[i])) d = d->older;
            if (!d) return outside(c, "unknown-definition");
            if (d->required) return outside(c, "excluded-opening");
            d->opaque = true;
        }
    }
    if (!uses_trial(c, view, term, expected)) {
        if (!c->result.reason) outside(c, "body-check");
        return NULL;
    }
    for (Defined *d = view; d; d = d->older) {
        if (d->opaque || d->required) continue;
        d->opaque = true;
        if (!uses_trial(c, view, term, expected)) d->opaque = false;
        if (c->result.reason) return NULL;
    }
    size_t n = 0;
    for (Defined *d = view; d; d = d->older) if (!d->opaque) ++n;
    if (!n) return atom_unit(c->arena);
    if (n > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **names = arena_alloc(c->arena, n * sizeof *names);
    if (!names) return NULL;
    size_t pos = n;
    for (Defined *d = view; d; d = d->older) if (!d->opaque) names[--pos] = d->name;
    return atom_expr(c->arena, names, n);
}

/* A prefix is already a synthesizing subject. Later inputs may only
 * eliminate it, not supply missing domains back into its derivation.
 * The type after substitution is formed by that derivation. It need
 * not synthesize in isolation (e.g. projecting from a bare pair). */
static Atom *read_spine(Typing *c, Atom *term, Atom *args) {
    if (!args || args->kind != ATOM_EXPR) return outside(c, "arguments");
    Atom *f, *v;
    Atom *type = application(term, &f, &v)
        ? infer_application(c, NULL, term, 0, NULL, NULL)
        : infer(c, NULL, term);
    if (!type || args->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **steps = args->expr.len
        ? arena_alloc(c->arena, args->expr.len * sizeof *steps) : NULL;
    if (args->expr.len && !steps) return NULL;
    CettaExprIndex i = 0;
    Atom *status = sym(c, "Done");
    for (; i < args->expr.len; ++i) {
        Atom *pi = weak_head(c, type);
        if (!pi) return NULL;
        if (!form(pi, "Pi", 2)) {
            status = sym(c, "NotFunction");
            break;
        }
        /* Don't read even the names in an unvisited suffix. A refusal
         * belongs to this input, but exhaustion belongs to the episode. */
        Typing trial = *c;
        Atom *input = args->expr.elems[i];
        Atom *x = elaborate(&trial, input);
        Atom *next = x ? apply_operand(&trial, NULL, pi, (Applied){x, NULL}) : NULL;
        c->result.steps = trial.result.steps;
        if (!next || trial.result.reason) {
            if (!trial.result.reason || trial.result.outcome == CETTA_NIK_OUTCOME_INCOMPLETE) {
                c->result = trial.result;
                return NULL;
            }
            const char *tag = trial.result.outcome == CETTA_NIK_OUTCOME_REFUTED
                ? "Rejected" : "Residual";
            status = two(c, tag, sym(c, trial.result.reason), arg(pi, 1));
            break;
        }
        /* A literal product is already in the previous question.
         * Repeating the entire telescope here is quadratic in its
         * length. Only a computed product needs its binder recorded. */
        steps[i] = form(type, "Pi", 2) ? two(c, "Input", input, arg(pi, 1))
                                       : two(c, "Opened", input, pi);
        if (!steps[i]) return NULL;
        type = next;
    }
    Atom *path = i ? atom_expr(c->arena, steps, i) : atom_unit(c->arena);
    c->result.residual = three(c, "Spine", path, type, status);
    return c->result.residual ? type : NULL;
}

/* All three bounds apply to one derivation, including its transitive
 * references. An insufficient bound leaves a stronger question open. */
static Atom *at_levels(Typing *c, Atom *term, Atom *expected, Atom *limit) {
    Requirements r = c->needs;
    if (r.extension) return outside(c, r.extension);
    if (limit) {
        if (!form(limit, "Levels", 3)) return outside(c, "levels");
        int64_t i = natural(arg(limit, 1)), j = natural(arg(limit, 2)), k = natural(arg(limit, 3));
        if (i < 0 || j < 0 || k < 0) return outside(c, "levels");
        if (r.recursion <= i && r.carrier <= j && r.motive <= k) return expected;
    }
    Atom *levels = three(c, "Levels", atom_int(c->arena, r.recursion),
                         atom_int(c->arena, r.carrier), atom_int(c->arena, r.motive));
    if (limit) {
        c->result.residual = one(c, "Requires", levels);
        return outside(c, "levels");
    }
    c->result.residual = two(c, "Requires", levels, two(c, "Has", term, expected));
    return c->result.residual ? expected : NULL;
}

/* A saturated constructor can expose both a parameter and an index in
 * its result. Project from the checked goal with the same rigid fields
 * as an omitted prefix. Never invent a field absent from the result. */
static Atom *propose_constructor(Typing *c, Atom *term, Atom **goal, RelaySolution **solutions) {
    Atom *head = operator_name(term);
    if (!*goal || atom_has_vars(*goal) || head->kind != ATOM_SYMBOL) return NULL;
    Family *f = c->families;
    Constructor *k = NULL;
    while (f && !(k = constructor(f, head))) f = f->older;
    if (!k || inputs(term) != k->arity) return NULL;
    Atom *target = fill(c, NULL, *goal, NULL);
    if (!target || c->obligations || atom_has_vars(target) || level(c, NULL, target) < 0)
        return NULL;
    Atom *actual = weak_head(c, target);
    Atom *result = constructor_result(c, f, k, 0);
    if (!actual || !result) return NULL;
    for (unsigned i = 0; i < k->arity; ++i) {
        Atom *slot = arg(term, i + 1);
        if (slot->kind != ATOM_VAR) continue;
        Atom *x = read_parameter(c, result, actual, k->arity - i - 1);
        if (x && !propose_slot(c, solutions, slot, x)) return NULL;
    }
    if (!*solutions) return NULL;
    *goal = target;
    return term;
}

/* Treat a named argument and its occurrences in the target as one
 * logical variable. Candidates cannot change the caller's environment. */
static Atom *solve_application(Typing *c, Atom **term, Atom **expected) {
    Typing trial = *c;
    trial.obligations = NULL;
    trial.result = (RelayJudgment){.steps = c->result.steps};
    RelaySolution *solutions = NULL;
    Atom *proposed = propose_arguments(&trial, NULL, *term, &solutions, TYPE_PREFIX, NULL, NULL);
    Atom *goal = *expected;
    if (!proposed && !solutions && !trial.result.reason)
        proposed = propose_constructor(&trial, *term, &goal, &solutions);
    if (proposed && solutions && (atom_has_vars(proposed) || (goal && atom_has_vars(goal)))) {
        Bindings env;
        bindings_init(&env);
        for (RelaySolution *it = solutions; it; it = it->next) {
            if (!match_atoms(it->slot, it->value, &env, c->arena)) {
                proposed = NULL;
                break;
            }
        }
        if (proposed && goal && atom_has_vars(goal) &&
            !(goal = bindings_apply_graph(&env, c->arena, goal))) proposed = NULL;
        if (proposed && atom_has_vars(proposed)) {
            proposed = bindings_apply_graph(&env, c->arena, proposed);
            if (proposed && !atom_has_vars(proposed)) proposed = fill(&trial, NULL, proposed, goal);
        }
        bindings_free(&env);
    }
    if (proposed && solutions && !trial.result.reason && !atom_has_vars(proposed) &&
        (!goal || !atom_has_vars(goal))) {
        trial.needs = (Requirements){0};
        Atom *type = judge_terms(&trial, proposed, goal, NULL);
        if (type && !trial.result.reason && c->episode->completion == CETTA_EVAL_COMPLETE) {
            *term = proposed;
            *expected = goal;
            trial.result.solutions = solutions;
            c->result = trial.result;
            c->needs = trial.needs;
            return type;
        }
    }
    c->result.steps = trial.result.steps;
    if (c->episode->completion != CETTA_EVAL_COMPLETE) {
        c->result = (RelayJudgment){.steps = trial.result.steps};
        return stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
    }
    return NULL;
}

/* Try the mathematical judgment first. An unresolved source claim can
 * mention an ordinary call in the proof, the expected type, or both.
 * Read them against one program revision. Only the resulting syntax
 * enters the checker. Conversion and declaration admission stay closed. */
static Atom *read_source(Typing *c, TmProgram *program, RelayRequest request,
                         Atom *source, Atom **term, Atom **expected, SpaceTheoryReads *reads) {
    if (c->result.outcome != CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT ||
        c->episode->completion != CETTA_EVAL_COMPLETE || !*term) return NULL;
    bool function = lambda(*term);
    if (request != RELAY_SOURCE && request != RELAY_ELABORATE && request != RELAY_LEVELS &&
        request != RELAY_NORMALIZE && !(request == RELAY_CONTRACT && function)) return NULL;
    bool claim = *expected && (request == RELAY_SOURCE || request == RELAY_LEVELS);
    if (!function && !claim && request != RELAY_ELABORATE) {
        Atom *head = operator_name(*term);
        if ((*term)->kind != ATOM_EXPR || (*term)->expr.len < 2 || !source_callable(c, program, head) ||
            cetta_relay_word_has_meaning(c->signature, atom_symbol_current_id(head))) return NULL;
        size_t first, end;
        if (reads) space_theory_reads_note(reads, atom_symbol_current_id(head));
        tm_equation_range(program, atom_symbol_current_id(head), &first, &end);
        if (first == end) return NULL;
    }
    size_t first, end;
    tm_equation_range(program, SYMBOL_ID_NONE, &first, &end);
    if (first != end) return NULL;
    if (reads) tm_note_open_equation_heads(reads);
    SourceReading reading = {.program = program, .dependencies = reads};
    Typing trial = *c;
    trial.source = &reading;
    trial.memo = NULL;
    trial.result = (RelayJudgment){.steps = c->result.steps};
    trial.obligations = NULL;
    trial.inserted = false;
    Atom *body = elaborate(&trial, source);
    Atom *goal = body && claim ? elaborate(&trial, *expected) : *expected;
    c->result.steps = trial.result.steps;
    if (!reading.read && !trial.result.reason) return NULL;
    c->result = trial.result;
    if (!body || (claim && !goal)) return NULL;
    *term = body;
    *expected = goal;
    return read_terms(c, term, expected, NULL, NULL);
}

static RelayJudgment judge_record(TmProgram *program, Arena *arena, CettaEvalEpisode *episode,
                           Atom *term, Atom *expected, Atom *other, RelayRequest request,
                           Atom *limit, SpaceTheoryReads *reads, RelayCheckCursor *task) {
    Atom *source = term;
    bool publish = request == RELAY_DEFINITION;
    if (publish) request = RELAY_SOURCE;
    bool normalize = request == RELAY_NORMALIZE || request == RELAY_EXECUTE;
    Typing c = {.signature = &program->binders, .arena = arena, .episode = episode};
    eval_c_stack_boundary_capture(&c.stack);
    bool continuing = task && task->type;
    if (task && task->admitted) {
        established(&c, program);
        c.needs = task->needs;
        c.result.steps = task->steps;
    } else if (!establish_at(&c, program, task)) return c.result;
    if (task) task->admitted = true;
    if (request == RELAY_INDUCTION) {
        /* A proposed declaration lives for this question only. It
         * sees the established prefix and cannot change that prefix. */
        if (expected) {
            c.retained = arena;
            if (!form(expected, "Inductive", 3)) reject(&c, "family-declaration");
            else if (!admit_math(&c, &(RelayDeclaration){.name = term, .spec = expected}, NULL) &&
                     !c.result.reason) {
                cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
                stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
            }
            if (c.result.reason) return c.result;
        }
        Family *f = family(&c, operator_name(term));
        if (f && term->kind == ATOM_EXPR) {
            Atom *target = NULL;
            term = elaborate(&c, term);
            if (!term || !read_terms(&c, &term, &target, NULL, NULL)) return c.result;
            f = instance_at(&c, NULL, f, term);
            if (!f) return c.result;
        }
        if (!f) outside(&c, "unknown-family");
        else if ((c.result.residual = describe_family(&c, f))) c.result.type = f->type;
        else if (!c.result.reason) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
            stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        }
        return c.result;
    }
    Atom *except = request == RELAY_USES ? other : NULL;
    bool infer_uses = form(except, "Opening", 2) && is(expected, "Infer");
    if (infer_uses) expected = NULL;
    if (request == RELAY_USES) other = NULL;
    /* Admission can reset arenas and extend the signature. Only the
     * following judgment borrows stable syntax and a fixed signature. */
    ArenaMark mark = arena_mark(arena);
    Atom *requested = expected;
    ReadMemo memo = {0};
    c.expand = request == RELAY_ELABORATE;
    c.memo = &memo;
    FillReading *reading = task ? task->reading : NULL;
    if (reading) term = reading->term;
    else if (!continuing) term = elaborate(&c, term);
    if (request == RELAY_SPINE) {
        c.result.type = term ? read_spine(&c, term, other) : NULL;
        if (!c.result.type && !c.result.reason) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
            stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        }
        read_memo_free(&memo);
        return c.result;
    }
    if (continuing) expected = task->type;
    if (reading) expected = reading->expected;
    if (!term || (!continuing && !reading && expected && !(expected = elaborate(&c, expected))) ||
        (other && !(other = elaborate(&c, other)))) {
        if (!c.result.reason) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
            stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        }
        read_memo_free(&memo);
        return c.result;
    }
    c.limit = limit;
    Atom *input = term, *goal = expected;
    struct RelayAdmission *prefix =
        request == RELAY_SOURCE && goal && !other && !limit && lambda(input) &&
        atom_is_exact_data(input) && atom_is_exact_data(goal) ? program->admission : NULL;
    uint64_t start = c.result.steps;
    bool hit = prefix && can_reuse(&c, prefix->candidate, input, goal);
    Atom *type = hit ? atom_deep_copy(arena, arg(prefix->candidate->term.read.result, 1)) :
        continuing ? continue_check(&c, task) : read_terms(&c, &term, &expected, other, task);
    if (continuing && type) term = task->proposal;
    if (hit && !type) {
        cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
        stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        read_memo_free(&memo);
        return c.result;
    }
    bool submitted = prefix && !hit && type && !memo.names.reads && !c.obligations &&
        c.result.steps != UINT64_MAX;
    uint64_t debit = c.result.steps - start;
    Requirements required = c.needs;
    if (!type && !other && term && atom_has_vars(term) &&
        (request == RELAY_SOURCE || request == RELAY_ELABORATE || request == RELAY_NORMALIZE) &&
        c.result.outcome == CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT &&
        episode->completion == CETTA_EVAL_COMPLETE)
        type = solve_application(&c, &term, &expected);
    if (!type && !other) {
        type = read_source(&c, program, request, source, &term, &expected, reads);
        /* A live call is meaningful only in this revision. Publish its
         * checked reading. Keep existing declarations as written so that
         * named references and their opacity survive publication. */
        if (type && publish) {
            source = term;
            requested = expected;
        }
    }
    if (limit || request == RELAY_LEVELS) {
        if (type) type = at_levels(&c, term, expected, limit);
        else if (c.needs.extension && c.result.outcome == CETTA_NIK_OUTCOME_REFUTED) {
            /* An ordinary negative comparison outside the selected
             * theory cannot refute a judgment in that theory. */
            c.result.outcome = CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
            c.result.reason = c.needs.extension;
        }
    }
    if (type) c.result.type = infer_uses ? type :
        task && task->type ? continue_normal(&c, &task->normal, type) : normal(&c, type);
    if (c.result.type && request == RELAY_USES) {
        if (!expected && !infer_uses) outside(&c, "expected-type");
        else c.result.residual = uses(&c, term, expected, except);
        if (!c.result.residual) c.result.type = NULL;
    }
    if (c.result.type && request == RELAY_ELABORATE) c.result.residual = term;
    if (c.result.type && publish) {
        c.result.residual = two(&c, "Definition", requested, source);
        if (!c.result.residual) c.result.type = NULL;
    }
    if (c.result.type && normalize) c.result.normal = normal(&c, term);
    if (c.result.type && (request == RELAY_CONTRACT || request == RELAY_EXECUTE))
        c.result.normal = export_value(&c, c.result.type, normalize ? c.result.normal : term);
    if (request == RELAY_CONTRACT && !c.result.reason) export_number(&c, source);
    if (c.result.type && request == RELAY_SPECIALIZE) {
        Atom *residual = unroll(&c, term);
        if (residual && check(&c, NULL, residual, type)) {
            if (equal_at(&c, NULL, type, term, residual)) c.result.residual = residual;
            else outside(&c, "specialization-conversion");
        }
        if (!c.result.residual) c.result.type = NULL;
    }
    if (!c.result.reason && (!c.result.type ||
            ((normalize || request == RELAY_CONTRACT) && !c.result.normal))) {
        cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
        stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
    }
    if (submitted && !c.result.reason && episode->completion == CETTA_EVAL_COMPLETE)
        remember_check(&c, prefix, input, goal, term, expected, required, debit);
    if (task && (task->type || task->reading) && episode->completion == CETTA_EVAL_INCOMPLETE_FUEL) {
        task->needs = c.needs;
        task->steps = c.result.steps;
    }
    /* A check returning its caller's original type or only a verdict
     * exports no scratch syntax. The saved declaration, if any, owns
     * its terms. A normalized type, open retry or solution can still
     * mention this region and must keep it. */
    if (requested && (request == RELAY_SOURCE || request == RELAY_SYNTHESIZE) &&
        (!c.result.type || c.result.type == requested) && !c.result.normal &&
        !c.result.residual && !c.result.retry && !c.result.solutions && !c.result.witness &&
        !arena_at_mark(arena, mark))
        arena_reset(arena, mark);
    read_memo_free(&memo);
    return c.result;
}

RelayJudgment relay_judge_record(TmProgram *program, Arena *arena, CettaEvalEpisode *episode,
                           Atom *term, Atom *expected, Atom *other, RelayRequest request,
                           Atom *limit, SpaceTheoryReads *reads) {
    return judge_record(program, arena, episode, term, expected, other, request, limit, reads, NULL);
}

RelayJudgment relay_judge_contract(TmProgram *program, Arena *arena, CettaEvalEpisode *episode,
                           Atom *term, Atom *expected, SpaceTheoryReads *reads,
                           RelayCheckCursor **saved) {
    if (!saved || (!*saved && !episode->budget_limited) || !term || !expected ||
        !atom_is_exact_data(term) || !atom_is_exact_data(expected) || lambda(term))
        return relay_judge_record(program, arena, episode, term, expected, NULL,
                                  RELAY_CONTRACT, NULL, reads);
    RelayCheckCursor start = {.program = program, .source = term, .target = expected};
    RelayCheckCursor *task = *saved;
    if (!task || task->program != program || !atom_eq(task->source, term) ||
        !atom_eq(task->target, expected)) task = &start;
    RelayJudgment result = judge_record(program, arena, episode, term, expected, NULL,
                                        RELAY_CONTRACT, NULL, reads, task);
    if (episode->completion == CETTA_EVAL_INCOMPLETE_FUEL) {
        if (!*saved) *saved = arena_alloc(arena, sizeof **saved);
        if (*saved && *saved != task) **saved = *task;
    } else if (task == *saved) *saved = NULL;
    return result;
}

bool relay_contract_check_current(const RelayCheckCursor *saved, const Space *space) {
    return space_theory_token_matches_live_space(saved->program->token, space);
}

RelayJudgment relay_judge(TmProgram *program, Arena *arena,
                          CettaEvalEpisode *episode, Atom *term, Atom *expected,
                          Atom *other, RelayRequest request, Atom *limit) {
    return relay_judge_record(program, arena, episode, term, expected, other, request, limit, NULL);
}

/* Check the syntax carried by a runtime value. No normal form or
 * proof is returned. A simple domain may use the result sort of a
 * neutral application whose operands check. A dependent telescope
 * still needs its mathematical witness. */
static bool declared_as(Space *space, Arena *arena, Atom *subject, Atom *type) {
    Atom **types = NULL;
    uint32_t n = space_declared_types(space, SPACE_TYPES_WRITTEN_DISTINCT, arena, subject, &types);
    bool found = false;
    for (uint32_t i = 0; i < n && !found; ++i) found = atom_eq(types[i], type);
    free(types);
    return found;
}

typedef struct ContractLocal {
    Atom *name, *subject;
    const struct ContractLocal *outer;
} ContractLocal;

typedef struct {
    Atom *source;
    Atom *range;
    Atom **fields;
} ContractCall;

typedef struct ContractField {
    Atom *value, *type;
    const ContractLocal *locals;
    bool held;
    struct ContractField *next;
    ContractCall *call;
    unsigned position;
} ContractField;

static bool contract_push(Typing *c, ContractField **stack, Atom *v, Atom *t,
                          const ContractLocal *locals, bool held) {
    if (!v || !cetta_eval_episode_step(c->episode, 1)) return false;
    ContractField *child = arena_alloc(c->arena, sizeof *child);
    if (!child) return false;
    *child = (ContractField){.value = v, .type = t, .locals = locals, .held = held, .next = *stack};
    *stack = child;
    return true;
}

/* A held alternative has not run. Its checking can leave a question
 * open, but even a bad alternative need never be selected. A variable
 * pattern binds the whole input, which keeps its original lexical scope. */
static CettaNikOutcomeV1 held_alternatives(Typing *c, ContractField **stack, Atom *v,
                                         Atom *t, const ContractLocal *locals) {
    bool cases = form(v, "case", 2), single = form(v, "let", 3);
    Atom *rows = single ? NULL : arg(v, cases ? 2 : 1);
    if (rows && (rows->kind != ATOM_EXPR || !rows->expr.len))
        return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    Atom *subject = single ? arg(v, 2) : cases ? arg(v, 1) : NULL;
    for (CettaExprLen i = rows ? rows->expr.len : 1; i; --i) {
        Atom *arm = rows ? rows->expr.elems[i - 1] : arg(v, 3);
        Atom *pattern = single ? arg(v, 1) : NULL;
        if (cases) {
            if (arm->kind != ATOM_EXPR || arm->expr.len != 2)
                return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
            pattern = arg(arm, 0);
            arm = arg(arm, 1);
        }
        const ContractLocal *inner = locals;
        if (pattern && pattern->kind == ATOM_VAR) {
            ContractLocal *binding = arena_alloc(c->arena, sizeof *binding);
            if (!binding) return CETTA_NIK_OUTCOME_INCOMPLETE;
            *binding = (ContractLocal){pattern, subject, locals};
            inner = binding;
        } else if (pattern && atom_has_vars(pattern)) {
            return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
        }
        if (!contract_push(c, stack, arm, t, inner, true)) return CETTA_NIK_OUTCOME_INCOMPLETE;
    }
    /* Even an unused subject needs its own typing. */
    if (subject && !contract_push(c, stack, subject, NULL, locals, true))
        return CETTA_NIK_OUTCOME_INCOMPLETE;
    return CETTA_NIK_OUTCOME_ESTABLISHED;
}

/* Only nondependent constructor fields can inherit this runtime
 * reading. In particular a data check cannot substitute a symbolic
 * application for a proof in the domain of a later argument. */
static CettaNikOutcomeV1 constructor_contract(Typing *c, Family *f, Atom *v,
        const ContractLocal *locals, bool held, ContractField **stack) {
    Constructor *k = f && !f->arity ? constructor(f, arg(v, 0)) : NULL;
    if (!k || k->arity != inputs(v)) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    Atom *type = k->type;
    for (unsigned i = 1; i <= k->arity; ++i) {
        if (!form(type, "Pi", 2) || arg(type, 1)->kind != ATOM_SYMBOL)
            return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
        if (!contract_push(c, stack, arg(v, i), arg(type, 1), locals, held))
            return CETTA_NIK_OUTCOME_INCOMPLETE;
        type = arg(type, 2);
    }
    return atom_eq(type, f->name) ? CETTA_NIK_OUTCOME_ESTABLISHED : CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
}

/* A unique written arrow is only a candidate. The active program
 * must see the same declaration and its matcher must rule out every
 * clause, including a clause added since the value was quoted. */
static const TmDeclaration *contract_arrow(TmProgram *program, Space *space, Atom *v) {
    const TmDeclaration *d = tm_declaration(program, operator_name(v));
    if (!d || d->dependent || d->schema || d->next != UINT32_MAX ||
        v->kind != ATOM_EXPR || d->count + 1 != v->expr.len || atom_has_vars(v)) return NULL;
    const Atom *arrow = space_single_arrow_declaration(space, d->head, d->count);
    return arrow && atom_eq((Atom *)arrow, d->type) ? d : NULL;
}

bool relay_contract_inputs(TmProgram *program, Space *space, Arena *arena,
                            CettaEvalEpisode *episode, const SpaceRuleUse *use,
                            RelayInputCursor *cursor) {
    Atom *written = use->written;
    const TmDeclaration *d = contract_arrow(program, space, written);
    if (!d && (tm_declaration(program, operator_name(written)) ||
               tm_declaration(use->table, operator_name(written)))) return false;
    if (use->effective->kind != ATOM_EXPR || written->expr.len != use->effective->expr.len)
        return false;
    if (!cursor->position) {
        if (!cetta_eval_episode_step(episode, 1)) return false;
        cursor->position = 1;
    }
    while (cursor->position < written->expr.len) {
        CettaExprIndex i = cursor->position;
        Atom *v = arg(written, i);
        if (!cursor->normal) {
            if (d) {
                Atom *t = arg(d->type, i);
                if (is(t, "Atom") || is(t, "%Undefined%") || t->kind != ATOM_SYMBOL) return false;
                RelayJudgment j = relay_judge_contract(program, arena, episode, v, t, NULL,
                                                       &cursor->check);
                if (j.outcome != CETTA_NIK_OUTCOME_ESTABLISHED || j.declaration || !j.normal)
                    return false;
                cursor->normal = j.normal;
                cursor->witness = j.witness;
            } else {
                if (!cetta_eval_episode_step(episode, 1)) return false;
                cursor->normal = v;
            }
        }
        Atom *effective = cursor->normal;
        if (!d || (cursor->witness && effective != cursor->witness))
            effective = natural_view(program, arena, written, i, effective, cursor->witness,
                                     episode, cursor);
        if (!effective || !atom_eq(effective, arg(use->effective, i))) return false;
        *cursor = (RelayInputCursor){.position = i + 1};
    }
    return true;
}

typedef struct { Typing *typing; TmProgram *program; SpaceTheoryReads *reads; } ContractReading;

/* A typing derivation for a quoted computation does not say which
 * pattern it will match. For already checked fields, only literals
 * and constructor trees can justify a mismatch without performing it. */
static bool contract_needs_evaluation(const Atom *term, void *context) {
    ContractReading *read = context;
    if (!cetta_eval_episode_step(read->typing->episode, 1)) return true;
    if (term->kind != ATOM_EXPR || !term->expr.len) return false;
    Atom *head = term->expr.elems[0];
    if (head->kind != ATOM_SYMBOL) return true;
    size_t i, end;
    if (read->reads) space_theory_reads_note(read->reads, atom_symbol_current_id(head));
    tm_equation_range(read->program, atom_symbol_current_id(head), &i, &end);
    if (i != end) return true;
    for (Family *f = read->typing->families; f; f = f->older)
        if (constructor(f, head)) return false;
    return true;
}

CettaNikOutcomeV1 relay_data_contract(TmProgram *program, Space *space, Arena *arena,
        CettaEvalEpisode *episode, Atom *value, Atom *expected,
        RelayUnmatched unmatched, void *context, SpaceTheoryReads *reads, RelayDataCursor *cursor) {
    if (!unmatched || !expected || expected->kind != ATOM_SYMBOL) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
    Typing c = {.signature = &program->binders, .arena = arena, .episode = episode};
    eval_c_stack_boundary_capture(&c.stack);
    if (cursor && cursor->field) established(&c, program);
    else if (!establish(&c, program)) return c.result.outcome;
    ContractField root = {.value = value, .type = expected};
    Atom *nominal_sort = atom_symbol(arena, "Type");
    for (ContractField *field = cursor && cursor->field ? cursor->field : &root; field;) {
        /* The root lives on this stack. Only its allocated descendants
         * can survive the visit, including the final joint range test. */
        if (cursor && field != &root && cursor->field != field) {
            cursor->field = field;
            cursor->operand = NULL;
        }
        if (!cetta_eval_episode_step(episode, 1)) return CETTA_NIK_OUTCOME_INCOMPLETE;
        Atom *v = field->value, *t = field->type;
        ContractCall *call = field->call;
        unsigned position = field->position;
        const ContractLocal *locals = field->locals;
        bool held = field->held;
        field = field->next;
        /* Position zero follows all the operands. Check the joint
         * converted call, since a pattern may relate two positions. */
        if (call && !position) {
            if (call->fields) {
                Atom *checked = atom_expr(arena, call->fields, call->source->expr.len);
                if (!checked) return CETTA_NIK_OUTCOME_INCOMPLETE;
                CettaNikOutcomeV1 status = unmatched(context, checked);
                if (status != CETTA_NIK_OUTCOME_ESTABLISHED) return status;
            }
            /* Different spellings by themselves are inconclusive.
             * Only compare the ranges after the fields have checked
             * and both readings have been found neutral. */
            if (!atom_eq(call->range, t)) {
                if (call->range->kind != ATOM_SYMBOL) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
                int64_t actual = level(&c, NULL, call->range);
                int64_t wanted = actual < 0 ? -1 : level(&c, NULL, t);
                if (wanted < 0) return c.result.outcome == CETTA_NIK_OUTCOME_INCOMPLETE ?
                    CETTA_NIK_OUTCOME_INCOMPLETE : CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
                Atom *universe = sort(&c, actual > wanted ? actual : wanted);
                if (!universe) return CETTA_NIK_OUTCOME_INCOMPLETE;
                if (!equal_at(&c, NULL, universe, call->range, t)) {
                    if (c.result.outcome == CETTA_NIK_OUTCOME_INCOMPLETE) return c.result.outcome;
                    if (held || c.result.reason || c.obligations) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
                    return CETTA_NIK_OUTCOME_REFUTED;
                }
            }
            continue;
        }
        while (v->kind == ATOM_VAR) {
            if (!locals) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
            if (!cetta_eval_episode_step(episode, 1)) return CETTA_NIK_OUTCOME_INCOMPLETE;
            if (var_id_eq(v->var_id, locals->name->var_id)) v = locals->subject;
            locals = locals->outer;
        }
        if (!t) {
            /* The subject of a held binding has no expected type. */
            if (v->kind == ATOM_SYMBOL) {
                const Atom *a = space_single_symbol_declaration(space, atom_symbol_current_id(v));
                if (a && a->kind == ATOM_SYMBOL && declared_as(space, arena, (Atom *)a, nominal_sort)) continue;
            }
            const TmDeclaration *d = contract_arrow(program, space, v);
            if (d) t = arg(d->type, d->count + 1);
        }
        bool nominal = t && t->kind == ATOM_SYMBOL && declared_as(space, arena, t, nominal_sort);
        if (!nominal) {
            /* The top-level question has already been checked. */
            if (v != value && !atom_has_vars(v)) {
                RelayJudgment j = call ?
                    relay_judge_contract(program, arena, episode, v, t, reads,
                                         cursor ? &cursor->operand : NULL) :
                    relay_judge_record(program, arena, episode, v, t, NULL, RELAY_SYNTHESIZE, NULL, reads);
                if (j.outcome == CETTA_NIK_OUTCOME_ESTABLISHED) {
                    if (call) {
                        if (v->kind == ATOM_EXPR) {
                            ContractReading read = {&c, program, reads};
                            bool complete = false;
                            bool redex = atom_graph_any_checked(v, contract_needs_evaluation,
                                                                NULL, &read, SIZE_MAX, &complete);
                            if (!complete || episode->completion != CETTA_EVAL_COMPLETE)
                                return CETTA_NIK_OUTCOME_INCOMPLETE;
                            if (redex) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
                        }
                        /* The mismatch concerned the written input. A
                         * quotation can still match after conversion,
                         * for example 0 at a zero constructor pattern. */
                        Atom *checked = j.normal;
                        if (j.witness && checked != j.witness)
                            checked = relay_natural_argument(program, arena, call->source, position, checked, j.witness);
                        if (!checked) return CETTA_NIK_OUTCOME_INCOMPLETE;
                        if (!atom_eq(checked, v)) {
                            if (!call->fields) {
                                size_t bytes = call->source->expr.len * sizeof *call->fields;
                                call->fields = arena_alloc(arena, bytes);
                                if (!call->fields) return CETTA_NIK_OUTCOME_INCOMPLETE;
                                memcpy(call->fields, call->source->expr.elems, bytes);
                            }
                            call->fields[position] = checked;
                        }
                    }
                    continue;
                }
                if (j.outcome == CETTA_NIK_OUTCOME_INCOMPLETE) return j.outcome;
                if (j.outcome == CETTA_NIK_OUTCOME_REFUTED)
                    return held ? CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT : j.outcome;
            }
            if (!t || t->kind != ATOM_SYMBOL) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
            if (level(&c, NULL, t) < 0) return c.result.outcome == CETTA_NIK_OUTCOME_INCOMPLETE ?
                CETTA_NIK_OUTCOME_INCOMPLETE : CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
        } else if (v->kind == ATOM_SYMBOL && declared_as(space, arena, v, t)) continue;
        if (v->kind != ATOM_EXPR || !v->expr.len || arg(v, 0)->kind != ATOM_SYMBOL)
            return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;

        const TmDeclaration *d = contract_arrow(program, space, v);
        if (d) {
            CettaNikOutcomeV1 status = unmatched(context, v);
            if (status != CETTA_NIK_OUTCOME_ESTABLISHED) return status;
            ContractCall *pending = arena_alloc(arena, sizeof *pending);
            if (!pending || !contract_push(&c, &field, v, t, locals, held)) return CETTA_NIK_OUTCOME_INCOMPLETE;
            *pending = (ContractCall){.source = v, .range = arg(d->type, d->count + 1)};
            field->call = pending;
            for (unsigned i = d->count; i; --i) {
                Atom *domain = arg(d->type, i);
                if (is(domain, "Atom") || is(domain, "%Undefined%")) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
                if (!contract_push(&c, &field, arg(v, i), domain, locals, held))
                    return CETTA_NIK_OUTCOME_INCOMPLETE;
                field->call = pending;
                field->position = i;
            }
            continue;
        }

        /* Interpret only unshadowed forms. A held run may inspect the
         * typing of its operand, never execute a branch to obtain it. */
        size_t first, end;
        if (reads) space_theory_reads_note(reads, atom_symbol_current_id(arg(v, 0)));
        tm_equation_range(program, atom_symbol_current_id(arg(v, 0)), &first, &end);
        if (first != end || tm_declaration(program, arg(v, 0))) return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
        if (form(v, "if", 3)) {
            if (!held && arg(v, 1)->kind == ATOM_GROUNDED && arg(v, 1)->ground.gkind == GV_BOOL)
                return CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT;
            if (!contract_push(&c, &field, arg(v, 3), t, locals, true) ||
                !contract_push(&c, &field, arg(v, 2), t, locals, true) ||
                !contract_push(&c, &field, arg(v, 1), atom_symbol(arena, "Bool"), locals, true))
                return CETTA_NIK_OUTCOME_INCOMPLETE;
        } else if (held && form(v, "run", 1)) {
            if (!contract_push(&c, &field, arg(v, 1), t, locals, true)) return CETTA_NIK_OUTCOME_INCOMPLETE;
        } else if (held && (form(v, "superpose", 1) || form(v, "case", 2) || form(v, "let", 3))) {
            CettaNikOutcomeV1 status = held_alternatives(&c, &field, v, t, locals);
            if (status != CETTA_NIK_OUTCOME_ESTABLISHED) return status;
        } else if (arithmetic(v) && (is(t, "Nat") || is(t, "Number"))) {
            if (!contract_push(&c, &field, arg(v, 2), t, locals, held) ||
                !contract_push(&c, &field, arg(v, 1), t, locals, held))
                return CETTA_NIK_OUTCOME_INCOMPLETE;
        } else {
            CettaPredicateDomain domain = cetta_predicate_domain(atom_symbol_current_id(arg(v, 0)), v->expr.len - 1);
            if (is(t, "Bool") && domain != CETTA_PREDICATE_OTHER) {
                for (CettaExprLen i = v->expr.len - 1; i; --i) {
                    Atom *x = v->expr.elems[i];
                    Atom *type = t;
                    if (domain == CETTA_PREDICATE_NUMERIC) {
                        const TmDeclaration *input = contract_arrow(program, space, x);
                        bool number = input && is(arg(input->type, input->count + 1), "Number");
                        type = atom_symbol(arena, number ? "Number" : "Nat");
                    }
                    if (!contract_push(&c, &field, x, type, locals, true))
                        return CETTA_NIK_OUTCOME_INCOMPLETE;
                }
                continue;
            }
            CettaNikOutcomeV1 status = constructor_contract(&c, family(&c, t), v, locals, held, &field);
            if (status != CETTA_NIK_OUTCOME_ESTABLISHED) return status;
        }
    }
    return CETTA_NIK_OUTCOME_ESTABLISHED;
}
