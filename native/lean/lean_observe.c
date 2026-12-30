/* Checking a ground observation by computation.
 *
 * The claim is that one expression, in a specified local context, computes
 * to a particular Boolean constructor or numeral. While checking it, keep
 * delayed arguments in their lexical environment.
 * A constructor exposes its fields without computing them. A recursor can
 * demand one field, discard another and share a third with a recursive call.
 * No expression is turned back into source text along this path.
 *
 * This reduction uses only the computational fragment. Open variables,
 * axioms and opaque constants can be passed around but forcing one gets
 * stuck. There is no decision here about general definitional equality.
 */
#include "lean_operations.h"
#include "native/mam/cetta_mam_place_env.h"
#include <string.h>

typedef struct Cell Cell;
typedef enum { PAIR, DELAYED, BUSY, READY, FUNCTION, HEAD, NUMBER, PROPOSITION, UNKNOWN } Kind;
struct Cell {
    unsigned refs;
    Kind kind;
    union {
        struct { union { LeanTerm term; uint32_t length; }; uint32_t number_of_cell; };
        Cell *link;
    };
    union { struct { Cell *arg, *rest; }; CettaBigInteger number; };
};

/* Demands in one declaration can share a suspension. Its value depends on
 * the code and on the values of the variables that the code mentions, and
 * these are the key. A numeral or a constructor without fields is its own
 * key wherever it was computed. Any other value is known by its cell, which
 * the demand then owns, because the address of a released cell is used again.
 * The prefix is fixed for the lifetime of the tables. */
enum { MENTIONED = 6, SMALL_EVALUATION = 512, PLACES = 65536 };
typedef struct {
    LeanTerm code;
    uint64_t key[MENTIONED];
    Cell *value;
} Demand;

/* Each code keeps its last demand. A code whose earlier demands return,
 * like the calls of a recursion on overlapping arguments, also uses the
 * table of calls. Of a first call only a mark is left. The second one
 * enters the table, so that calls without a return keep nothing alive.
 * A code stops when fewer than one call in RETURN is found. */
typedef struct { Demand last; uint32_t tries; } Place;
enum { FIRST_CALLS = 1024, LARGEST_CALLS = 65536, MARKS = 65536, TRIES = 256, RETURN = 16 };

/* What is known about a code: its variables and its place. */
typedef struct { LeanTerm code; uint32_t place; uint64_t mentions; } Reach;
static const uint64_t MANY = UINT64_C(1) << 63;

/* A syntax cursor is independent of the lexical environment. The
 * declaration pointer is valid until this observation ends. It is read
 * at every step and fits into two registers. */
typedef struct {
    LeanTerm code;
    LeanTag tag;
    union {
        const LeanDecl *decl;
        uint32_t index;
        struct { LeanTerm fn, arg; } app;
        struct { LeanTerm body, value; } bind;
        struct { LeanTerm obj; uint32_t field; } proj;
    };
} Head;

typedef struct {
    CettaMamPlaceEnv seen;
    CettaMamPlaceScope tip;
    Cell *owner;
    bool busy;
} PositionIndex;

enum { HEAD_SLOTS = 2048 };
typedef struct {
    PositionIndex index;
    Head heads[HEAD_SLOTS];
    Reach reach[HEAD_SLOTS];
} ObservationCache;

typedef struct LeanEvaluation {
    LeanKernel *k;
    Arena heap;
    Cell *available;
    TcTermMemo demanded, mentions, places;
    Cell **definitions;
    uint64_t *masks;
    Place *place;
    Demand *calls;
    uint32_t *marks;
    size_t capacity, mask_count, mask_capacity, place_count, place_capacity;
    size_t call_capacity, call_count;
    size_t live_numbers;
    uint32_t cells;
    Cell *zero, *neutral;
    ObservationCache *cache;
    bool naturals;
    bool equality;
    uint64_t reductions;
    LeanTerm requested;
    bool closed, observing;
} Observation;

LeanTerm lean_take_observation_request(LeanKernel *k) {
    Observation *o = k->evaluation;
    if (!o || o->observing) return 0;
    LeanTerm term = o->requested;
    o->requested = 0;
    return term;
}

static Cell *keep(Cell *v) {
    if (v) ++v->refs;
    return v;
}

/* Reference counting reclaims acyclic cells immediately into o->available
 * using released cells as the traversal stack so discarding a long input
 * never recurses on the C stack. Any cyclic suspension graph retained at
 * teardown has its NUMBER payloads reclaimed before arena_free. */
static void release(Observation *o, Cell *v) {
    if (!v || --v->refs) return;
    v->link = NULL;
    while (v) {
        Cell *next = v->link;
        if (v->kind == NUMBER) {
            cetta_big_free(&v->number);
            v->kind = UNKNOWN;
            --o->live_numbers;
        } else {
            if (v->arg && !--v->arg->refs) {
                v->arg->link = next;
                next = v->arg;
            }
            if (v->rest && !--v->rest->refs) {
                v->rest->link = next;
                next = v->rest;
            }
        }
        v->link = o->available;
        o->available = v;
        v = next;
    }
}

static inline Cell *cell(Observation *o, Kind kind, LeanTerm term, Cell *arg, Cell *rest) {
    Cell *v = o->available;
    if (v) o->available = v->link;
    /* Charge growth, not reuse. A suspended recursion can have many
     * live arguments before its first observable constructor. */
    else if (lean_tick(o->k))
        v = arena_try_alloc(&o->heap, sizeof(*v));
    if (!v) {
        lean_fail(o->k, LEAN_RESOURCE, "closure");
        release(o, arg);
        release(o, rest);
        return NULL;
    }
    *v = (Cell){.refs=1, .kind=kind, .term=term, .number_of_cell=++o->cells, .arg=arg, .rest=rest};
    return v;
}

static Cell *number(Observation *o) {
    Cell *v = cell(o, NUMBER, 0, NULL, NULL);
    if (v) {
        cetta_big_init(&v->number);
        ++o->live_numbers;
    }
    return v;
}

static uint32_t length(Cell *list) { return list ? list->length : 0; }

/* Environments and pending arguments have the same spine. Cons consumes
 * both references. The inner binder or first argument is at the front. */
static Cell *cons(Observation *o, Cell *v, Cell *list) {
    return cell(o, PAIR, 1 + length(list), v, list);
}

static Cell *skip(Cell *list, uint32_t n) {
    while (list && n--) list = list->rest;
    return list;
}

static Cell *get(Cell *list, uint32_t n) {
    Cell *p = skip(list, n);
    return p ? p->arg : NULL;
}

static Cell *prepend(Observation *o, Cell *xs, uint32_t n, Cell *ys) {
    Cell *local[16];
    Cell **items = n <= 16 ? local : malloc(n * sizeof(*items));
    if (!items) {
        lean_fail(o->k, LEAN_RESOURCE, "argument spine");
        release(o, ys);
        return NULL;
    }
    for (uint32_t i = 0; i < n; ++i, xs = xs->rest) items[i] = xs->arg;
    while (n && !o->k->status) ys = cons(o, keep(items[--n]), ys);
    if (items != local) free(items);
    return ys;
}

/* A theorem always inhabits Prop, so its term arguments are proof-irrelevant
 * once its type is fixed by the surrounding context. */
static bool always_proof(LeanKernel *k, LeanTerm t) {
    const LeanDecl *d = lean_root_decl(k, t);
    return d && d->kind == LD_THM;
}

/* Forcing a theorem, opaque constant, or axiom always gets stuck, regardless
 * of its arguments. In particular a suspended constructor proof need
 * not retain the entire recursion that produced its fields. This is
 * local to evaluation. Typing still checks every argument. */
static bool always_stuck(LeanKernel *k, LeanTerm t) {
    const LeanDecl *d = lean_root_decl(k, t);
    return d && (d->kind == LD_THM || d->kind == LD_OPAQUE || d->kind == LD_AXIOM);
}

/* The variables that can influence the value of t, one bit for each. MANY
 * stands for an index too large for a bit and for a term too deep to
 * search, and only loses sharing. A type has no influence on a value. */
static uint64_t mentions(Observation *o, LeanTerm t, unsigned depth) {
    LeanKernel *k = o->k;
    if (tc_locally_closed(k->terms, t) == TC_DECIDED_ADMITTED) return 0;
    LeanTag op = tag(k, t);
    if (op == L_VAR) {
        uint32_t i = index_of(k, first(k, t));
        return i < 63 ? UINT64_C(1) << i : MANY;
    }
    uint32_t known = tc_memo_get(&o->mentions, t);
    if (known) return o->masks[known-1];
    if (depth == 64 || !lean_tick(k)) return MANY;
    uint64_t m = MANY;
    if (op == L_APP) {
        m = always_proof(k, t) ? 0 : mentions(o, first(k, t), depth+1) | mentions(o, second(k, t), depth+1);
    } else if (op == L_PROJ) {
        m = mentions(o, third(k, t), depth+1);
    } else if (op == L_LAM || op == L_LET) {
        m = mentions(o, body_of(k, t), depth+1);
        m = (m & MANY) | (m & ~MANY) >> 1;
        if (op == L_LET) m |= mentions(o, second(k, t), depth+1);
    }
    if (!lean_reserve(k, (void **)&o->masks, &o->mask_capacity, o->mask_count+1, sizeof(m))) return MANY;
    o->masks[o->mask_count++] = m;
    return lean_put(k, &o->mentions, t, (uint32_t)o->mask_count) ? m : MANY;
}

/* Cells are aligned, so the last two bits tell their addresses from the
 * other keys: tag 1 = small numeral, tag 2 = nullary head, tag 3 = closed
 * Sort/Pi syntax term. Zero means unkeyable (open neutral or stuck value)
 * and declines sharing so distinct open terms never alias. */
static uint64_t identity(Cell *v) {
    int64_t n;
    while (v && v->kind == READY) v = v->arg;
    if (!v) return 0;
    if (v->kind == UNKNOWN) return v->term ? (uint64_t)v->term << 2 | 3 : 0;
    if (v->kind == NUMBER && cetta_big_fits_i64(&v->number, &n) && n >= 0 && n <= INT64_MAX / 4)
        return (uint64_t)n << 2 | 1;
    if (v->kind == HEAD && !v->arg) return (uint64_t)v->term << 2 | 2;
    return (uint64_t)(uintptr_t)v;
}

static Cell *owned(uint64_t key) { return key & 3 ? NULL : (Cell *)(uintptr_t)key; }

static void forget(Observation *o, Demand *d) {
    for (unsigned i = 0; i < MENTIONED; ++i) release(o, owned(d->key[i]));
    release(o, d->value);
    *d = (Demand){0};
}

/* The new copy has its owners before the old one loses them. */
static void remember(Observation *o, Demand *d, const Demand *other) {
    for (unsigned i = 0; i < MENTIONED; ++i) keep(owned(other->key[i]));
    keep(other->value);
    forget(o, d);
    *d = *other;
}

static bool same_demand(const Demand *d, const Demand *e) {
    return d->value && d->code == e->code && !memcmp(d->key, e->key, sizeof(d->key));
}

static void forget_demands(Observation *o) {
    while (o->place_count) forget(o, &o->place[--o->place_count].last);
    for (size_t i = 0; i < o->call_capacity; ++i) forget(o, &o->calls[i]);
    free(o->calls);
    o->calls = NULL;
    free(o->marks);
    o->marks = NULL;
    o->call_capacity = o->call_count = 0;
    free(o->places.slots);
    o->places = (TcTermMemo){0};
    if (o->cache) memset(o->cache->reach, 0, sizeof(o->cache->reach));
}

static bool find_place(Observation *o, Reach *r, LeanTerm code) {
    uint64_t m = mentions(o, code, 0);
    *r = (Reach){.code=code, .mentions=__builtin_popcountll(m) > MENTIONED ? MANY : m};
    if (r->mentions & MANY) return true;
    r->place = tc_memo_get(&o->places, code);
    if (r->place) return true;
    if (o->place_count == PLACES) {
        Reach same = *r;
        forget_demands(o);
        *r = same;
    }
    if (!lean_reserve(o->k, (void **)&o->place, &o->place_capacity, o->place_count+1, sizeof(Place)) ||
        !lean_put(o->k, &o->places, code, (uint32_t)o->place_count + 1)) return false;
    o->place[o->place_count] = (Place){0};
    r->place = (uint32_t)++o->place_count;
    return true;
}

/* The numbers of the cells, unlike their addresses, are the same in every
 * run, and so is the work. */
static uint64_t call_hash(const Demand *d) {
    uint64_t h = d->code;
    for (unsigned i = 0; i < MENTIONED; ++i) {
        Cell *v = owned(d->key[i]);
        h = (h ^ (v ? (uint64_t)v->number_of_cell << 2 : d->key[i])) * UINT64_C(0x9e3779b97f4a7c15);
        h ^= h >> 29;
    }
    return h ^ h >> 32;
}

/* Was there a call with this hash before? */
static bool marked(Observation *o, uint64_t h) {
    if (!o->marks) o->marks = calloc(MARKS, sizeof(*o->marks));
    if (!o->marks) return false;
    uint32_t *mark = &o->marks[h % MARKS], sign = (uint32_t)(h >> 32) | 1;
    if (*mark == sign) return true;
    *mark = sign;
    return false;
}

/* A call takes the place of another one with the same hash. The table
 * grows while it is being filled. Without memory there is less sharing. */
static void remember_call(Observation *o, const Demand *d, uint64_t h) {
    if (o->call_count >= o->call_capacity / 2 && o->call_capacity < LARGEST_CALLS) {
        size_t capacity = o->call_capacity ? 2 * o->call_capacity : FIRST_CALLS;
        Demand *calls = calloc(capacity, sizeof(*calls));
        if (calls) {
            o->call_count = 0;
            for (size_t i = 0; i < o->call_capacity; ++i) {
                Demand *old = &o->calls[i];
                if (!old->value) continue;
                Demand *slot = &calls[call_hash(old) & (capacity - 1)];
                if (slot->value) forget(o, slot);
                else ++o->call_count;
                *slot = *old;
            }
            free(o->calls);
            o->calls = calls;
            o->call_capacity = capacity;
        }
    }
    if (!o->calls) return;
    Demand *slot = &o->calls[h & (o->call_capacity - 1)];
    o->call_count += !slot->value;
    remember(o, slot, d);
}

/* The suspension of a code in this environment, or its closure. */
static Cell *shared(Observation *o, LeanTerm code, Cell *env) {
    Reach *r = &o->cache->reach[code % HEAD_SLOTS];
    if (r->code != code && !find_place(o, r, code)) {
        *r = (Reach){0};
        return NULL;
    }
    if (r->mentions & MANY) return NULL;
    Demand d = {.code=code};
    uint32_t n = 0;
    for (uint64_t m = r->mentions; m; m &= m - 1) {
        uint64_t key = identity(get(env, (uint32_t)__builtin_ctzll(m)));
        if (!key) return NULL;
        d.key[n++] = key;
    }
    Place *p = &o->place[r->place-1];
    if (same_demand(&p->last, &d)) return keep(p->last.value);
    bool search = n && p->tries < TRIES;
    uint64_t h = search ? call_hash(&d) : 0;
    if (search) {
        Demand *call = o->calls ? &o->calls[h & (o->call_capacity - 1)] : NULL;
        if (call && same_demand(call, &d)) {
            p->tries -= p->tries < RETURN ? p->tries : RETURN;
            remember(o, &p->last, call);
            return keep(call->value);
        }
        ++p->tries;
    }
    d.value = always_stuck(o->k, code) ? keep(o->neutral)
            : cell(o, tag(o->k, code) == L_LAM ? FUNCTION : DELAYED, code, keep(n ? env : NULL), NULL);
    if (!d.value) return NULL;
    if (search && marked(o, h)) remember_call(o, &d, h);
    remember(o, &p->last, &d);
    return d.value;
}

static Head read_head(const LeanKernel *k, LeanTerm t) {
    Head h = {.code=t, .tag=tag(k, t)};
    switch (h.tag) {
    case L_CONST: {
        const LeanDecl *d = lean_find(k, first(k, t));
        if (d && width(k, d->params) == width(k, second(k, t))) h.decl = d;
        break;
    }
    case L_VAR: h.index = index_of(k, first(k, t)); break;
    case L_APP: h.app.fn = first(k, t); h.app.arg = second(k, t); break;
    case L_LAM: h.bind.body = body_of(k, t); break;
    case L_LET: h.bind.body = body_of(k, t); h.bind.value = second(k, t); break;
    case L_PROJ: h.proj.obj = third(k, t); h.proj.field = index_of(k, second(k, t)); break;
    default: break;
    }
    return h;
}

static inline Head head(Observation *o, LeanTerm t) {
    if (!o->cache) return read_head(o->k, t);
    Head *h = &o->cache->heads[t % HEAD_SLOTS];
    if (h->code != t) *h = read_head(o->k, t);
    return *h;
}

static inline Cell *delay(Observation *o, LeanTerm code, Cell *env) {
    Head h = head(o, code);
    switch (h.tag) {
    case L_VAR: {
        Cell *v = get(env, h.index);
        return keep(v ? v : o->neutral);
    }
    case L_SORT: case L_PI:
        if (tc_locally_closed(o->k->terms, code) == TC_DECIDED_ADMITTED)
            return cell(o, UNKNOWN, code, NULL, NULL);
        return keep(o->neutral);
    case L_APP:
        if (o->cache) {
            Cell *v = shared(o, code, env);
            if (v) return v;
        }
        break;
    case L_LAM:
        if (o->cache) {
            Cell *v = shared(o, code, env);
            if (v) return v;
        }
        return cell(o, FUNCTION, code, keep(env), NULL);
    case L_CONST: case L_NAT: case L_STRING: case L_BYTES:
        env = NULL;
        if (o->cache) {
            Cell *v = shared(o, code, NULL);
            if (v) return v;
        }
        break;
    default: break;
    }
    return cell(o, DELAYED, code, keep(env), NULL);
}

static Cell *evaluate(Observation *, LeanTerm, Cell *, Cell *);

static Cell *force(Observation *o, Cell *v);

typedef struct {
    Observation *o;
    Cell *v;
    Cell *out;
} ObserveForceHop;

static void observe_force_hop_run(void *ctx) {
    ObserveForceHop *h = (ObserveForceHop *)ctx;
    h->out = force(h->o, h->v);
}

/* Forcing borrows a suspension and returns one owned value. The update
 * forgets its old scope, including the branches it did not demand. */
static Cell *force(Observation *o, Cell *v) {
    if (!v || o->k->status || v->kind == UNKNOWN || v->kind == BUSY) return NULL;
    if (v->kind == READY) return keep(v->arg);
    if (v->kind != DELAYED) return keep(v);
    if (lean_stack_low(o->k)) {
        ObserveForceHop hop = {o, v, NULL};
        return lean_stack_hop(o->k, observe_force_hop_run, &hop) ? hop.out : NULL;
    }
    if (!lean_tick(o->k)) return NULL;
    v->kind = BUSY;
    Cell *scope = v->arg;
    v->arg = NULL;
    v->arg = evaluate(o, v->term, scope, NULL);
    v->kind = READY;
    return keep(v->arg);
}

/* Charge each observation for the definitions it actually needs. An
 * observation of a single numeral after a long import can touch none.
 * The table holds indices so recursively demanding another definition
 * can grow the slot vector without invalidating a borrowed cell. */
static Cell *global_value(Observation *o, LeanTerm identity, LeanTerm body) {
    uint32_t i = tc_memo_get(&o->demanded, identity);
    if (!i) {
        size_t count = o->demanded.used;
        if (!lean_reserve(o->k, (void **)&o->definitions, &o->capacity, count+1, sizeof(Cell *)))
            return NULL;
        i = (uint32_t)count + 1;
        if (!lean_put(o->k, &o->demanded, identity, i)) return NULL;
        o->definitions[count] = delay(o, body, NULL);
    }
    return force(o, o->definitions[i-1]);
}

/* The numeral that many steps after another one. */
static Cell *successor(Observation *o, const Cell *v, int64_t steps) {
    Cell *sum = number(o);
    if (sum && (!cetta_big_set_i64(&sum->number, steps) ||
                !cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &sum->number, &sum->number, &v->number))) {
        release(o, sum);
        lean_fail(o->k, LEAN_RESOURCE, "successor sum");
        return NULL;
    }
    return sum;
}

/* Numeric demand consumes a value and returns its compact form. Leave
 * succ as a constructor until this point so that a recursor can use
 * its head without computing the predecessor. An explicit spine can
 * be arbitrarily deep. Accumulate its length on the way down. A counter
 * adds one successor per step, so the predecessor keeps its number and
 * the next step does not count from the start. */
static Cell *compact(Observation *o, Cell *v) {
    LeanKernel *k = o->k;
    if (!v || v->kind != HEAD || !o->naturals) return v;
    LeanTerm s = mono(k, k->nat_succ);
    int64_t extra = 0;
    Cell *predecessor = NULL;
    while (v && v->kind == HEAD && v->term == s && length(v->arg) == 1) {
        if (extra == INT64_MAX || !lean_tick(k)) {
            release(o, predecessor);
            release(o, v);
            lean_fail(k, LEAN_RESOURCE, "successor chain");
            return NULL;
        }
        if (!extra++) predecessor = keep(v->arg->arg);
        Cell *previous = force(o, v->arg->arg);
        release(o, v);
        v = previous;
    }
    Cell *sum = v;
    if (extra && v) {
        sum = v->kind == NUMBER ? successor(o, v, extra) : NULL;
        if (sum && extra > 1 && predecessor->kind == READY) {
            Cell *known = successor(o, v, extra-1);
            if (known) {
                release(o, predecessor->arg);
                predecessor->arg = known;
            } else {
                release(o, sum);
                sum = NULL;
            }
        }
        release(o, v);
    }
    release(o, predecessor);
    return sum;
}

static Cell *calculate(Observation *o, const LeanDecl *d, Cell *args) {
    LeanKernel *k = o->k;
    Cell *rhs = args->rest ? compact(o, force(o, args->rest->arg)) : keep(o->zero);
    /* These three open equations are constant in the first operand.
     * Asking for its value can force an arbitrarily large discarded term.
     * A pointwise identity only on numerals would not suffice here. */
    if (args->rest && rhs && rhs->kind == NUMBER && !cetta_big_sign(&rhs->number)) {
        if (d->arithmetic == MUL || d->arithmetic == DIV) return rhs;
        if (d->arithmetic == POW) {
            release(o, rhs);
            Cell *one = number(o);
            if (one && !cetta_big_set_i64(&one->number, 1)) {
                release(o, one);
                lean_fail(k, LEAN_RESOURCE, "arithmetic identity");
                return NULL;
            }
            return one;
        }
    }
    Cell *lhs = rhs && rhs->kind == NUMBER ? compact(o, force(o, args->arg)) : NULL;
    Cell *result = NULL;
    if (lhs && lhs->kind == NUMBER) {
        result = number(o);
        LeanTerm b;
        if (result && !lean_compute_nat(k, d->arithmetic, d->radix, &lhs->number, &rhs->number,
                                         &result->number, &b)) {
            release(o, result);
            result = NULL;
        } else if (result && b) {
            release(o, result);
            result = cell(o, HEAD, mono(k, b), NULL, NULL);
        }
    }
    release(o, lhs);
    release(o, rhs);
    return result;
}

static bool cons_cell(const LeanKernel *k, LeanTerm x, LeanTerm ctor) {
    for (unsigned j = 0; j < 3; ++j) {
        if (tag(k, x) != L_APP) return false;
        x = first(k, x);
    }
    return tag(k, x) == L_CONST && first(k, x) == ctor;
}

/* A demand for position n indexes just the prefix through n. Root
 * identity fixes the constructor. An index stores syntax, so the same
 * spine can be interpreted in different lexical environments. */
static LeanTerm at_position(LeanKernel *k, LeanTerm root, LeanTerm ctor, uint32_t n) {
    if (!cons_cell(k, root, ctor)) return 0;
    LeanTerm node = root;
    if (n) {
        uint64_t frontier = lean_key(root, UINT32_MAX);
        uint32_t i = tc_memo_get(&k->positions, frontier);
        if (i) node = tc_memo_get(&k->positions, lean_key(root, i < n ? i : n));
        if (i < n) {
            while (i < n) {
                if (!lean_tick(k)) return 0;
                node = second(k, node);
                if (!cons_cell(k, node, ctor)) return 0;
                if (!lean_put(k, &k->positions, lean_key(root, ++i), node)) return 0;
            }
            if (!lean_put(k, &k->positions, frontier, i)) return 0;
        }
    }
    return second(k, first(k, node));
}

/* Use exactly the same closed parameter code even when the evaluator
 * has shared one suspension. Its computational demand can omit type
 * dependencies. READY keeps the original delayed code. */
static bool position_parameter(Observation *o, Cell *a, Cell *b) {
    if (!a || !b) return false;
    if ((a->kind != DELAYED && a->kind != READY) ||
        (b->kind != DELAYED && b->kind != READY)) return false;
    return a->term && a->term == b->term && lean_is_closed(o->k, a->term);
}

static bool position_head(Observation *o, LeanTerm ctor, Cell *param, Cell *v) {
    return v && v->kind == HEAD && v->term == ctor && length(v->arg) == 3 &&
           position_parameter(o, param, v->arg->arg);
}

/* Machines.Places.ConstructorPrefix and ConstructorLookup.cached_with_last
 * use only successful constructor observations. An unknown tail leaves
 * the complete application to its original equation.
 *
 * A forced constructor holds its argument spine, including already forced
 * tail suspensions. A single retained root therefore pins the complete
 * discovered chain of immutable argument spines. No captured argument
 * from another chain can be used after that root has been released. */
static Cell *position_value(Observation *o, Cell *root, Cell *param, uint32_t n) {
    PositionIndex *p = o->cache && !o->cache->index.busy ? &o->cache->index : NULL;
    Cell *args = root->arg;
    uint32_t i = 0;
    if (p) {
        p->busy = true;
        if (p->owner != root) {
            cetta_mam_place_env_reset(&p->seen);
            p->tip = 0;
            release(o, p->owner);
            p->owner = keep(root);
        } else if (p->seen.used) {
            uint32_t last = p->seen.used - 1;
            uint32_t j = last < n ? last : n;
            CettaMamPlace slot;
            if (cetta_mam_place_index(&p->seen, p->tip, last-j, &slot) == CETTA_MAM_PLACE_BOUND &&
                slot.syntax == root->term) {
                i = j;
                args = (Cell *)(uintptr_t)slot.context;
            }
        }
    }
    while (args) {
        /* Index growth is optional. The ordinary tail walk uses only
         * the charged constructors, also beyond the retained prefix. */
        if (p && i == p->seen.used && i < PLACES)
            (void)cetta_mam_place_extend(&p->seen, p->tip, 0,
                                          (CettaMamPlace){root->term, (uintptr_t)args}, &p->tip);
        if (i == n || !lean_tick(o->k)) break;
        Cell *next = force(o, get(args, 2));
        args = position_head(o, root->term, param, next) ? next->arg : NULL;
        release(o, next);
        ++i;
    }
    if (p) p->busy = false;
    return args && i == n ? force(o, get(args, 1)) : NULL;
}

static bool position_number(Observation *o, Cell *slot, uint32_t *out) {
    Cell *index = compact(o, force(o, slot));
    int64_t n = 0;
    bool known = index && index->kind == NUMBER && cetta_big_fits_i64(&index->number, &n);
    release(o, index);
    if (!known || n < 0 || n >= UINT32_MAX) return false;
    *out = (uint32_t)n;
    return true;
}

/* The sequence domain is F.{us} A in the original telescope. Read
 * the actual argument at A's position without demanding it, and
 * instantiate the constructor at the very same universe arguments. */
static Cell *lookup_default(Observation *o, const LeanDecl *d, LeanTerm levels, LeanTerm seq,
                            Cell *args) {
    if (!o->closed) return NULL;
    LeanKernel *k = o->k;
    uint32_t prefix = d->lookup.arity - 3;
    /* The first demand belongs to the definition. Borrow only a head
     * already exposed and still owned by the argument spine. */
    Cell *root = get(args, prefix);
    if (root && root->kind == READY) root = root->arg;
    if (!root || root->kind != HEAD) return NULL;
    uint32_t slot = index_of(k, first(k, second(k, seq)));
    if (slot >= prefix) return NULL;
    Cell *param = get(args, prefix - 1 - slot);
    LeanTerm base = constant(k, d->lookup.constructor, second(k, first(k, seq)));
    LeanTerm ctor = base ? lean_instantiate(k, base, d->params, levels) : 0;
    if (!ctor) return NULL;
    if (!position_head(o, ctor, param, root)) return NULL;
    uint32_t n;
    return position_number(o, get(args, prefix+1), &n) ? position_value(o, root, param, n) : NULL;
}

/* Each tail step instantiates the successor equation. At zero the head
 * equation selects a field. Other shapes use the original definition. */
static Cell *lookup(Observation *o, const LeanDecl *d, LeanTerm levels, Cell *args) {
    if (d->lookup.sequence) return lookup_default(o, d, levels, d->lookup.sequence, args);
    Cell *root = get(args, d->lookup.arity-2);
    if (!root || root->kind != DELAYED || !cons_cell(o->k, root->term, d->lookup.constructor)) return NULL;
    uint32_t n;
    if (!position_number(o, get(args, d->lookup.arity-1), &n) || root->kind != DELAYED) return NULL;
    LeanTerm item = at_position(o->k, root->term, d->lookup.constructor, n);
    if (!item) return NULL;
    Cell *v = delay(o, item, root->arg);
    Cell *result = force(o, v);
    release(o, v);
    return result;
}

static bool same_data(Observation *, Cell *, Cell *);

/* K for a homogeneous equality with an opaque proof. The two endpoints
 * must themselves compute to equal data, or inhabit one proposition.
 * The existence of a proof argument alone cannot select this branch. */
static bool diagonal(Observation *o, const LeanDecl *rec, Cell *args) {
    LeanKernel *k = o->k;
    if (k->status || rec->family != k->eq || !rec->singleton || rec->num_params != 2 ||
        rec->indices != 1 || rec->motives != 1 || rec->minors != 1 ||
        rec->rule_count != 1 || rec->rules[0].fields) return false;
    if (!o->equality) o->equality = lean_equality_installed(k);
    if (!o->equality) return false;
    Cell *type = force(o, get(args, 0));
    bool proofs = type && type->kind == PROPOSITION;
    release(o, type);
    return proofs || same_data(o, get(args, 1), get(args, 4));
}

/* Preserve actual universe levels in every suspended body across all Lean
 * versions so polymorphic lambdas, types, and recursors never alias distinct
 * universe instantiations. Monomorphic bodies short-circuit in O(1). */
static LeanTerm body_at(LeanKernel *k, const LeanDecl *d, LeanTerm levels, LeanTerm body) {
    return lean_instantiate(k, body, d->params, levels);
}

/* Replace the recursor redex with the selected admitted equation.
 * The old arguments stay live until all of their required fields have
 * been transferred to the new spine. */
static LeanTerm eliminate(Observation *o, const LeanDecl *d, LeanTerm levels, Cell **pending) {
    LeanKernel *k = o->k;
    if (!lean_recursor_computes(k, d)) return 0;
    Cell *args = *pending;
    uint32_t fixed = d->num_params + d->motives + d->minors;
    uint32_t major = fixed + d->indices;
    /* A declaration-level data guarantee suffices. Otherwise inspect
     * the level of this instance. An unresolved level leaves reduction
     * to the typed evaluator. Eq can still use the diagonal test. */
    bool demand = k->version->evaluates_proof_major ||
                  lean_data_family(k, lean_find(k, part(k, d->members, 0)));
    if (!demand) {
        LeanTerm level = lean_major_level(k, d, levels);
        demand = level && lean_level_positive(k, level);
    }
    Cell *v = demand ? force(o, get(args, major)) : NULL, *fields = NULL;
    LeanTerm code = 0;
    const LeanEquation *eq;
    if (!v) {
        if (!diagonal(o, d, args)) return 0;
        eq = d->rules;
    } else if (v->kind == HEAD) {
        eq = lean_method(d, first(k, v->term));
        /* In a nested family the container can have a different
         * parameter count. Only the final fields enter the minor. */
        uint32_t n = length(v->arg);
        if (!eq || n < eq->fields) goto done;
        fields = keep(skip(v->arg, n - eq->fields));
    } else if (v->kind == NUMBER && d->family == k->nat) {
        LeanTerm ctor = k->nat_zero;
        if (cetta_big_sign(&v->number)) {
            ctor = k->nat_succ;
            Cell *prev = number(o);
            LeanTerm b;
            if (!prev || !lean_compute_nat(k, PRED, 0, &v->number, &o->zero->number, &prev->number, &b)) {
                release(o, prev);
                goto done;
            }
            fields = cons(o, prev, NULL);
        }
        eq = lean_method(d, ctor);
    } else goto done;
    if (eq && eq->fields == length(fields)) {
        Cell *tail = keep(skip(args, major+1));
        if (fields) tail = prepend(o, fields, eq->fields, tail);
        *pending = prepend(o, args, fixed, tail);
        release(o, args);
        code = body_at(k, d, levels, eq->value);
    }
done:
    release(o, fields);
    release(o, v);
    return code;
}

/* An expression is inspected only at its head. All branches that
 * continue the loop own their scope and the pending argument spine. */
static Cell *evaluate(Observation *o, LeanTerm code, Cell *scope, Cell *args) {
    LeanKernel *k = o->k;
    Cell *v = NULL;
    while (code && !k->status) {
        if (!(++o->reductions & 63) && !lean_tick(k)) break;
        /* Small observations pay no table allocation. A miss or an
         * unavailable cache always leaves ordinary suspension usable. */
        if (o->reductions == SMALL_EVALUATION)
            o->cache = calloc(1, sizeof(*o->cache));
        Head h = head(o, code);
        switch (h.tag) {
        case L_APP:
            args = cons(o, delay(o, h.app.arg, scope), args);
            code = h.app.fn;
            continue;
        case L_LAM: {
            if (!args) {
                v = cell(o, FUNCTION, code, scope, NULL);
                scope = NULL;
                goto done;
            }
            /* The argument now becomes the innermost binding. Move the
             * spine cell itself when this call is its only owner. */
            Cell *rest = args->rest;
            if (args->refs == 1) {
                args->rest = scope;
                args->length = 1 + length(scope);
                scope = args;
            } else {
                scope = cons(o, keep(args->arg), scope);
                keep(rest);
                release(o, args);
            }
            args = rest;
            code = h.bind.body;
            continue;
        }
        case L_LET:
            scope = cons(o, delay(o, h.bind.value, scope), scope);
            code = h.bind.body;
            continue;
        case L_VAR:
            v = force(o, get(scope, h.index));
            break;
        case L_PROJ: {
            Cell *object = delay(o, h.proj.obj, scope);
            Cell *value = force(o, object);
            release(o, object);
            const LeanDecl *ctor = value && value->kind == HEAD
                ? lean_find(k, first(k, value->term)) : NULL;
            uint32_t i = h.proj.field;
            if (ctor && ctor->kind == LD_CTOR && ctor->family == first(k, code) && i < ctor->fields &&
                length(value->arg) == ctor->num_params + ctor->fields)
                v = force(o, get(value->arg, ctor->num_params+i));
            release(o, value);
            break;
        }
        case L_STRING: case L_BYTES:
            if (args) goto done;
            if (h.tag == L_STRING && k->version->has_byte_arrays && !o->requested)
                o->requested = code;
            code = lean_natural_reduce(k, code, true);
            continue;
        case L_NAT:
            if (args || !o->naturals) goto done;
            v = number(o);
            if (v && !lean_decode_nat(k, code, &v->number)) {
                release(o, v);
                v = NULL;
            }
            goto done;
        case L_CONST: {
            const LeanDecl *d = h.decl;
            if (!d) goto done;
            LeanTerm a = d->name;
            release(o, scope);
            scope = NULL;
            uint32_t n = length(args);
            if (o->naturals && a == k->nat_zero && !args) {
                v = keep(o->zero);
                goto done;
            }
            if (d->arithmetic && lean_natural_operation(k, d, n)) {
                v = calculate(o, d, args);
                goto done;
            }
            if (d->kind == LD_DEF) {
                /* A field or a higher-order parameter can return a
                 * partially applied operation. Retain its head and
                 * arguments until the call is saturated. */
                uint32_t arity = d->arithmetic ? lean_arithmetic_arity(d->arithmetic) : d->lookup.arity;
                if (n < arity) {
                    v = cell(o, HEAD, code, args, NULL);
                    args = NULL;
                    goto done;
                }
                if (d->lookup.constructor && n == d->lookup.arity) {
                    v = lookup(o, d, second(k, code), args);
                    if (v) goto done;
                }
                /* A constant whose body is a lambda takes its arguments
                 * directly. Share demanded global values within this
                 * observation, including the closed data behind aliases. */
                LeanTerm body = body_at(k, d, second(k, code), d->value);
                if (!body) goto done;
                if (args || tag(k, body) == L_LAM) {
                    code = body;
                    continue;
                }
                /* Always key demanded globals by full instantiated constant
                 * term so distinct universe levels never share a closure. */
                v = global_value(o, code, body);
                break;
            }
            if (d->kind == LD_REC && n > d->num_params+d->motives+d->minors+d->indices) {
                code = eliminate(o, d, second(k, code), &args);
                continue;
            }
            if (d->kind == LD_QUOT && (d->ordinal == 2 || d->ordinal == 3)) {
                uint32_t arity = d->ordinal == 2 ? 6 : 5;
                if (n >= arity) {
                    Cell *major = force(o, get(args, arity - 1));
                    if (major && major->kind == HEAD && first(k, major->term) == k->quot[1] &&
                        length(major->arg) == 3) {
                        Cell *fn = keep(get(args, 3));
                        Cell *val = keep(get(major->arg, 2));
                        Cell *tail = keep(skip(args, arity));
                        release(o, major);
                        release(o, args);
                        args = cons(o, val, tail);
                        if (!args) {
                            release(o, fn);
                            goto done;
                        }
                        v = force(o, fn);
                        release(o, fn);
                        break;
                    }
                    release(o, major);
                    goto done;
                }
            }
            if (d->kind == LD_FAMILY && n == d->num_params + d->indices) {
                v = cell(o, lean_level_eq(k, d->level, k->zero) ? PROPOSITION : HEAD, code, args, NULL);
                args = NULL;
                goto done;
            }
            if (d->kind != LD_CTOR && d->kind != LD_REC && d->kind != LD_QUOT) goto done;
            v = cell(o, HEAD, code, args, NULL);
            args = NULL;
            goto done;
        }
        default: goto done;
        }
        if (!v || !args) break;
        release(o, scope);
        scope = NULL;
        code = v->term;
        if (v->kind == FUNCTION) scope = keep(v->arg);
        else if (v->kind == HEAD) args = prepend(o, v->arg, length(v->arg), args);
        else code = 0;
        release(o, v);
        v = NULL;
    }
done:
    release(o, scope);
    release(o, args);
    return v;
}

/* Keep the closed computations of a declaration together. Every query
 * still supplies its own lexical environment. Release this state before
 * changing the admitted prefix, recycling terms or replaying a proof. */
static Observation *evaluation(LeanKernel *k) {
    if (k->status) return NULL;
    if (k->evaluation) return k->evaluation;
    Observation *o = calloc(1, sizeof(*o));
    if (!o || !arena_try_init(&o->heap)) {
        free(o);
        lean_fail(k, LEAN_RESOURCE, "evaluation storage");
        return NULL;
    }
    k->evaluation = o;
    o->k = k;
    o->zero = number(o);
    o->neutral = cell(o, UNKNOWN, 0, NULL, NULL);
    o->naturals = lean_literal_type(k, LEAN_NODE(k, L_NAT, small(k, 0))) != 0;
    if (!k->status) return o;
    lean_end_evaluation(k);
    return NULL;
}

static bool release_number(void *context, void *storage) {
    Observation *o = context;
    Cell *c = storage;
    if (c->kind == NUMBER) {
        cetta_big_free(&c->number);
        c->kind = UNKNOWN;
        --o->live_numbers;
    }
    return o->live_numbers != 0;
}

void lean_end_evaluation(LeanKernel *k) {
    Observation *o = k->evaluation;
    if (!o) return;
    k->evaluation = NULL;
    if (o->cache) {
        cetta_mam_place_env_free(&o->cache->index.seen);
        release(o, o->cache->index.owner);
    }
    forget_demands(o);
    free(o->cache);
    release(o, o->neutral);
    release(o, o->zero);
    for (size_t i = 0; i < o->demanded.used; ++i) release(o, o->definitions[i]);
    free(o->demanded.slots);
    free(o->mentions.slots);
    free(o->masks);
    free(o->place);
    free(o->definitions);
    /* Only cell() allocates in this arena. Suspensions can retain
     * numbers in a cycle after all external references are gone. */
    _Static_assert(_Alignof(Cell) <= CETTA_ARENA_ALIGNMENT, "Cell alignment fits the arena");
    if (o->live_numbers &&
        (!arena_visit_cells(&o->heap, sizeof(Cell), release_number, o) || o->live_numbers))
        lean_fail(k, LEAN_FAULT, "observation cell accounting");
    arena_free(&o->heap);
    free(o);
}

/* The surrounding equality fixes the type, hence the constructor's
 * universe arguments and uniform parameters. Each earlier equal field
 * fixes the type of the next. Omit only fields whose formation proof
 * gives level zero unconditionally. Closed Sort/Pi terms carry their
 * exact syntax term on UNKNOWN; open neutrals carry 0 and never match. */
static bool same_data(Observation *o, Cell *a, Cell *b);

typedef struct {
    Observation *o;
    Cell *a, *b;
    bool out;
} ObserveSameDataHop;

static void observe_same_data_hop_run(void *ctx) {
    ObserveSameDataHop *h = (ObserveSameDataHop *)ctx;
    h->out = same_data(h->o, h->a, h->b);
}

static bool same_data(Observation *o, Cell *a, Cell *b) {
    LeanKernel *k = o->k;
    if (!lean_tick(k)) return false;
    if (lean_stack_low(k)) {
        ObserveSameDataHop hop = {o, a, b, false};
        return lean_stack_hop(k, observe_same_data_hop_run, &hop) && hop.out;
    }
    const Cell *p = a, *q = b;
    while (p && p->kind == READY) p = p->arg;
    while (q && q->kind == READY) q = q->arg;
    if (p && q && p->kind == UNKNOWN && q->kind == UNKNOWN && p->term && p->term == q->term)
        return true;
    /* Own both values before either is computed further. Counting one
     * chain of successors replaces values that the other may be part of. */
    Cell *x = force(o, a), *y = x ? force(o, b) : NULL;
    if (y) x = compact(o, x);
    if (y && x) y = compact(o, y);
    bool equal = false;
    if (!x || !y || x->kind != y->kind) goto done;
    if (x->kind == NUMBER) {
        equal = cetta_big_cmp(&x->number, &y->number) == 0;
        goto done;
    }
    if (x->kind == FUNCTION) {
        if (x == y) {
            equal = true;
            goto done;
        }
        if (x->term != y->term) goto done;
        uint64_t m = mentions(o, x->term, 0);
        if (m & MANY) goto done;
        for (; m; m &= m - 1) {
            uint32_t i = (uint32_t)__builtin_ctzll(m);
            if (!same_data(o, get(x->arg, i), get(y->arg, i))) goto done;
        }
        equal = true;
        goto done;
    }
    if ((x->kind != HEAD && x->kind != PROPOSITION) || first(k, x->term) != first(k, y->term)) goto done;
    const LeanDecl *head_decl = lean_find(k, first(k, x->term));
    if (!head_decl || length(x->arg) != length(y->arg)) goto done;
    if (head_decl->kind == LD_CTOR) {
        if (length(x->arg) != head_decl->num_params + head_decl->fields ||
            !lean_data_family(k, lean_find(k, head_decl->family))) goto done;
        if (width(k, head_decl->field_levels) != head_decl->fields) {
            if (k->wave_worker && head_decl->fields && !head_decl->field_levels) {
                k->wave_field_level_miss = true;
                lean_fail(k, LEAN_REFUSE, "wave field_levels unavailable");
            }
            goto done;
        }
        Cell *l = skip(x->arg, head_decl->num_params), *r = skip(y->arg, head_decl->num_params);
        for (uint32_t i = 0; i < head_decl->fields; ++i, l = l->rest, r = r->rest) {
            if (part(k, head_decl->field_levels, i) != k->zero && !same_data(o, l->arg, r->arg))
                goto done;
        }
        equal = true;
    } else if (head_decl->kind == LD_QUOT && head_decl->ordinal == 1) {
        if (length(x->arg) != 3) goto done;
        equal = same_data(o, get(x->arg, 2), get(y->arg, 2));
    } else if (head_decl->kind == LD_QUOT && head_decl->ordinal == 0) {
        if (length(x->arg) != 2 || second(k, x->term) != second(k, y->term)) goto done;
        equal = same_data(o, get(x->arg, 0), get(y->arg, 0)) &&
                same_data(o, get(x->arg, 1), get(y->arg, 1));
    } else if (head_decl->kind == LD_FAMILY) {
        if (second(k, x->term) != second(k, y->term) ||
            length(x->arg) != head_decl->num_params + head_decl->indices) goto done;
        for (Cell *l = x->arg, *r = y->arg; l; l = l->rest, r = r->rest) {
            if (!same_data(o, l->arg, r->arg)) goto done;
        }
        equal = true;
    }
done:
    release(o, x);
    release(o, y);
    return equal;
}

/* A demand for a number may supply an expected literal. In that case
 * compare it in place instead of encoding another copy. */
static LeanTerm observe(LeanKernel *k, LeanTerm ctx, LeanTerm expr, bool numeric, LeanTerm literal) {
    Observation *o = evaluation(k);
    if (!o || o->observing) return 0;
    o->observing = true;
    o->requested = 0;
    Cell *scope = NULL;
    /* Install local definitions in dependency order. A bound variable
     * has no value and may occur only in an undemanded position. */
    for (LeanTerm g = ctx; g && g != k->nil && !k->status; g = first(k, g)) {
        Cell *slot = third(k, g) ? cell(o, DELAYED, third(k, g), NULL, NULL)
                                 : keep(o->neutral);
        scope = cons(o, slot, scope);
    }
    Cell *ordered = NULL;
    while (scope && !k->status) {
        Cell *slot = scope->arg;
        if (slot->kind == DELAYED) slot->arg = keep(ordered);
        ordered = cons(o, keep(slot), ordered);
        Cell *tail = keep(scope->rest);
        release(o, scope);
        scope = tail;
    }
    release(o, scope);
    o->closed = ctx == k->nil && !k->checking_equations && lean_is_closed(k, expr);
    Cell *v = evaluate(o, expr, ordered, NULL);
    if (numeric) v = compact(o, v);
    LeanTerm answer = 0;
    if (v && numeric && v->kind == NUMBER && !literal) {
        answer = lean_encode_nat(k, &v->number);
    } else if (v && literal && v->kind == NUMBER) {
        CettaBigInteger target;
        cetta_big_init(&target);
        if (lean_decode_nat(k, literal, &target))
            answer = cetta_big_cmp(&v->number, &target) ? lean_encode_nat(k, &v->number) : literal;
        cetta_big_free(&target);
    } else if (v && !numeric && v->kind == HEAD && !v->arg &&
               (v->term == mono(k, k->yes) || v->term == mono(k, k->no))) answer = v->term;
    release(o, v);
    o->observing = o->closed = false;
    if (answer) o->requested = 0;
    if (!k->status) return answer;
    /* The values under computation when the search stopped stay unknown. */
    lean_end_evaluation(k);
    return 0;
}

bool lean_observe(LeanKernel *k, LeanTerm ctx, LeanTerm expr, LeanTerm expected) {
    bool literal = tag(k, expected) == L_NAT;
    k->observed = 0;
    lean_take_observation_request(k);
    if (!expected || (!literal && expected != mono(k, k->yes) && expected != mono(k, k->no)))
        return false;
    k->observed = observe(k, ctx, expr, literal, literal ? expected : 0);
    return k->observed == expected;
}

LeanTerm lean_observed_number(LeanKernel *k, LeanTerm ctx, LeanTerm expr) {
    return observe(k, ctx, expr, true, 0);
}

bool lean_decides_bool(LeanKernel *k, LeanTerm ctx, LeanTerm expr) {
    return observe(k, ctx, expr, false, 0) != 0;
}
