/* Typing by evaluation.
 *
 * The terms of the input are read where they stand, with a row of values for
 * their loose indices and a map for their universe parameters. They are never
 * written out. A term evaluates to a value: a sort, a literal, a variable, a call
 * of a constant, of a variable or of a pending field, or a function or product
 * that keeps its text together with the values at its loose indices. Each value
 * is stored once, so one number means one value, and what is found out about a
 * value (its weak head normal form, its type) stays with it.
 *
 * A proof does not matter to a comparison. Where a constant takes a proof, two
 * calls that differ there alone are one value.
 *
 * This engine only accepts. What it cannot settle within its allowance is left to
 * the search that records evidence, and that search alone refuses. */
#include "lean_kernel.h"
#include "lean_operations.h"
#include "big_integer.h"
#include <stdlib.h>
#include <string.h>

typedef uint32_t Value;

typedef enum {
    V_NONE,
    V_SORT,      /* a: the level */
    V_LITERAL,   /* a: the literal, a string or bytes */
    V_NUMBER,    /* a, b: the natural number, or c: its place among the long ones and a, b: its remainder */
    V_VARIABLE,  /* a: its type, b: how many of this type were in scope before it */
    V_CONSTANT,  /* a: the declaration, b: its levels, c: the map from its parameters to them */
    V_FIELD,     /* a: the record, b: which field, c: the family */
    V_CALL,      /* a: a variable, constant or field, and the arguments */
    V_LAMBDA,    /* a: the text, b: the map, and the values at its loose indices, lowest first */
    V_PRODUCT,   /* the same; if the text is a function, then its type */
    V_LATER      /* a term that is not evaluated yet, in the same form */
} ValueKind;

enum {
    VF_OPEN = 1,       /* a variable may occur in it */
    VF_CHECKED = 2,    /* a term that was found to be well typed, with its type */
    VF_CORE = 4,       /* its head does not move by STEP_CORE */
    VF_FIELDS = 8,     /* nor by STEP_FIELDS */
    VF_PROOF_ASKED = 16, VF_PROOF = 32,   /* does this recursor eliminate a proof? */
    VF_EVIDENCE = 64,  /* a term that is a proof: it is evaluated only when it must be */
    VF_COMPUTED = 128  /* its head was found by computing with numbers */
};

/* How far a head is moved: without opening any definition; with definitions for
 * the record that a pending field waits for; or with all of them. */
typedef enum { STEP_CORE, STEP_FIELDS, STEP_ALL } Reach;

typedef struct {
    uint8_t kind, flags;
    uint32_t a, b;
    uint32_t count, at;   /* the items; without items AT is the third part */
    uint32_t hash;
    Value head, type;     /* what is known about it, or 0 */
} ValueNode;

/* A part of a term: another term, or the index of a variable with this bit. */
typedef uint32_t Ref;
#define REF_INDEX (UINT32_C(1) << 31)

/* A term laid out flat, once: a call with its head and all its arguments, or all
 * binders of a function or a product in a row. */
typedef struct {
    LeanTerm term;
    uint8_t op;
    uint8_t levels;      /* it mentions universe parameters */
    uint16_t count;      /* how many arguments or binders */
    uint16_t parts;      /* how many parts stand in REF */
    uint16_t wide;       /* how many indices occur, listed after them, if some are not below 64 */
    uint32_t decl;       /* 1 + the constant, or the one at the head; the number of a field */
    uint32_t loose;
    uint64_t live;       /* the indices that occur, else */
    uint64_t mark;       /* the arguments that are proofs; the binders that are read further on */
    uint64_t implied;    /* the arguments that need no comparison: proofs, and types that a later argument has */
    uint32_t a;          /* the level of a sort, the family of a field, the head of a call */
    Ref body;            /* what stands below the binders; the record; the levels of the constant */
    Value value;         /* its value if that depends on nothing; for a call, that of the constant at its head */
    uint32_t age;        /* ... at this age of the values */
    Ref ref[];           /* arguments; or domains, and then what follows each binder; or type and value */
} Flat;
typedef struct { LeanTerm term; uint32_t at; } FlatSlot;

/* Where a term stands: the values at its loose indices, with the one for index 0
 * at LAST and the others before it, and the map for its levels. */
typedef struct { const Value *last; uint32_t n; LeanTerm map; } Scope;

/* Two sides that have to agree. A side is a value, or a part of a term at a place
 * below some binders: the number of the place, the binders and the part. */
typedef struct { uint64_t x, y; } Side;

/* A natural number of more than 63 bits. */
typedef struct { CettaBigInteger x; uint64_t print; Value value; uint32_t next; } LongNumber;

typedef struct { LeanTerm term, map; uint32_t out; } ValueRow;
typedef struct { Value a, b; uint32_t answer; } ValuePair;

enum {
    VALUE_ROWS = 1 << 14, VALUE_SPELLED = 1 << 8, VALUE_PAIRS = 1 << 16, VALUE_SCOPE = 1 << 20, VALUE_BOUND = 1 << 16,
    VALUE_ARGS = 1024, VALUE_ROW = 1024, VALUE_BINDERS = 32, VALUE_WALK = 64,
    VALUE_SIDES = 1 << 13, VALUE_PLACES = 1 << 10, VALUE_CELLS = 1 << 15,
    VALUE_NODES = 1 << 22, VALUE_ITEMS = 1 << 24, VALUE_KEEP = 1 << 20,
    FLAT_BITS = 16, FLAT_ROOM = 1 << 22, FLAT_KEEP = 1 << 21, LONG_SLOTS = 1 << 12
};

struct LeanValues {
    LeanKernel *k;
    const TcTerms *terms;
    ValueNode *node;
    uint32_t *item;
    uint64_t *slot;
    uint32_t count, items, slots;
    uint32_t top, bounds, age;
    uint64_t collection;
    bool stop, renumbered;
    uint32_t places, cells;
    LongNumber *number;         /* the long numbers, from 1 on */
    uint32_t numbers, number_room, number_slot[LONG_SLOTS];
    /* Flat terms: the ones of the library, whose numbers stay, and the ones that go with a wave. */
    uint32_t base, flat_used[2];
    uint64_t *flat_room[2];
    FlatSlot flats[2][1 << FLAT_BITS];
    ValueRow level[VALUE_ROWS], constant[VALUE_ROWS], spelled[VALUE_SPELLED];
    ValuePair pair[VALUE_PAIRS];
    Value scope[VALUE_SCOPE];   /* rows of values for loose indices, and other values in use */
    Value bound[VALUE_BOUND];   /* the variables under which the engine stands */
    Side side[VALUE_SIDES];     /* what two terms still have to agree on */
    Scope place[VALUE_PLACES];  /* where they stand, from 1 on */
    Value cell[VALUE_CELLS];
};
typedef struct LeanValues E;

static Value eval(E *e, Ref r, const Value *last, LeanTerm map);
static Value apply(E *e, Value f, const Value *x, uint32_t count);
static Value force(E *e, Value v);
static Value whnf(E *e, Value v);
static Value type_of(E *e, Value v);
static bool conv(E *e, Value a, Value b);
static Value infer(E *e, Ref r, const Scope *s, bool checked, Value *self);
static bool check(E *e, Ref r, const Scope *s, Ref want, const Value *row, LeanTerm at, Value *self);

static Value give_up(E *e) { e->stop = true; return 0; }

/* Room for N values on top of the stack. Who takes it gives it back by TOP. */
static inline Value *room(E *e, uint32_t n) {
    if (__builtin_expect((uint64_t)e->top + n > VALUE_SCOPE, 0)) {
        give_up(e);
        return NULL;
    }
    Value *at = e->scope + e->top;
    e->top += n;
    return at;
}

static inline bool work(E *e) {
    if (e->stop) return false;
    if (!lean_tick(e->k) || lean_stack_low(e->k)) { e->stop = true; return false; }
    return true;
}

/* ---- the store ---------------------------------------------------------- */

static inline ValueNode *N(E *e, Value v) { return e->node + v; }
static inline Value item(const E *e, const ValueNode *n, uint32_t i) { return e->item[n->at + i]; }

static bool more_slots(E *e) {
    uint32_t slots = e->slots ? e->slots * 2 : 1 << 12;
    uint64_t *slot = calloc(slots, sizeof *slot);
    if (!slot) return false;
    for (uint32_t i = 1; i < e->count; ++i) {
        uint32_t at = e->node[i].hash & (slots - 1);
        while (slot[at]) at = (at + 1) & (slots - 1);
        slot[at] = (uint64_t)e->node[i].hash << 32 | i;
    }
    free(e->slot);
    e->slot = slot;
    e->slots = slots;
    return true;
}

static inline uint64_t stir(uint64_t h, uint32_t x) {
    return (h ^ x) * UINT64_C(0x9e3779b97f4a7c15) + (h >> 29);
}

static inline bool skipped(uint64_t skip, uint32_t i) { return i < 64 && (skip >> i & 1); }

static Value made(E *e, ValueKind kind, uint32_t a, uint32_t b, uint32_t c, const uint32_t *x, uint32_t count,
                  uint32_t hash, uint32_t at) {
    if (e->count == VALUE_NODES || e->items + count > VALUE_ITEMS) return give_up(e);
    Value v = e->count++;
    uint8_t flags = kind == V_VARIABLE ? VF_OPEN : kind == V_FIELD || kind == V_CALL ? e->node[a].flags & VF_OPEN : 0;
    uint32_t *y = e->item + e->items;
    if (kind == V_LATER) for (uint32_t i = 0; i < count; ++i) y[i] = x[i];
    else for (uint32_t i = 0; i < count; ++i) flags |= e->node[y[i] = x[i]].flags & VF_OPEN;
    e->node[v] = (ValueNode){.kind = kind, .flags = flags, .a = a, .b = b, .count = count,
                             .at = count ? e->items : c, .hash = hash};
    e->items += count;
    e->slot[at] = (uint64_t)hash << 32 | v;
    if (__builtin_expect(e->count * 2 > e->slots, 0) && !more_slots(e)) return give_up(e);
    return v;
}

/* The value with these parts. The items at the places in SKIP are proofs: they
 * do not count, and the ones that came first stay. With SEEK a value that does
 * not exist yet is not made. */
static inline __attribute__((always_inline)) Value make(E *e, ValueKind kind, uint32_t a, uint32_t b, uint32_t c,
                                                        const uint32_t *x, uint32_t count, uint64_t skip, bool seek) {
    uint64_t h = stir(stir((uint64_t)a << 32 | b, (uint32_t)kind << 24 | count), count ? 0 : c);
    for (uint32_t i = 0; i < count; ++i) if (!skipped(skip, i)) h = stir(h, x[i]);
    uint32_t hash = (uint32_t)(h >> 32), at = hash & (e->slots - 1);
    for (uint64_t s; (s = e->slot[at]); at = (at + 1) & (e->slots - 1)) {
        if ((uint32_t)(s >> 32) != hash) continue;
        const ValueNode *n = e->node + (uint32_t)s;
        if (n->a != a || n->b != b || n->kind != kind || n->count != count) continue;
        if (!count) {
            if (n->at == c) return (Value)s;
            continue;
        }
        const uint32_t *y = e->item + n->at;
        uint32_t i = 0;
        while (i < count && (x[i] == y[i] || skipped(skip, i))) ++i;
        if (i == count) return (Value)s;
    }
    return seek ? 0 : made(e, kind, a, b, c, x, count, hash, at);
}

static Value make_plain(E *e, ValueKind kind, uint32_t a, uint32_t b, const uint32_t *x, uint32_t count) {
    return make(e, kind, a, b, 0, x, count, 0, false);
}
static Value make_atom(E *e, ValueKind kind, uint32_t a, uint32_t b, uint32_t c) {
    return make(e, kind, a, b, c, NULL, 0, 0, false);
}
static Value make_call(E *e, Value f, const Value *x, uint32_t count, uint64_t skip, bool seek) {
    return make(e, V_CALL, f, 0, 0, x, count, skip, seek);
}

/* ---- numbers ------------------------------------------------------------ */

static Value small_number(E *e, uint64_t n) { return make_atom(e, V_NUMBER, (uint32_t)n, (uint32_t)(n >> 32), 0); }

/* The value of a natural number, which is given away. */
static Value number_value(E *e, CettaBigInteger *x) {
    int64_t n;
    if (cetta_big_fits_i64(x, &n)) {
        cetta_big_free(x);
        return small_number(e, (uint64_t)n);
    }
    uint64_t print = cetta_big_mod_u64(x, UINT64_C(9223372036854775783));
    uint32_t *slot = e->number_slot + (print & (LONG_SLOTS - 1));
    for (uint32_t i = *slot; i; i = e->number[i].next)
        if (e->number[i].print == print && !cetta_big_cmp(&e->number[i].x, x)) {
            cetta_big_free(x);
            return e->number[i].value;
        }
    if (e->numbers + 1 >= e->number_room) {
        uint32_t room = e->number_room ? 2 * e->number_room : 64;
        LongNumber *more = realloc(e->number, room * sizeof *more);
        if (!more) { cetta_big_free(x); return give_up(e); }
        e->number = more;
        e->number_room = room;
    }
    uint32_t i = ++e->numbers;
    e->number[i] = (LongNumber){.x = *x, .print = print, .next = *slot};
    *slot = i;
    return e->number[i].value = make_atom(e, V_NUMBER, (uint32_t)print, (uint32_t)(print >> 32), i);
}

/* The number that a value is. ROOM serves a short one. */
static const CettaBigInteger *number_in(E *e, Value v, CettaBigInteger *room) {
    const ValueNode *n = N(e, v);
    if (n->at) return &e->number[n->at].x;
    return cetta_big_set_i64(room, (int64_t)((uint64_t)n->b << 32 | n->a)) ? room : NULL;
}

static bool is_zero(E *e, Value v) {
    const ValueNode *n = N(e, v);
    return n->kind == V_NUMBER && !n->a && !n->b && !n->at;
}

static void drop_numbers(E *e) {
    for (uint32_t i = 1; i <= e->numbers; ++i) cetta_big_free(&e->number[i].x);
    e->numbers = 0;
    memset(e->number_slot, 0, sizeof e->number_slot);
}

/* ---- flat terms --------------------------------------------------------- */

static inline uint64_t proofs_of(const LeanDecl *d) { return d->kind == LD_REC || d->kind == LD_QUOT ? 0 : d->prop_args; }

static const Flat *flatten(E *e, LeanTerm t, FlatSlot *slot);

static inline __attribute__((always_inline)) const Flat *flat(E *e, LeanTerm t) {
    const bool own = t >= e->base;
    FlatSlot *s = e->flats[own] + (t * UINT32_C(0x9e3779b1) >> (32 - FLAT_BITS));
    return s->term == t ? (const Flat *)(e->flat_room[own] + s->at) : flatten(e, t, s);
}
/* The value that a flat term keeps. */
static inline Value kept(const E *e, const Flat *f) { return f->age == e->age ? f->value : 0; }
static inline Value keep(const E *e, const Flat *f, Value v) {
    ((Flat *)f)->value = v;
    ((Flat *)f)->age = e->age;
    return v;
}

static inline LeanTag op_of(const E *e, LeanTerm t) {
    return (LeanTag)tc_expression_label(tc_node_fast(e->terms, t)->value);
}

/* The parts of a term as it is stored: function and argument, name and levels, or
 * domain and the binding of the body. */
typedef struct { uint32_t op; LeanTerm a, b; } Code;
static inline __attribute__((always_inline)) Code code_at(const E *e, LeanTerm t) {
    const TcNode *n = tc_node_fast(e->terms, t);
    if (__builtin_expect(n->head & TC_INLINE_FLAG, 1))
        return (Code){tc_expression_label(n->value), n->start & ~TC_INLINE_HEAD_SYM, n->head & ~TC_INLINE_FLAG};
    return (Code){tc_expression_label(n->value), part(e->k, t, 1), part(e->k, t, 2)};
}

static inline Ref ref_of(const E *e, LeanTerm t) {
    const TcNode *n = tc_node_fast(e->terms, t);
    if (tc_expression_label(n->value) != L_VAR) return t;
    return REF_INDEX | ((n->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN
                        ? n->loose - 1 : index_of(e->k, first(e->k, t)));
}

/* The indices that occur in a flat term, one after the other. */
typedef struct { uint64_t mask; const Ref *at, *end; } Lives;
static inline __attribute__((always_inline)) Lives lives_of(const Flat *f) {
    const Ref *at = f->ref + f->parts;
    return (Lives){f->live, at, at + f->wide};
}
static inline __attribute__((always_inline)) bool next_live(Lives *l, uint32_t *i) {
    if (l->mask) {
        *i = (uint32_t)__builtin_ctzll(l->mask);
        l->mask &= l->mask - 1;
        return true;
    }
    if (l->at == l->end) return false;
    *i = *l->at++;
    return true;
}
#define EACH_LIVE(f, i) for (Lives lives_ = lives_of(f); next_live(&lives_, &i);)

/* A set of indices below VALUE_ROW. */
typedef struct { uint64_t w[VALUE_ROW / 64]; } Set;

static void join(Set *to, const Set *from, uint32_t under) {
    for (uint32_t i = under / 64, j = 0, d = under % 64; i < VALUE_ROW / 64; ++i, ++j) {
        to->w[j] |= from->w[i] >> d;
        if (d && i + 1 < VALUE_ROW / 64) to->w[j] |= from->w[i + 1] << (64 - d);
    }
}

/* The indices that occur in a part. */
static bool live_in(E *e, Ref r, Set *out) {
    *out = (Set){{0}};
    if (r & REF_INDEX) {
        r &= ~REF_INDEX;
        if (r >= VALUE_ROW) return false;
        out->w[r / 64] = UINT64_C(1) << r % 64;
        return true;
    }
    const TcNode *n = tc_node_fast(e->terms, r);
    if ((n->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) != TC_INFO_KNOWN || n->loose > VALUE_ROW) return false;
    if (!n->loose) return true;
    if (n->loose <= 32 && (n->binder_flags & TC_INFO_EDIT_MASK)) {
        out->w[0] = n->hash;
        return true;
    }
    const Flat *f = flat(e, r);
    if (f->op == L_NONE) return false;
    uint32_t i;
    EACH_LIVE(f, i) out->w[i / 64] |= UINT64_C(1) << i % 64;
    return true;
}

static const Flat unreadable = {.op = L_NONE};

/* Which of N arguments of a constant need no comparison? The proofs, and a type
 * that a later argument has: if two terms are equal, so are their types. */
static uint64_t implied_by(E *e, const LeanDecl *d, uint32_t n) {
    const Flat *type = flat(e, d->type);
    uint64_t out = proofs_of(d);
    if (type->op == L_PI)
        for (uint32_t i = 1; i < n && i < type->count; ++i) {
            uint32_t j = type->ref[i] & ~REF_INDEX;
            if ((type->ref[i] & REF_INDEX) && j < i && !(d->prop_args >> i & 1)) out |= UINT64_C(1) << (i - 1 - j);
        }
    return out;
}

static const Flat *flatten(E *e, LeanTerm t, FlatSlot *slot) {
    LeanKernel *k = e->k;
    const TcNode *node = tc_node_fast(e->terms, t);
    const uint32_t top = e->top;
    Ref *part_of = room(e, VALUE_ARGS + VALUE_ROW), *list = part_of + VALUE_ARGS;
    if (!part_of) return &unreadable;
    Flat f = {.term = t, .op = (uint8_t)op_of(e, t), .loose = node->loose,
              .levels = (node->binding & TC_NODE_PARAM_MASK) != 0};
    uint32_t parts = 0;
    uint64_t mark = 0, implied = 0, all;
    Set live = {{0}}, one;
    bool known = node->loose <= 32 && (node->binder_flags & TC_INFO_EDIT_MASK);
    if ((node->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) != TC_INFO_KNOWN || node->loose > VALUE_ROW) goto unread;
    switch (f.op) {
    case L_CONST: case L_APP: {
        LeanTerm h = t;
        uint32_t n = 0;
        Code c = code_at(e, h);
        for (; c.op == L_APP; c = code_at(e, h = c.a)) {
            if (n == VALUE_ARGS) goto unread;
            part_of[n++] = ref_of(e, c.b);
        }
        for (uint32_t i = 0; i < n / 2; ++i) {
            Ref r = part_of[i];
            part_of[i] = part_of[n - 1 - i];
            part_of[n - 1 - i] = r;
        }
        parts = f.count = (uint16_t)n;
        f.a = ref_of(e, h);
        if (c.op == L_CONST) {
            const LeanDecl *d = lean_find(k, c.a);
            f.body = c.b;
            if (!d || width(k, f.body) != width(k, d->params)) goto unread;
            f.decl = 1 + (uint32_t)(d - k->decls);
            all = n >= 64 ? UINT64_MAX : (UINT64_C(1) << n) - 1;
            mark = proofs_of(d) & all;
            implied = implied_by(e, d, n) & all;
        } else if (!known) { if (!live_in(e, f.a, &one)) goto unread; join(&live, &one, 0); }
        if (!known) for (uint32_t i = 0; i < n; ++i) { if (!live_in(e, part_of[i], &one)) goto unread; join(&live, &one, 0); }
        break;
    }
    case L_LAM: case L_PI: {
        uint32_t n = 0;
        LeanTerm b = t;
        for (Code c; n < VALUE_BINDERS && (c = code_at(e, b)).op == f.op; ++n) {
            part_of[n] = ref_of(e, c.a);
            b = code_at(e, c.b).a;
            part_of[VALUE_BINDERS + n] = ref_of(e, b);
        }
        f.body = ref_of(e, b);
        /* From the inside: what follows a binder reads it if index 0 occurs there. */
        bool sure = live_in(e, f.body, &live);
        for (uint32_t i = n; i--;) {
            if (!sure || (live.w[0] & 1)) mark |= UINT64_C(1) << i;
            sure = sure && live_in(e, part_of[i], &one);
            if (sure) { join(&one, &live, 1); live = one; }
        }
        if (!sure && !known) goto unread;
        memmove(part_of + n, part_of + VALUE_BINDERS, n * sizeof *part_of);
        f.count = (uint16_t)n;
        parts = 2 * n;
        break;
    }
    case L_LET:
        part_of[0] = ref_of(e, first(k, t));
        part_of[1] = ref_of(e, second(k, t));
        f.body = ref_of(e, body_of(k, t));
        f.count = (uint16_t)(parts = 2);
        if (!known) {
            for (uint32_t i = 0; i < 2; ++i) { if (!live_in(e, part_of[i], &one)) goto unread; join(&live, &one, 0); }
            if (!live_in(e, f.body, &one)) goto unread;
            join(&live, &one, 1);
        }
        break;
    case L_PROJ:
        f.a = first(k, t);
        f.decl = index_of(k, second(k, t));
        f.body = ref_of(e, third(k, t));
        if (!known) { if (!live_in(e, f.body, &one)) goto unread; join(&live, &one, 0); }
        break;
    case L_SORT: f.a = first(k, t); break;
    case L_NAT: case L_STRING: case L_BYTES: break;
    default: goto unread;
    }
    f.live = known ? node->loose ? node->hash : 0 : live.w[0];
    if (f.loose > 64) {
        f.live = 0;
        for (uint32_t i = 0; i < f.loose; ++i) if (live.w[i / 64] >> i % 64 & 1) list[f.wide++] = i;
    }
    f.mark = mark;
    f.implied = implied;
    f.parts = (uint16_t)parts;
    uint32_t size = (uint32_t)((sizeof f + (parts + f.wide) * sizeof(Ref) + 7) / 8);
    const bool own = t >= e->base;
    if (e->flat_used[own] + size > FLAT_ROOM) goto unread;
    Flat *out = (Flat *)(e->flat_room[own] + e->flat_used[own]);
    *out = f;
    memcpy(out->ref, part_of, parts * sizeof(Ref));
    memcpy(out->ref + parts, list, f.wide * sizeof(Ref));
    *slot = (FlatSlot){t, e->flat_used[own]};
    e->flat_used[own] += size;
    e->top = top;
    return out;
unread:
    e->top = top;
    give_up(e);
    return &unreadable;
}

/* ---- constants and levels ----------------------------------------------- */

static inline uint32_t row_of(LeanTerm t, LeanTerm map) {
    return (uint32_t)(((uint64_t)map << 32 | t) * UINT64_C(0x9e3779b97f4a7c15) >> 40) & (VALUE_ROWS - 1);
}

static __attribute__((noinline)) LeanTerm level_in(E *e, LeanTerm t, LeanTerm map) {
    LeanKernel *k = e->k;
    ValueRow *r = e->level + row_of(t, map);
    LeanTerm out = lean_instantiate(k, t, part(k, map, 0), part(k, map, 1));
    if (!out) return give_up(e);
    *r = (ValueRow){t, map, out};
    return out;
}
static inline __attribute__((always_inline)) LeanTerm level_at(E *e, LeanTerm t, LeanTerm map) {
    if (!map || !tc_node_param_mask_fast(e->terms, t)) return t;
    const ValueRow *r = e->level + row_of(t, map);
    return r->term == t && r->map == map ? r->out : level_in(e, t, map);
}

static inline const LeanDecl *decl_of(E *e, Value constant) { return e->k->decls + N(e, constant)->a; }

static Value constant_value(E *e, const LeanDecl *d, LeanTerm levels) {
    LeanKernel *k = e->k;
    LeanTerm map = d->params == k->nil ? 0 : LEAN_TUPLE(k, d->params, levels);
    return make_atom(e, V_CONSTANT, (uint32_t)(d - k->decls), levels, map);
}

/* The constant that a term is, or the one at the head of a call. */
static Value constant_in(E *e, const Flat *f, LeanTerm map) {
    if (!f->decl) return give_up(e);
    const LeanDecl *d = e->k->decls + f->decl - 1;
    if (!tc_node_param_mask_fast(e->terms, f->body)) return keep(e, f, constant_value(e, d, f->body));
    LeanTerm t = f->op == L_APP ? f->a : f->term;
    ValueRow *r = e->constant + row_of(t, map);
    if (r->term == t && r->map == map) return r->out;
    LeanTerm levels = level_at(e, f->body, map);
    Value out = levels ? constant_value(e, d, levels) : 0;
    if (out) *r = (ValueRow){t, map, out};
    return out;
}
static inline Value constant_at(E *e, const Flat *f, LeanTerm map) {
    Value v = kept(e, f);
    return v ? v : constant_in(e, f, map);
}

/* ---- terms with their values -------------------------------------------- */

/* A term that waits is evaluated when its value is asked for. A proof stays. */
static inline Value settled(E *e, Value v) {
    const ValueNode *n = N(e, v);
    return n->kind != V_LATER || (n->flags & VF_EVIDENCE) ? v : n->head ? n->head : force(e, v);
}

/* The term as it stands with its values. They are evaluated if SETTLE, so that
 * equal closures are one more often. */
static __attribute__((noinline)) bool settle_all(E *e, const Flat *f, const Value *last) {
    uint32_t i;
    EACH_LIVE(f, i) if (!*(last - i) || !settled(e, *(last - i))) return false;
    return true;
}

static inline __attribute__((always_inline)) Value closure(E *e, ValueKind kind, const Flat *f, const Value *last,
                                                          LeanTerm map, bool settle) {
    if (__builtin_expect(e->items + f->loose > VALUE_ITEMS, 0)) return give_up(e);
    /* They are written where they stay if the closure is new. */
    Value *live;
    uint32_t n, i;
again:
    live = e->item + e->items;
    n = 0;
    EACH_LIVE(f, i) {
        Value x = *(last - i);
        if (settle) {
            const ValueNode *v = N(e, x);
            if (v->kind == V_LATER && !(v->flags & VF_EVIDENCE) && !(x = v->head)) {
                if (settle_all(e, f, last)) goto again;
                return 0;
            }
        }
        if (!x) return give_up(e);
        live[n++] = x;
    }
    return make_plain(e, kind, f->term, f->levels ? map : 0, live, n);
}

/* The values of a closure, each at its index. The row has as many places as the
 * text has loose indices. */
static void spread(E *e, const ValueNode *x, const Flat *f, Value *row) {
    const Value *from = e->item + x->at;
    uint32_t i;
    if (f->loose != x->count) memset(row, 0, f->loose * sizeof *row);
    EACH_LIVE(f, i) row[f->loose - 1 - i] = *from++;
}

/* The term as it stands, unless it is at once a value. */
static Value later(E *e, Ref r, const Value *last, LeanTerm map) {
    if (r & REF_INDEX) {
        Value x = *(last - (r & ~REF_INDEX));
        return x ? x : give_up(e);
    }
    const Flat *f = flat(e, r);
    switch (f->op) {
    case L_CONST: case L_SORT: case L_NAT: case L_STRING: case L_BYTES: return eval(e, r, last, map);
    case L_NONE: return 0;
    default: return closure(e, V_LATER, f, last, map, false);
    }
}

static Value evidence(E *e, Ref r, const Value *last, LeanTerm map) {
    Value x = later(e, r, last, map);
    if (x && N(e, x)->kind == V_LATER) N(e, x)->flags |= VF_EVIDENCE;
    return x;
}

/* ---- evaluation --------------------------------------------------------- */

static Value call(E *e, Value f, const Value *x, uint32_t count) {
    if (!count) return f;
    return make_call(e, f, x, count, N(e, f)->kind == V_CONSTANT ? proofs_of(decl_of(e, f)) : 0, false);
}

/* The text of a function at arguments: as many of its binders as there are
 * arguments are opened together. The row has room for them. */
static Value enter(E *e, Ref t, Value *row, uint32_t n, const Value *x, uint32_t count, LeanTerm map) {
    uint32_t used = 0;
    while (used < count && !(t & REF_INDEX)) {
        const Flat *f = flat(e, t);
        if (f->op != L_LAM) break;
        uint32_t m = count - used < f->count ? count - used : f->count;
        memcpy(row + n, x + used, m * sizeof *x);
        n += m;
        used += m;
        t = f->ref[f->count + m - 1];
    }
    Value f = eval(e, t, row + n - 1, map);
    return !f || used == count ? f : apply(e, f, x + used, count - used);
}

/* The value of a term that waits. */
static Value force(E *e, Value v) {
    ValueNode n = *N(e, v);
    if (n.head) return n.head;
    if (!work(e)) return 0;
    const Flat *f = flat(e, n.a);
    const uint32_t top = e->top;
    Value *row = room(e, f->loose);
    if (!row) return 0;
    spread(e, &n, f, row);
    Value out = eval(e, n.a, row + f->loose - 1, n.b);
    e->top = top;
    if (out) N(e, v)->head = out;
    return out;
}

static Value apply(E *e, Value f, const Value *x, uint32_t count) {
    if (!count) return f;
    if (!work(e)) return 0;
    ValueNode n = *N(e, f);
    const uint32_t top = e->top;
    switch (n.kind) {
    case V_LATER: return (f = force(e, f)) ? apply(e, f, x, count) : 0;
    case V_LAMBDA: {
        const Flat *g = flat(e, n.a);
        Value *row = room(e, g->loose + count);
        if (!row) return 0;
        spread(e, &n, g, row);
        f = enter(e, n.a, row, g->loose, x, count, n.b);
        break;
    }
    case V_CALL: {
        Value *all = room(e, n.count + count);
        if (!all) return 0;
        memcpy(all, e->item + n.at, n.count * sizeof *all);
        memcpy(all + n.count, x, count * sizeof *all);
        f = call(e, n.a, all, n.count + count);
        break;
    }
    case V_CONSTANT: case V_VARIABLE: case V_FIELD: return call(e, f, x, count);
    default: return give_up(e);
    }
    e->top = top;
    return f;
}

/* The constant at the head of a value. */
static inline Value constant_head(E *e, Value v) {
    const ValueNode *n = N(e, v);
    if (n->kind == V_CALL) { v = n->a; n = N(e, v); }
    return n->kind == V_CONSTANT ? v : 0;
}

static inline const LeanDecl *head_decl(E *e, Value v) {
    Value c = constant_head(e, v);
    return c ? decl_of(e, c) : NULL;
}

/* A field of a record that shows its constructor, or 0. */
static Value shown_field(E *e, LeanTerm family, uint32_t i, Value record) {
    const LeanDecl *d = head_decl(e, record);
    if (!d || d->kind != LD_CTOR || d->family != family || i >= d->fields) return 0;
    const ValueNode *n = N(e, record);
    if (n->kind != V_CALL || n->count != d->num_params + d->fields) return 0;
    return item(e, n, d->num_params + i);
}

static Value field(E *e, LeanTerm family, uint32_t i, Value record) {
    Value shown = shown_field(e, family, i, record);
    return shown ? shown : make_atom(e, V_FIELD, record, i, family);
}

static Value eval_call(E *e, const Flat *f, const Value *last, LeanTerm map) {
    const uint32_t count = f->count, top = e->top;
    Value *x = room(e, count), h = 0, out = 0;
    if (!x) return 0;
    if (f->decl) h = constant_at(e, f, map);
    else if ((f->a & REF_INDEX) || op_of(e, f->a) != L_LAM) h = eval(e, f->a, last, map);
    if (e->stop) goto done;
    for (uint32_t i = 0; i < count; ++i)
        if (skipped(f->mark, i)) x[i] = 0;
        else if (!(x[i] = eval(e, f->ref[i], last, map))) goto done;
    if (f->mark) {
        if ((out = make_call(e, h, x, count, f->mark, true))) goto done;
        for (uint32_t i = 0; i < count; ++i)
            if (skipped(f->mark, i) && !(x[i] = evidence(e, f->ref[i], last, map))) goto done;
    }
    if (f->decl) out = make_call(e, h, x, count, f->mark, false);
    else if (h) out = apply(e, h, x, count);
    else {
        const Flat *g = flat(e, f->a);
        Value *row = room(e, g->loose + count);
        uint32_t i;
        if (!row) goto done;
        EACH_LIVE(g, i) row[g->loose - 1 - i] = *(last - i);
        out = enter(e, f->a, row, g->loose, x, count, map);
    }
done:
    e->top = top;
    return out;
}

static Value eval(E *e, Ref r, const Value *last, LeanTerm map) {
    if (r & REF_INDEX) {
        Value x = *(last - (r & ~REF_INDEX));
        return x ? settled(e, x) : give_up(e);
    }
    const Flat *f = flat(e, r);
    Value out = 0;
    if (f->op != L_APP && (out = kept(e, f))) return out;
    if (!f->levels) map = 0;
    switch (f->op) {
    case L_CONST: return constant_in(e, f, map);
    case L_SORT: {
        LeanTerm u = level_at(e, f->a, map);
        out = u ? make_atom(e, V_SORT, u, 0, 0) : 0;
        break;
    }
    case L_NAT: {
        LeanTerm n = first(e->k, f->term);
        if (tc_kind(e->terms, n) == TC_INTEGER) out = small_number(e, (uint64_t)tc_scalar_at(e->terms, n));
        else {
            CettaBigInteger x;
            cetta_big_init(&x);
            if (lean_decode_nat(e->k, f->term, &x)) out = number_value(e, &x);
            else cetta_big_free(&x);
        }
        break;
    }
    case L_STRING: case L_BYTES: out = make_atom(e, V_LITERAL, f->term, 0, 0); break;
    case L_LAM: out = closure(e, V_LAMBDA, f, last, map, true); break;
    case L_PI: out = closure(e, V_PRODUCT, f, last, map, true); break;
    case L_APP: case L_LET: {
        Value known = closure(e, V_LATER, f, last, map, true);
        if (!known) return 0;
        if (N(e, known)->head) return N(e, known)->head;
        if (!work(e)) return 0;
        if (f->op == L_APP) out = eval_call(e, f, last, map);
        else {
            const uint32_t n = f->loose, top = e->top;
            Value x = eval(e, f->ref[1], last, map), *row = x ? room(e, n + 1) : NULL;
            if (!row) return 0;
            for (uint32_t i = 0; i < n; ++i) row[i] = *(last + 1 - n + i);
            row[n] = x;
            out = eval(e, f->body, row + n, map);
            e->top = top;
        }
        if (out) N(e, known)->head = out;
        return out;
    }
    case L_PROJ: {
        Value record = work(e) ? eval(e, f->body, last, map) : 0;
        out = record ? field(e, f->a, f->decl, record) : 0;
        break;
    }
    default: return give_up(e);
    }
    return !f->loose && !f->levels && out && !e->stop ? keep(e, f, out) : out;
}

/* ---- agreement ---------------------------------------------------------- */

/* Two terms are read side by side, each with its own values, and nothing is
 * built. A yes is a proof that they are equal; a no says nothing. Most types that
 * a proof brings along agree with the expected ones in this way. */

#define SIDE_PLACE(x) ((uint32_t)((x) >> 48))
#define SIDE_DEPTH(x) ((uint32_t)((x) >> 32) & 0xffff)
#define SIDE_DEEPER (UINT64_C(1) << 32)
#define SIDE_BOUND (UINT64_C(0xffff) << 48)
enum { SETTLE = 8, PATIENCE = 1 << 10, TRY_REST = 4096 };

/* A closure is opened: each value at its index. */
static uint64_t open_place(E *e, Value v) {
    const ValueNode *x = N(e, v);
    const Flat *f = flat(e, x->a);
    if (x->kind == V_PRODUCT && f->op != L_PI) return 0;
    if (e->places == VALUE_PLACES || e->cells + f->loose > VALUE_CELLS || f->op == L_NONE) return 0;
    Value *to = e->cell + e->cells;
    const Value *from = e->item + x->at;
    uint32_t i;
    EACH_LIVE(f, i) to[f->loose - 1 - i] = *from++;
    e->cells += f->loose;
    e->place[e->places] = (Scope){to + f->loose - 1, f->loose, x->b};
    return (uint64_t)e->places++ << 48 | x->a;
}

/* A part at a place, or its value if it is a variable that has one. */
static inline __attribute__((always_inline)) uint64_t side_of(const E *e, uint64_t here, Ref r) {
    if (!(r & REF_INDEX)) return (here & ~(uint64_t)UINT32_MAX) | r;
    uint32_t i = r & ~REF_INDEX, depth = SIDE_DEPTH(here);
    return i < depth ? SIDE_BOUND | i : *(e->place[SIDE_PLACE(here)].last - (i - depth));
}

static inline __attribute__((always_inline)) bool
levels_agree(E *e, LeanTerm a, LeanTerm at_a, LeanTerm b, LeanTerm at_b) {
    if (a == b && at_a == at_b) return true;
    a = level_at(e, a, at_a);
    b = level_at(e, b, at_b);
    return a == b ? a != 0 : a && b && lean_levels_eq(e->k, a, b);
}
static bool level_agrees(E *e, LeanTerm a, LeanTerm at, LeanTerm b) {
    a = level_at(e, a, at);
    return a && b && (a == b || lean_level_eq(e->k, a, b));
}

/* Two rows of parts at their places wait, except where they agree at once: a part
 * that is a variable is its value, and a closed one is the same everywhere. */
static inline __attribute__((always_inline)) uint32_t
wait_parts(E *e, uint32_t top, uint64_t x, const Ref *a, uint64_t y, const Ref *b, uint32_t n, uint64_t skip) {
    const uint32_t depth = SIDE_DEPTH(x), deep = SIDE_DEPTH(y);
    const Value *p = e->place[SIDE_PLACE(x)].last + depth, *q = e->place[SIDE_PLACE(y)].last + deep;
    x &= ~(uint64_t)UINT32_MAX;
    y &= ~(uint64_t)UINT32_MAX;
    while (n--) {
        if (skipped(skip, n)) continue;
        Ref r = a[n], s = b[n];
        uint32_t i = r & ~REF_INDEX, j = s & ~REF_INDEX;
        uint64_t left = !(r & REF_INDEX) ? x | r : i < depth ? SIDE_BOUND | i : *(p - i);
        uint64_t right = !(s & REF_INDEX) ? y | s : j < deep ? SIDE_BOUND | j : *(q - j);
        if (left == right) continue;
        if (r == s && !(r & REF_INDEX)) {
            const TcNode *node = tc_node_fast(e->terms, r);
            if (!node->loose && !(node->binding & TC_NODE_PARAM_MASK)) continue;
        }
        e->side[top++] = (Side){left, right};
    }
    return top;
}

/* Do the sides agree that wait? What does not look alike is left in REST. */
static bool agree(E *e, uint32_t top, Side *rest, uint32_t *left) {
    Side *side = e->side;
    uint32_t patience = PATIENCE;
    while (top) {
        uint64_t x = side[--top].x, y = side[top].y;
    again:
        if (x == y) continue;
        if (!x || !y || !--patience || top + VALUE_ARGS + 2 * VALUE_BINDERS > VALUE_SIDES) return false;
        const ValueNode *v = x >> 32 ? NULL : N(e, (Value)x), *w = y >> 32 ? NULL : N(e, (Value)y);
        if (v && w) {
            if (v->kind == V_LATER && v->head) v = N(e, (Value)(x = v->head));
            if (w->kind == V_LATER && w->head) w = N(e, (Value)(y = w->head));
            if (x == y) continue;
        }
        if (v && v->kind >= V_LAMBDA) { v = NULL; if (!(x = open_place(e, (Value)x))) return false; }
        if (w && w->kind >= V_LAMBDA) { w = NULL; if (!(y = open_place(e, (Value)y))) return false; }
        if (!v && !w) {
            if (x >= SIDE_BOUND || y >= SIDE_BOUND) return false;
            const Scope *p = e->place + SIDE_PLACE(x), *q = e->place + SIDE_PLACE(y);
            const Flat *f = flat(e, (LeanTerm)x), *g;
            if ((LeanTerm)x == (LeanTerm)y && (p->map == q->map || !f->levels)) {
                uint32_t depth = SIDE_DEPTH(x), deep = SIDE_DEPTH(y), i;
                if (f->op == L_NONE) return false;
                if (depth == deep) {
                    EACH_LIVE(f, i) {
                        if (i < depth) continue;
                        Value a = *(p->last - (i - depth)), b = *(q->last - (i - depth));
                        if (a != b) side[top++] = (Side){a, b};
                    }
                    continue;
                }
                EACH_LIVE(f, i) {
                    uint64_t a = side_of(e, x, REF_INDEX | i), b = side_of(e, y, REF_INDEX | i);
                    if (a != b) side[top++] = (Side){a, b};
                }
                continue;
            }
            g = flat(e, (LeanTerm)y);
            if (f->op != g->op || f->op == L_NONE) goto apart;
            switch (f->op) {
            case L_SORT: if (!level_agrees(e, f->a, p->map, level_at(e, g->a, q->map))) goto apart; continue;
            case L_CONST:
                if (f->decl != g->decl || !levels_agree(e, f->body, p->map, g->body, q->map)) goto apart;
                continue;
            case L_PROJ:
                if (f->a != g->a || f->decl != g->decl) goto apart;
                x = side_of(e, x, f->body);
                y = side_of(e, y, g->body);
                goto again;
            case L_LAM: case L_PI: {
                uint32_t n = f->count < g->count ? f->count : g->count;
                if (SIDE_DEPTH(x) + n > 0xfff0 || SIDE_DEPTH(y) + n > 0xfff0) return false;
                side[top++] = (Side){side_of(e, x + n * SIDE_DEEPER, f->ref[f->count + n - 1]),
                                     side_of(e, y + n * SIDE_DEEPER, g->ref[g->count + n - 1])};
                while (n--) {
                    uint64_t a = side_of(e, x + n * SIDE_DEEPER, f->ref[n]), b = side_of(e, y + n * SIDE_DEEPER, g->ref[n]);
                    if (a != b) side[top++] = (Side){a, b};
                }
                continue;
            }
            case L_APP: {
                if (f->count != g->count || f->decl != g->decl) goto apart;
                if (f->decl) { if (!levels_agree(e, f->body, p->map, g->body, q->map)) goto apart; }
                else {
                    if (!(f->a & g->a & REF_INDEX)) goto apart;
                    uint64_t a = side_of(e, x, f->a), b = side_of(e, y, g->a);
                    if (a != b) goto apart;
                }
                top = wait_parts(e, top, x, f->ref, y, g->ref, f->count, f->implied);
                continue;
            }
            default: goto apart;
            }
        }
        if (v && w) {
            if (v->kind != w->kind) goto apart;
            switch (v->kind) {
            case V_SORT: if (!lean_level_eq(e->k, v->a, w->a)) goto apart; continue;
            case V_CONSTANT: if (v->a != w->a || !levels_agree(e, v->b, 0, w->b, 0)) goto apart; continue;
            case V_FIELD:
                if (v->b != w->b || v->at != w->at) goto apart;
                x = v->a;
                y = w->a;
                goto again;
            case V_CALL: {
                if (v->count != w->count || v->a != w->a) goto apart;
                uint64_t skip = N(e, v->a)->kind == V_CONSTANT ? implied_by(e, decl_of(e, v->a), v->count) : 0;
                for (uint32_t i = v->count; i--;)
                    if (item(e, v, i) != item(e, w, i) && !skipped(skip, i)) side[top++] = (Side){item(e, v, i), item(e, w, i)};
                continue;
            }
            default: goto apart;
            }
        }
        {   /* A term against a value. */
            uint64_t here = v ? y : x;
            if (here >= SIDE_BOUND) return false;
            const Scope *p = e->place + SIDE_PLACE(here);
            const Flat *f = flat(e, (LeanTerm)here);
            if (v) w = v;
            switch (w->kind) {
            case V_SORT: if (f->op != L_SORT || !level_agrees(e, f->a, p->map, w->a)) goto apart; continue;
            case V_LITERAL: if (f->term != w->a) goto apart; continue;
            case V_NUMBER: if (f->op != L_NAT || eval(e, f->term, p->last, 0) != (Value)(v ? x : y)) goto apart; continue;
            case V_CONSTANT:
                if (f->op != L_CONST || f->decl != w->a + 1 || !levels_agree(e, f->body, p->map, w->b, 0)) goto apart;
                continue;
            case V_FIELD:
                if (f->op != L_PROJ || f->a != w->at || f->decl != w->b) goto apart;
                x = side_of(e, here, f->body);
                y = w->a;
                goto again;
            case V_CALL: {
                if (f->op != L_APP || f->count != w->count) goto apart;
                const ValueNode *h = N(e, w->a);
                if (f->decl) {
                    if (h->kind != V_CONSTANT || f->decl != h->a + 1 || !levels_agree(e, f->body, p->map, h->b, 0)) goto apart;
                } else if (!(f->a & REF_INDEX) || side_of(e, here, f->a) != w->a) goto apart;
                const Value *own = e->item + w->at, *last = p->last + SIDE_DEPTH(here);
                const uint32_t depth = SIDE_DEPTH(here);
                here &= ~(uint64_t)UINT32_MAX;
                for (uint32_t i = f->count; i--;) {
                    if (skipped(f->implied, i)) continue;
                    Ref a = f->ref[i];
                    uint32_t j = a & ~REF_INDEX;
                    uint64_t left = !(a & REF_INDEX) ? here | a : j < depth ? SIDE_BOUND | j : *(last - j);
                    if (left != own[i]) side[top++] = (Side){left, own[i]};
                }
                continue;
            }
            default: goto apart;
            }
        }
    apart:
        if (!rest || *left == SETTLE) return false;
        rest[(*left)++] = (Side){x, y};
    }
    return true;
}

/* The value of one side. */
static Value side_value(E *e, uint64_t x) {
    if (!(x >> 32)) return settled(e, (Value)x);
    if (x >= SIDE_BOUND) return 0;
    const Scope *p = e->place + SIDE_PLACE(x);
    const Flat *f = flat(e, (LeanTerm)x);
    uint32_t depth = SIDE_DEPTH(x), i;
    if (depth) {
        const uint32_t top = e->top;
        Value *row = room(e, f->loose), out;
        if (!row) return 0;
        EACH_LIVE(f, i) {
            if (i < depth) { e->top = top; return 0; }
            row[f->loose - 1 - i] = *(p->last - (i - depth));
        }
        out = eval(e, f->term, row + f->loose - 1, p->map);
        e->top = top;
        return out;
    }
    return eval(e, f->term, p->last, p->map);
}

/* The sides that do not look alike are computed and compared. */
static bool settle_rest(E *e, const Side *rest, uint32_t left) {
    Value x[SETTLE], y[SETTLE];
    for (uint32_t i = 0; i < left; ++i)
        if (!(x[i] = side_value(e, rest[i].x)) || !(y[i] = side_value(e, rest[i].y))) return false;
    for (uint32_t i = 0; i < left; ++i) if (x[i] != y[i] && !conv(e, x[i], y[i])) return false;
    return true;
}

/* Does the term with these values agree with the value? */
static bool agrees(E *e, Ref t, const Value *last, LeanTerm map, Value v) {
    Side rest[SETTLE];
    uint32_t left = 0, bounds = e->bounds, top = e->top;
    e->place[1] = (Scope){last, 0, map};
    uint64_t x = side_of(e, UINT64_C(1) << 48, t);
    if (x == v) return true;
    e->side[0] = (Side){x, v};
    e->places = 2;
    e->cells = 0;
    if (!agree(e, 1, rest, &left)) return false;
    if (!left) return true;
    if (rest[0].x == x) return false;
    LeanAttempt a = lean_begin_attempt(e->k, TRY_REST);
    bool yes = settle_rest(e, rest, left);
    e->bounds = bounds;
    e->top = top;
    if (lean_end_attempt(e->k, a)) {
        e->stop = false;
        return false;
    }
    return yes && !e->stop;
}

/* ---- heads -------------------------------------------------------------- */

static Value closed_value(E *e, LeanTerm t) { return t ? eval(e, t, e->scope, 0) : 0; }

static Value unfold(E *e, Value v) {
    Value c = constant_head(e, v);
    const LeanDecl *d = decl_of(e, c);
    const ValueNode *n = N(e, v);
    const uint32_t count = n->kind == V_CALL ? n->count : 0, top = e->top;
    Value *row = d->value ? room(e, count) : NULL;
    if (!row) return give_up(e);
    Value out = enter(e, d->value, row, 0, e->item + n->at, count, N(e, c)->at);
    e->top = top;
    return out;
}

static inline bool unfolds(const LeanDecl *d) { return d && d->kind == LD_DEF && d->value; }

static bool eliminates_proof(E *e, Value c, const LeanDecl *d) {
    if (!(N(e, c)->flags & VF_PROOF_ASKED)) {
        bool proof = lean_eliminates_proof(e->k, d, N(e, c)->b);
        N(e, c)->flags |= VF_PROOF_ASKED | (proof ? VF_PROOF : 0);
    }
    return N(e, c)->flags & VF_PROOF;
}

/* The equation of a recursor for a constructor with these fields. */
static Value fire(E *e, Value v, const LeanDecl *d, LeanTerm constructor, const Value *fields, uint32_t given) {
    const LeanEquation *eq = lean_method(d, constructor);
    if (!eq || given < eq->fields) return 0;
    const ValueNode *n = N(e, v);
    const uint32_t fixed = d->num_params + d->motives + d->minors, need = fixed + d->indices + 1,
                   count = fixed + eq->fields, top = e->top;
    Value *x = room(e, 2 * count);
    if (!x) return 0;
    memcpy(x, e->item + n->at, fixed * sizeof *x);
    memcpy(x + fixed, fields + given - eq->fields, eq->fields * sizeof *x);
    Value out = enter(e, eq->value, x + count, 0, x, count, N(e, n->a)->at);
    e->top = top;
    return out ? apply(e, out, e->item + n->at + need, n->count - need) : 0;
}

static bool is_proposition(E *e, Value type) {
    Value s = type_of(e, type);
    if (s) s = whnf(e, s);
    return s && N(e, s)->kind == V_SORT && lean_level_eq(e->k, N(e, s)->a, e->k->zero);
}

/* The only constructor of a record type whose values are their fields. */
static const LeanDecl *record_constructor(E *e, Value type, LeanTerm family) {
    LeanKernel *k = e->k;
    Value c = constant_head(e, type);
    if (!c) return NULL;
    const LeanDecl *d = decl_of(e, c);
    uint32_t count = N(e, type)->kind == V_CALL ? N(e, type)->count : 0;
    if (d->kind != LD_FAMILY || (family && d->name != family) || width(k, d->ctors) != 1 ||
        count != d->num_params + d->indices || !(d->features & LEAN_ETA)) return NULL;
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    return ctor && ctor->kind == LD_CTOR && ctor->family == d->name &&
           width(k, N(e, c)->b) == width(k, ctor->params) && lean_projectable(k, d, ctor, N(e, c)->b) ? ctor : NULL;
}

/* A string is String.ofList at its characters, and bytes are their constructor. */
static Value spelled_out(E *e, Value v) {
    LeanKernel *k = e->k;
    ValueRow *r = e->spelled + (v & (VALUE_SPELLED - 1));
    if (r->term == v) return r->out;
    LeanTerm literal = N(e, v)->a, from, to, out = 0;
    if (tag(k, literal) == L_STRING && k->version->has_byte_arrays) {
        if (lean_encoding_check(k, literal, &from, &to)) out = third(k, from);
    } else out = lean_natural_reduce(k, literal, true);
    Value shown = closed_value(e, out);
    if (shown) *r = (ValueRow){v, 0, shown};
    return shown;
}

/* One less than a number that is not zero. */
static Value one_less(E *e, Value v) {
    const ValueNode *n = N(e, v);
    if (!n->at) return small_number(e, ((uint64_t)n->b << 32 | n->a) - 1);
    CettaBigInteger one, z;
    cetta_big_init(&one);
    cetta_big_init(&z);
    bool ok = cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, &z, &e->number[n->at].x, &one);
    cetta_big_free(&one);
    if (ok) return number_value(e, &z);
    cetta_big_free(&z);
    return give_up(e);
}

/* A number as its constructor. */
static Value constructed(E *e, Value v) {
    LeanKernel *k = e->k;
    if (!lean_naturals_installed(k)) return 0;
    if (is_zero(e, v)) return closed_value(e, mono(k, k->nat_zero));
    Value successor = closed_value(e, mono(k, k->nat_succ)), less = successor ? one_less(e, v) : 0;
    return less ? make_call(e, successor, &less, 1, 0, false) : 0;
}

static Value iota(E *e, Value v, const LeanDecl *d) {
    LeanKernel *k = e->k;
    ValueNode n = *N(e, v);
    uint32_t need = d->num_params + d->motives + d->minors + d->indices + 1;
    if (n.count < need || !lean_recursor_computes(k, d)) return 0;
    Value major = item(e, &n, need - 1), w = 0;
    if (!k->version->evaluates_proof_major && eliminates_proof(e, n.a, d)) {
        /* Just a constructor that is written there counts. */
        w = major;
        if (N(e, w)->kind == V_LATER) {
            const LeanDecl *written = lean_root_decl(k, N(e, w)->a);
            w = written && written->kind == LD_CTOR ? force(e, w) : 0;
        }
    } else w = whnf(e, major);
    if (e->stop) return 0;
    if (w && N(e, w)->kind == V_LITERAL) { if ((w = spelled_out(e, w))) w = whnf(e, w); }
    else if (w && N(e, w)->kind == V_NUMBER) w = constructed(e, w);
    const LeanDecl *shown = w ? head_decl(e, w) : NULL;
    if (shown && shown->kind == LD_CTOR) {
        const ValueNode *m = N(e, w);
        Value out = fire(e, v, d, shown->name, e->item + m->at, m->kind == V_CALL ? m->count : 0);
        if (out || e->stop) return out;
    }
    if (d->singleton && d->rule_count == 1 && !d->rules[0].fields) {
        /* Any proof is this constructor if the propositions agree. */
        LeanTerm c = lean_sole_constructor(k, d, N(e, n.a)->b);
        Value f = closed_value(e, c);
        Value proof = f ? apply(e, f, e->item + n.at, d->num_params) : 0;
        Value ta = proof ? type_of(e, major) : 0, tb = ta ? type_of(e, proof) : 0;
        if (tb && is_proposition(e, ta) && (ta == tb || conv(e, ta, tb)))
            return fire(e, v, d, d->rules[0].constructor, NULL, 0);
        if (e->stop) return 0;
    }
    if (lean_record_elimination(k, d, N(e, n.a)->b)) {
        Value type = type_of(e, major), out = 0;
        if (type) type = whnf(e, type);
        const LeanDecl *ctor = type ? record_constructor(e, type, d->family) : NULL;
        const uint32_t top = e->top;
        Value *fields = ctor ? room(e, ctor->fields) : NULL;
        if (fields) {
            uint32_t i = 0;
            while (i < ctor->fields && (fields[i] = field(e, ctor->family, i, major))) ++i;
            if (i == ctor->fields) out = fire(e, v, d, ctor->name, fields, ctor->fields);
        }
        e->top = top;
        return out;
    }
    return 0;
}

static Value quotient(E *e, Value v, const LeanDecl *d) {
    ValueNode n = *N(e, v);
    uint32_t need = d->ordinal == 2 ? 6 : d->ordinal == 3 ? 5 : 0;
    if (!need || n.count < need) return 0;
    Value w = whnf(e, item(e, &n, need - 1));
    Value c = w ? constant_head(e, w) : 0;
    if (!c || decl_of(e, c)->name != e->k->quot[1] || N(e, w)->kind != V_CALL || N(e, w)->count != 3) return 0;
    Value x = item(e, N(e, w), 2), out = apply(e, item(e, &n, 3), &x, 1);
    return out ? apply(e, out, e->item + n.at + need, n.count - need) : 0;
}

/* An operation on natural numbers, if its arguments are numbers. An argument with a
 * variable can be one as well, but this is only tried if the head is wanted. */
static Value compute(E *e, Value v, const LeanDecl *d, bool wanted) {
    LeanKernel *k = e->k;
    ValueNode n = *N(e, v);
    if (n.count > 2 || (!wanted && (n.flags & VF_OPEN)) || !lean_natural_operation(k, d, n.count)) return 0;
    Value w[2] = {0, 0};
    for (uint32_t i = 0; i < n.count; ++i) {
        if (!(w[i] = whnf(e, item(e, &n, i)))) return 0;
        if (N(e, w[i])->kind == V_CONSTANT && decl_of(e, w[i])->name == k->nat_zero) w[i] = small_number(e, 0);
        if (N(e, w[i])->kind != V_NUMBER) return 0;
    }
    CettaBigInteger x, y, z;
    cetta_big_init(&x);
    cetta_big_init(&y);
    cetta_big_init(&z);
    const CettaBigInteger *a = number_in(e, w[0], &x), *b = n.count == 2 ? number_in(e, w[1], &y) : &y;
    Value out = 0;
    LeanTerm boolean = 0;
    uint64_t bits = 0;
    if (!a || !b) give_up(e);
    else if (d->kind == LD_DEF && !d->arithmetic) {
        LeanTerm t = mono(k, d->name);
        for (uint32_t i = 0; i < n.count; ++i) t = app(k, t, lean_encode_nat(k, i ? b : a));
        out = closed_value(e, lean_natural_reduce(k, t, false));
    } else if (lean_compute_nat(k, d->arithmetic, d->radix, a, b, &z, &boolean)) {
        if (boolean) out = closed_value(e, mono(k, boolean));
        else {
            /* Long results count as so much more work. */
            if (cetta_big_bit_length(&z, &bits) && (bits >>= 12) && k->remaining != UINT64_MAX) {
                if (bits > k->remaining) lean_give_up(k, LEAN_SPENT, "numbers");
                else k->remaining -= bits;
            }
            k->work += bits;
            out = number_value(e, &z);
            cetta_big_init(&z);
        }
    }
    cetta_big_free(&x);
    cetta_big_free(&y);
    cetta_big_free(&z);
    return k->status == LEAN_ACCEPT ? out : give_up(e);
}

static Value settle(E *e, Value v, Reach reach);

/* The value one step further at its head, or 0. A recursor asks for the head of
 * what it waits for. */
static Value step(E *e, Value v, Reach reach) {
    if (!work(e)) return 0;
    ValueNode n = *N(e, v);
    switch (n.kind) {
    case V_LATER: return force(e, v);
    case V_FIELD: {
        Value w = reach == STEP_CORE ? settle(e, n.a, STEP_CORE) : whnf(e, n.a);
        if (!w) return 0;
        if (N(e, w)->kind == V_LITERAL) {
            Value shown = spelled_out(e, w);
            if (shown) w = shown;
        }
        Value out = field(e, n.at, n.b, w);
        return out == v ? 0 : out;
    }
    case V_CONSTANT: return reach == STEP_ALL && unfolds(decl_of(e, v)) ? unfold(e, v) : 0;
    case V_CALL: {
        const ValueNode *f = N(e, n.a);
        if (f->kind == V_FIELD) {
            Value g = step(e, n.a, reach);
            return g ? apply(e, g, e->item + n.at, n.count) : 0;
        }
        if (f->kind != V_CONSTANT) return 0;
        const LeanDecl *d = decl_of(e, n.a);
        if (d->kind == LD_REC) return iota(e, v, d);
        if (d->kind == LD_QUOT) return quotient(e, v, d);
        if (d->arithmetic || (d->kind == LD_CTOR && d->name == e->k->nat_succ)) {
            if (n.flags & VF_COMPUTED) return n.head;
            Value out = compute(e, v, d, reach == STEP_ALL);
            if (e->stop) return 0;
            if (out) {
                N(e, v)->head = out;
                N(e, v)->flags |= VF_COMPUTED;
                return out;
            }
        }
        return reach == STEP_ALL && unfolds(d) ? unfold(e, v) : 0;
    }
    default: return 0;
    }
}

static Value settle(E *e, Value v, Reach reach) {
    uint8_t done = reach == STEP_CORE ? VF_CORE : VF_FIELDS;
    while (v && !(N(e, v)->flags & done)) {
        Value next = step(e, v, reach);
        if (e->stop) return 0;
        if (!next) { N(e, v)->flags |= done | VF_CORE; break; }
        v = next;
    }
    return v;
}

static Value whnf(E *e, Value v) {
    if (N(e, v)->kind == V_LATER && !(v = force(e, v))) return 0;
    Value from = v;
    while (!N(e, v)->head) {
        Value next = step(e, v, STEP_ALL);
        if (e->stop) return 0;
        if (!next) { N(e, v)->head = v; break; }
        v = next;
        if (N(e, v)->kind == V_LATER && !(v = force(e, v))) return 0;
    }
    v = N(e, v)->head;
    N(e, from)->head = v;
    return v;
}

/* ---- types of values ---------------------------------------------------- */

static Value fresh(E *e, Value type) {
    uint32_t before = 0;
    if (e->bounds == VALUE_BOUND) return give_up(e);
    for (uint32_t i = 0; i < e->bounds; ++i) before += N(e, e->bound[i])->a == type;
    Value x = make_atom(e, V_VARIABLE, type, before, 0);
    if (x) e->bound[e->bounds++] = x;
    return x;
}

/* A scope of its own on top of the stack: the values that F can see, with room
 * for MORE. */
static bool open_scope(E *e, Scope *in, const Flat *f, const Value *last, LeanTerm map, uint32_t more) {
    uint32_t base = e->top, n = f->loose;
    if ((uint64_t)base + n + more > VALUE_SCOPE || f->op == L_NONE) { give_up(e); return false; }
    Value *row = e->scope + base;
    for (uint32_t i = 0; i < n; ++i) row[i] = *(last + 1 - n + i);
    e->top = base + n + more;
    *in = (Scope){row + n - 1, n, map};
    return true;
}
static inline void add(Scope *s, Value x) {
    ++s->last;
    *(Value *)s->last = x;
    ++s->n;
}

/* A product that is taken apart: the binder at AT is next, and S holds what was
 * given for the ones before it. */
typedef struct { const Flat *f; uint32_t at; Scope s; } Telescope;

static bool telescope_value(E *e, Telescope *p, Value type, uint32_t more) {
    Value w = type ? whnf(e, type) : 0;
    if (!w || N(e, w)->kind != V_PRODUCT) return false;
    const Flat *f = flat(e, N(e, w)->a);
    uint32_t base = e->top;
    if ((uint64_t)base + f->loose + more > VALUE_SCOPE) { give_up(e); return false; }
    spread(e, N(e, w), f, e->scope + base);
    e->top = base + f->loose + more;
    *p = (Telescope){f, 0, {e->scope + base + f->loose - 1, f->loose, N(e, w)->b}};
    return true;
}

static bool telescope_text(E *e, Telescope *p, Ref t, const Value *last, LeanTerm map, uint32_t more) {
    if (!(t & REF_INDEX)) {
        const Flat *f = flat(e, t);
        if (f->op == L_PI) {
            p->f = f;
            p->at = 0;
            return open_scope(e, &p->s, f, last, map, more);
        }
    }
    return telescope_value(e, p, eval(e, t, last, map), more);
}

/* The next domain is in sight, if need be after evaluation. */
static bool telescope_on(E *e, Telescope *p, uint32_t more) {
    Ref b = p->f->body;
    if (p->f->op == L_LAM) return telescope_value(e, p, infer(e, b, &p->s, false, NULL), more);
    if (!(b & REF_INDEX)) {
        const Flat *g = flat(e, b);
        if (g->op == L_PI) {
            p->f = g;
            p->at = 0;
            return true;
        }
    }
    return telescope_value(e, p, eval(e, b, p->s.last, p->s.map), more);
}
static inline bool telescope_ready(E *e, Telescope *p, uint32_t more) {
    return p->at < p->f->count || telescope_on(e, p, more);
}
static inline Ref telescope_domain(const Telescope *p) { return p->f->ref[p->at]; }
/* Does what follows read the variable of this binder? */
static inline bool telescope_reads(const Telescope *p) { return p->f->mark >> p->at & 1; }
static inline void telescope_next(Telescope *p, Value x) { add(&p->s, x); ++p->at; }
/* The product that is left. */
static inline Ref telescope_part(const Telescope *p) { return p->at ? p->f->ref[p->f->count + p->at - 1] : p->f->term; }
static Value telescope_rest(E *e, const Telescope *p) {
    Ref r = telescope_part(p);
    if (p->f->op != L_LAM) return later(e, r, p->s.last, p->s.map);
    if (p->at == p->f->count) return infer(e, r, &p->s, false, NULL);
    return closure(e, V_PRODUCT, flat(e, r), p->s.last, p->s.map, true);
}

static Value field_type(E *e, Value record, Value type, LeanTerm family, uint32_t i) {
    LeanKernel *k = e->k;
    Value c = constant_head(e, type), out = 0;
    const LeanDecl *d = c ? decl_of(e, c) : NULL;
    ValueNode n = *N(e, type);
    if (n.kind != V_CALL) n.count = 0;
    if (!d || d->kind != LD_FAMILY || d->name != family || width(k, d->ctors) != 1 ||
        n.count != d->num_params + d->indices || !(d->features & LEAN_PROJECTIONS)) return 0;
    const LeanDecl *ctor = lean_find(k, part(k, d->ctors, 0));
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != family || i >= ctor->fields ||
        width(k, N(e, c)->b) != width(k, ctor->params)) return 0;
    uint32_t top = e->top, more = d->num_params + i;
    Telescope p;
    if (!telescope_text(e, &p, ctor->type, e->scope,
                        ctor->params == k->nil ? 0 : LEAN_TUPLE(k, ctor->params, N(e, c)->b), more + 1)) goto done;
    for (uint32_t j = 0; j < more; ++j) {
        if (!telescope_ready(e, &p, more + 1 - j)) goto done;
        Value x = !telescope_reads(&p) ? 0 : j < d->num_params ? item(e, &n, j) : field(e, family, j - d->num_params, record);
        if (e->stop) goto done;
        telescope_next(&p, x);
    }
    if (telescope_ready(e, &p, 1)) out = later(e, telescope_domain(&p), p.s.last, p.s.map);
done:
    e->top = top;
    return out;
}

static LeanTerm sort_level(E *e, Value type) {
    if (!type) return 0;
    if (N(e, type)->kind != V_SORT && !(type = whnf(e, type))) return 0;
    return N(e, type)->kind == V_SORT ? N(e, type)->a : 0;
}

/* The type of a value that is known to have one. 0 if this engine cannot say. */
static Value type_of(E *e, Value v) {
    LeanKernel *k = e->k;
    ValueNode n = *N(e, v);
    if (n.type) return n.type;
    if (n.kind == V_VARIABLE) return n.a;
    if (!work(e)) return 0;
    Value out = 0;
    uint32_t top = e->top, bounds = e->bounds;
    switch (n.kind) {
    case V_SORT: out = make_atom(e, V_SORT, succ(k, n.a), 0, 0); break;
    case V_LITERAL: out = closed_value(e, lean_literal_type(k, n.a)); break;
    case V_NUMBER: out = closed_value(e, lean_literal_type(k, LEAN_NODE(k, L_NAT, small(k, 0)))); break;
    case V_CONSTANT: out = later(e, decl_of(e, v)->type, e->scope, n.at); break;
    case V_LATER: {
        Value w = force(e, v);
        out = w ? type_of(e, w) : 0;
        break;
    }
    case V_FIELD: {
        Value type = type_of(e, n.a);
        if (type) type = whnf(e, type);
        out = type ? field_type(e, n.a, type, n.at, n.b) : 0;
        break;
    }
    case V_CALL: {
        Telescope p;
        bool ok = N(e, n.a)->kind == V_CONSTANT
            ? telescope_text(e, &p, decl_of(e, n.a)->type, e->scope, N(e, n.a)->at, n.count)
            : telescope_value(e, &p, type_of(e, n.a), n.count);
        for (uint32_t i = 0; ok && i < n.count; ++i)
            if ((ok = telescope_ready(e, &p, n.count - i))) telescope_next(&p, item(e, &n, i));
        if (ok) out = telescope_rest(e, &p);
        break;
    }
    case V_PRODUCT: {
        const Flat *f = flat(e, n.a);
        LeanTerm u[VALUE_BINDERS], w;
        Scope s;
        if ((uint64_t)top + f->loose + f->count > VALUE_SCOPE) { give_up(e); break; }
        spread(e, &n, f, e->scope + top);
        e->top = top + f->loose + f->count;
        s = (Scope){e->scope + top + f->loose - 1, f->loose, n.b};
        uint32_t i = 0;
        for (; i < f->count; ++i) {
            Value d = eval(e, f->ref[i], s.last, s.map), x;
            if (!d || !(u[i] = sort_level(e, type_of(e, d))) || !(x = fresh(e, d))) break;
            add(&s, x);
        }
        if (i < f->count) break;
        Value body = f->op == L_LAM ? infer(e, f->body, &s, false, NULL) : eval(e, f->body, s.last, s.map);
        w = body ? sort_level(e, type_of(e, body)) : 0;
        while (w && i--) w = lean_product_level(k, u[i], w);
        if (w) out = make_atom(e, V_SORT, w, 0, 0);
        break;
    }
    case V_LAMBDA: out = make_plain(e, V_PRODUCT, n.a, n.b, e->item + n.at, n.count); break;
    default: break;
    }
    e->top = top;
    e->bounds = bounds;
    if (out && !e->stop) N(e, v)->type = out;
    return e->stop ? 0 : out;
}

/* ---- comparison --------------------------------------------------------- */

static inline bool same(E *e, Value a, Value b) { return a == b || conv(e, a, b); }

static bool conv_items(E *e, Value a, Value b, uint64_t skip) {
    ValueNode x = *N(e, a), y = *N(e, b);
    if (x.count != y.count) return false;
    for (uint32_t i = 0; i < x.count; ++i)
        if (!skipped(skip, i) && !same(e, item(e, &x, i), item(e, &y, i))) return false;
    return true;
}

static bool conv_heads(E *e, Value a, Value b) {
    if (a == b) return true;
    const ValueNode *x = N(e, a), *y = N(e, b);
    if (x->kind == V_CONSTANT && y->kind == V_CONSTANT)
        return x->a == y->a && lean_levels_eq(e->k, x->b, y->b);
    return x->kind == V_FIELD && y->kind == V_FIELD && conv(e, a, b);
}

/* Equal arguments make two calls equal, but calls with different arguments can be
 * equal as well. So this search has an allowance of its own. */
static bool tried(E *e, Value a, Value b, uint64_t allowance) {
    ValueNode x = *N(e, a), y = *N(e, b);
    if (x.kind != V_CALL || y.kind != V_CALL || x.count != y.count) return false;
    uint32_t bounds = e->bounds, top = e->top;
    LeanAttempt t = lean_begin_attempt(e->k, allowance);
    bool yes = conv_heads(e, x.a, y.a) &&
               conv_items(e, a, b, N(e, x.a)->kind == V_CONSTANT ? implied_by(e, decl_of(e, x.a), x.count) : 0);
    e->bounds = bounds;
    e->top = top;
    if (lean_end_attempt(e->k, t)) {
        e->stop = false;
        return false;
    }
    return yes && !e->stop;
}

/* A projection function or a match uses a part of its arguments and is easily
 * unfolded, so little is spent on the comparison of its arguments. */
enum { TRY_BRIEF = 256, TRY_CALL = 4096 };

/* Functions or products, binder by binder. */
typedef struct { const Flat *f; uint32_t at; Scope s; } Walk;

static bool walk_on(E *e, Walk *w) {
    if (w->at < w->f->count) return true;
    Ref b = w->f->body;
    if ((b & REF_INDEX) || op_of(e, b) != (LeanTag)w->f->op) return false;
    w->f = flat(e, b);
    w->at = 0;
    return w->f->op != L_NONE;
}
static Value walk_rest(E *e, const Walk *w, bool type) {
    Ref r = w->at ? w->f->ref[w->f->count + w->at - 1] : w->f->term;
    if (!type || w->f->op == L_PI) return eval(e, r, w->s.last, w->s.map);
    if (w->at < w->f->count) return closure(e, V_PRODUCT, flat(e, r), w->s.last, w->s.map, true);
    Value t = infer(e, r, &w->s, false, NULL);
    return t ? settled(e, t) : 0;
}

static bool conv_binder(E *e, Value a, Value b) {
    const uint32_t bounds = e->bounds, top = e->top;
    const Flat *f = flat(e, N(e, a)->a), *g = flat(e, N(e, b)->a);
    const bool type = N(e, a)->kind == V_PRODUCT;
    if (f->op == L_NONE || g->op == L_NONE) return false;
    Value *ra = room(e, f->loose + VALUE_WALK), *rb = room(e, g->loose + VALUE_WALK);
    if (!ra || !rb) return false;
    spread(e, N(e, a), f, ra);
    spread(e, N(e, b), g, rb);
    Walk x = {f, 0, {ra + f->loose - 1, f->loose, N(e, a)->b}}, y = {g, 0, {rb + g->loose - 1, g->loose, N(e, b)->b}};
    bool ok = false;
    for (uint32_t i = 0; i < VALUE_WALK && walk_on(e, &x) && walk_on(e, &y); ++i) {
        Value da = eval(e, x.f->ref[x.at], x.s.last, x.s.map), db = da ? eval(e, y.f->ref[y.at], y.s.last, y.s.map) : 0;
        Value v = db && same(e, da, db) ? fresh(e, da) : 0;
        if (!v) goto done;
        add(&x.s, v);
        add(&y.s, v);
        ++x.at;
        ++y.at;
    }
    Value l = walk_rest(e, &x, type), r = l ? walk_rest(e, &y, type) : 0;
    ok = r && same(e, l, r);
done:
    e->bounds = bounds;
    e->top = top;
    return ok && !e->stop;
}

/* What a value shows of a natural number. */
typedef enum { SHOWS_NOTHING, SHOWS_ZERO, SHOWS_SUCCESSOR, SHOWS_NUMERAL } Shown;

static Shown shows(E *e, Value v, const LeanDecl *d) {
    LeanKernel *k = e->k;
    const ValueNode *n = N(e, v);
    if (n->kind == V_NUMBER) return is_zero(e, v) ? SHOWS_ZERO : SHOWS_NUMERAL;
    if (!d || d->family != k->nat || d->kind != LD_CTOR) return SHOWS_NOTHING;
    if (n->kind == V_CONSTANT) return d->name == k->nat_zero ? SHOWS_ZERO : SHOWS_NOTHING;
    return d->name == k->nat_succ && n->count == 1 ? SHOWS_SUCCESSOR : SHOWS_NOTHING;
}

static Value predecessor(E *e, Value v, Shown shown) {
    return shown == SHOWS_SUCCESSOR ? item(e, N(e, v), 0) : one_less(e, v);
}

/* Can this value be a proof? A cheap reading of the type of its head. */
static bool may_be_proof(E *e, Value v) {
    const ValueNode *n = N(e, v);
    if (n->kind == V_SORT || n->kind == V_LITERAL || n->kind == V_NUMBER || n->kind == V_PRODUCT ||
        n->kind == V_LAMBDA) return false;
    const LeanDecl *d = head_decl(e, v);
    return !d || !(d->visible_data && (n->kind == V_CALL ? n->count : 0) <= d->pi_arity);
}

static bool eta_function(E *e, Value a, Value b) {
    if (N(e, a)->kind != V_LAMBDA || N(e, b)->kind == V_LAMBDA) return false;
    Value type = type_of(e, b);
    if (type) type = whnf(e, type);
    if (!type || N(e, type)->kind != V_PRODUCT) return false;
    const uint32_t bounds = e->bounds, top = e->top;
    const Flat *p = flat(e, N(e, type)->a), *f = flat(e, N(e, a)->a);
    if (p->op == L_NONE || f->op != L_LAM) return false;
    Value *row = room(e, p->loose), *own = room(e, f->loose + 1);
    bool ok = false;
    if (row && own) {
        LeanTerm map = N(e, a)->b;
        spread(e, N(e, type), p, row);
        spread(e, N(e, a), f, own);
        Value other = eval(e, p->ref[0], row + p->loose - 1, N(e, type)->b);
        Value dom = other ? eval(e, f->ref[0], own + f->loose - 1, map) : 0;
        Value x = dom && same(e, dom, other) ? fresh(e, dom) : 0;
        if (x) {
            own[f->loose] = x;
            Value l = eval(e, f->ref[f->count], own + f->loose, map), r = l ? apply(e, b, &x, 1) : 0;
            ok = r && same(e, l, r);
        }
    }
    e->bounds = bounds;
    e->top = top;
    return ok && !e->stop;
}

/* A record is the constructor at its fields. */
static bool eta_record(E *e, Value a, Value b) {
    const LeanDecl *d = head_decl(e, a);
    ValueNode n = *N(e, a);
    if (!d || d->kind != LD_CTOR || (n.kind == V_CALL ? n.count : 0) != d->num_params + d->fields) return false;
    Value ta = type_of(e, a), tb = ta ? type_of(e, b) : 0;
    if (tb) tb = whnf(e, tb);
    if (!tb || record_constructor(e, tb, d->family) != d || !same(e, ta, tb)) return false;
    uint64_t skip = proofs_of(d);
    for (uint32_t i = 0; i < d->fields; ++i) {
        if (skipped(skip, d->num_params + i)) continue;
        Value other = field(e, d->family, i, b);
        if (!other || !same(e, item(e, &n, d->num_params + i), other)) return false;
    }
    return true;
}

static inline bool field_head(E *e, Value v) {
    const ValueNode *n = N(e, v);
    return n->kind == V_FIELD || (n->kind == V_CALL && N(e, n->a)->kind == V_FIELD);
}

static bool conv_run(E *e, Value a, Value b) {
    LeanKernel *k = e->k;
    bool asked = false;
    for (;;) {
        if (!work(e) || !(a = settle(e, a, STEP_CORE)) || !(b = settle(e, b, STEP_CORE))) return false;
        if (a == b) return true;
        ValueNode x = *N(e, a), y = *N(e, b);
        if (x.kind == y.kind) switch (x.kind) {
        case V_SORT: return lean_level_eq(k, x.a, y.a);
        case V_LITERAL: case V_NUMBER: return false;
        case V_LAMBDA: case V_PRODUCT: return conv_binder(e, a, b);
        default: break;
        }
        const LeanDecl *da = head_decl(e, a), *db = head_decl(e, b);
        if (x.kind == V_LITERAL || y.kind == V_LITERAL) {
            Value shown = spelled_out(e, x.kind == V_LITERAL ? a : b);
            if (shown && head_decl(e, shown) == (x.kind == V_LITERAL ? db : da)) {
                if (x.kind == V_LITERAL) a = shown;
                else b = shown;
                continue;
            }
            if (e->stop) return false;
        }
        Shown l = shows(e, a, da), r = l ? shows(e, b, db) : SHOWS_NOTHING;
        if (l && r) {
            if (l == SHOWS_ZERO || r == SHOWS_ZERO) return l == r;
            Value p = predecessor(e, a, l), q = p ? predecessor(e, b, r) : 0;
            return q && same(e, p, q);
        }
        if (!asked && may_be_proof(e, a) && may_be_proof(e, b)) {
            asked = true;
            Value p = type_of(e, a);
            if (e->stop) return false;
            if (p && is_proposition(e, p)) {
                Value q = type_of(e, b);
                return q && same(e, p, q);
            }
            if (e->stop) return false;
        }
        bool ua = unfolds(da), ub = unfolds(db);
        if (!ua && !ub) break;
        if (ua && ub) {
            if (da == db) {
                if (tried(e, a, b, da->height == LEAN_ABBREVIATION ? TRY_BRIEF : TRY_CALL)) return true;
                if (x.kind == V_CONSTANT && y.kind == V_CONSTANT && conv_heads(e, a, b)) return true;
                if (e->stop) return false;
            }
            bool left = da->height >= db->height, right = db->height >= da->height;
            if (left && !(a = unfold(e, a))) return false;
            if (right && !(b = unfold(e, b))) return false;
        } else {
            /* A pending field on the other side moves first. */
            Value stuck = ua ? b : a, moved = field_head(e, stuck) ? settle(e, stuck, STEP_FIELDS) : stuck;
            if (!moved) return false;
            if (moved != stuck) { if (ua) b = moved; else a = moved; }
            else if (!(moved = unfold(e, ua ? a : b))) return false;
            else if (ua) a = moved;
            else b = moved;
        }
    }
    ValueNode x = *N(e, a), y = *N(e, b);
    if (x.kind == V_CONSTANT && y.kind == V_CONSTANT && conv_heads(e, a, b)) return true;
    if (x.kind == V_FIELD && y.kind == V_FIELD && x.b == y.b && x.at == y.at && same(e, x.a, y.a)) return true;
    if (!e->stop && field_head(e, a) && field_head(e, b) && tried(e, a, b, TRY_BRIEF)) return true;
    if (e->stop) return false;
    Value wa = settle(e, a, STEP_FIELDS), wb = wa ? settle(e, b, STEP_FIELDS) : 0;
    if (!wb) return false;
    if (wa != a || wb != b) return same(e, wa, wb);
    if (x.kind == V_CALL && y.kind == V_CALL && x.count == y.count && conv_heads(e, x.a, y.a)) {
        const LeanDecl *d = head_decl(e, a);
        if (conv_items(e, a, b, d ? implied_by(e, d, x.count) : 0)) return true;
        if (e->stop) return false;
    }
    if (eta_function(e, a, b) || eta_function(e, b, a)) return true;
    if (e->stop) return false;
    if (eta_record(e, a, b) || eta_record(e, b, a)) return true;
    if (e->stop) return false;
    Value type = x.kind == V_LAMBDA || y.kind == V_LAMBDA ? 0 : type_of(e, a);
    if (type) type = whnf(e, type);
    const LeanDecl *unit = type ? record_constructor(e, type, 0) : NULL;
    if (unit && !unit->fields) {
        Value other = type_of(e, b);
        return other && same(e, type, other);
    }
    return false;
}

static bool conv(E *e, Value a, Value b) {
    if (e->stop) return false;
    if (N(e, a)->kind == V_LATER && !(a = force(e, a))) return false;
    if (N(e, b)->kind == V_LATER && !(b = force(e, b))) return false;
    if (a == b) return true;
    if (a > b) { Value c = a; a = b; b = c; }
    ValuePair *p = e->pair + ((uint32_t)(stir(a, b) >> 8) & (VALUE_PAIRS - 1));
    if (p->a == a && p->b == b) return p->answer == 1;
    bool yes = conv_run(e, a, b);
    if (e->stop) return false;
    *p = (ValuePair){a, b, yes ? 1 : 2};
    return yes;
}

/* ---- typing terms where they stand -------------------------------------- */

/* Does this type agree with the one that is wanted, a term with its values? */
static bool fits(E *e, Ref want, const Value *row, LeanTerm at, Value have) {
    if (want & REF_INDEX) {
        if (*(row - (want & ~REF_INDEX)) == have) return true;
    } else {
        const Flat *f = flat(e, want);
        const ValueNode *n = N(e, have);
        if (f->op == L_SORT && n->kind == V_SORT) return level_agrees(e, f->a, at, n->a);
        if (f->op != L_APP && kept(e, f) == have) return true;
    }
    if (agrees(e, want, row, at, have)) return true;
    Value expected = eval(e, want, row, at);
    return expected && same(e, have, expected) && !e->stop;
}

static LeanTerm type_level(E *e, Ref r, const Scope *s, bool checked) {
    return sort_level(e, infer(e, r, s, checked, NULL));
}

/* The term as it stands, which was found to have this type. A function that is
 * put in for a variable has no other way to tell its type. */
static Value later_of(E *e, Ref r, const Scope *s, Ref type, const Value *row, LeanTerm at) {
    Value x = later(e, r, s->last, s->map);
    if (x && N(e, x)->kind == V_LATER && !N(e, x)->type) {
        Value t = later(e, type, row, at);
        if (t) N(e, x)->type = t;
    }
    return x;
}

/* A visible function at arguments. The body has to be well typed for every
 * argument, so it is checked with variables, and its type is then read with the
 * arguments themselves. */
static Value infer_opened(E *e, const Flat *f, const Scope *s, bool checked, uint32_t *used) {
    const Flat *g = flat(e, f->a);
    uint32_t m = f->count < g->count ? f->count : g->count, bounds = e->bounds;
    Scope any, here;
    if (!open_scope(e, &any, g, s->last, s->map, m) || !open_scope(e, &here, g, s->last, s->map, m)) return 0;
    for (uint32_t i = 0; i < m; ++i) {
        Ref dom = g->ref[i], arg = f->ref[i];
        if (checked && (!type_level(e, dom, &any, true) || !check(e, arg, s, dom, here.last, here.map, NULL))) return 0;
        Value d = later(e, dom, any.last, any.map), x = d ? fresh(e, d) : 0;
        Value a = x ? later_of(e, arg, s, dom, here.last, here.map) : 0;
        if (!a) return 0;
        add(&any, x);
        add(&here, a);
    }
    Ref body = g->ref[g->count + m - 1];
    if (checked && !infer(e, body, &any, true, NULL)) return 0;
    e->bounds = bounds;
    *used = m;
    return infer(e, body, &here, false, NULL);
}

static Value infer_call(E *e, const Flat *f, const Scope *s, bool checked) {
    uint32_t n = f->count, i = 0;
    uint64_t proofs = 0;
    Telescope p;
    if (f->decl) {
        Value c = constant_at(e, f, s->map);
        if (!c || !telescope_text(e, &p, decl_of(e, c)->type, e->scope, N(e, c)->at, n)) return 0;
        proofs = decl_of(e, c)->prop_args;
    } else {
        Value type = !(f->a & REF_INDEX) && op_of(e, f->a) == L_LAM ? infer_opened(e, f, s, checked, &i)
                                                                   : infer(e, f->a, s, checked, NULL);
        if (!type || i == n) return type;
        if (!telescope_value(e, &p, type, n - i)) return 0;
    }
    for (; i < n; ++i) {
        if (!telescope_ready(e, &p, n - i)) return 0;
        Value x = 0;
        if (checked && !check(e, f->ref[i], s, telescope_domain(&p), p.s.last, p.s.map, &x)) return 0;
        if (!telescope_reads(&p)) x = 0;
        else if (!x && !(x = later_of(e, f->ref[i], s, telescope_domain(&p), p.s.last, p.s.map))) return 0;
        else if (skipped(proofs, i) && N(e, x)->kind == V_LATER) N(e, x)->flags |= VF_EVIDENCE;
        telescope_next(&p, x);
    }
    return telescope_rest(e, &p);
}

static Value infer_field(E *e, const Flat *f, const Scope *s, bool checked) {
    Value type = infer(e, f->body, s, checked, NULL);
    Value record = type ? eval(e, f->body, s->last, s->map) : 0;
    if (!record || !(type = whnf(e, type))) return 0;
    if (checked) {
        LeanTerm u = sort_level(e, type_of(e, type));
        if (!u) return 0;
        /* What may be a proof gives away proofs only. That needs more care. */
        if (lean_gives_proofs_only(e->k, u)) return give_up(e);
    }
    return field_type(e, record, type, f->a, f->decl);
}

/* The type of a function keeps the text of the function: its domains are there, and
 * its result type is computed when it is asked for. */
static Value infer_function(E *e, const Flat *f, const Scope *s, bool checked) {
    Scope in;
    if (checked) {
        if (!open_scope(e, &in, f, s->last, s->map, f->count)) return 0;
        for (uint32_t i = 0; i < f->count; ++i) {
            if (!type_level(e, f->ref[i], &in, true)) return 0;
            Value d = later(e, f->ref[i], in.last, in.map), x = d ? fresh(e, d) : 0;
            if (!x) return 0;
            add(&in, x);
        }
        if (!infer(e, f->body, &in, true, NULL)) return 0;
    }
    return closure(e, V_PRODUCT, f, s->last, s->map, true);
}

static Value infer_product(E *e, const Flat *f, const Scope *s, bool checked) {
    LeanTerm u[VALUE_BINDERS], w;
    Scope in;
    uint32_t i = 0;
    if (!open_scope(e, &in, f, s->last, s->map, f->count)) return 0;
    for (; i < f->count; ++i) {
        if (!(u[i] = type_level(e, f->ref[i], &in, checked))) return 0;
        Value d = later(e, f->ref[i], in.last, in.map), x = d ? fresh(e, d) : 0;
        if (!x) return 0;
        add(&in, x);
    }
    w = type_level(e, f->body, &in, checked);
    while (w && i--) w = lean_product_level(e->k, u[i], w);
    return w ? make_atom(e, V_SORT, w, 0, 0) : 0;
}

/* The type of a term. SELF receives the term itself as a value. */
static Value infer(E *e, Ref r, const Scope *s, bool checked, Value *self) {
    if (r & REF_INDEX) {
        Value x = *(s->last - (r & ~REF_INDEX));
        if (!x) return give_up(e);
        if (self) *self = x;
        return type_of(e, x);
    }
    const Flat *f = flat(e, r);
    switch (f->op) {
    case L_SORT: case L_CONST: case L_NAT: case L_STRING: case L_BYTES: {
        Value v = eval(e, r, s->last, s->map);
        if (self) *self = v;
        return v ? type_of(e, v) : 0;
    }
    case L_APP: case L_PI: case L_LAM: case L_LET: case L_PROJ: break;
    default: return give_up(e);
    }
    Value known = closure(e, V_LATER, f, s->last, s->map, false);
    if (!known) return 0;
    if (self) *self = known;
    if (N(e, known)->type && (!checked || (N(e, known)->flags & VF_CHECKED))) return N(e, known)->type;
    if (!work(e)) return 0;
    uint32_t top = e->top, bounds = e->bounds;
    Value out = 0;
    if (f->op == L_APP) out = infer_call(e, f, s, checked);
    else if (f->op == L_PROJ) out = infer_field(e, f, s, checked);
    else if (f->op == L_PI) out = infer_product(e, f, s, checked);
    else if (f->op == L_LAM) out = infer_function(e, f, s, checked);
    else if (!checked || (type_level(e, f->ref[0], s, true) &&
                          check(e, f->ref[1], s, f->ref[0], s->last, s->map, NULL))) {
        Value x = later_of(e, f->ref[1], s, f->ref[0], s->last, s->map);
        Scope in;
        if (x && open_scope(e, &in, f, s->last, s->map, 1)) {
            add(&in, x);
            out = infer(e, f->body, &in, checked, NULL);
        }
    }
    e->top = top;
    e->bounds = bounds;
    if (!out || e->stop) return 0;
    N(e, known)->type = out;
    if (checked) N(e, known)->flags |= VF_CHECKED;
    return out;
}

/* Functions and local definitions, whose bodies stand below more binders. */
static bool check_open(E *e, const Flat *f, const Scope *s, Ref want, const Value *row, LeanTerm at) {
    uint32_t top = e->top, bounds = e->bounds;
    bool ok = false;
    Scope in;
    Telescope p;
    if (!work(e)) return false;
    if (f->op == L_LET) {
        if (!type_level(e, f->ref[0], s, true) || !check(e, f->ref[1], s, f->ref[0], s->last, s->map, NULL)) goto done;
        Value x = later_of(e, f->ref[1], s, f->ref[0], s->last, s->map);
        if (!x || !open_scope(e, &in, f, s->last, s->map, 1)) goto done;
        add(&in, x);
        ok = check(e, f->body, &in, want, row, at, NULL);
        goto done;
    }
    if (!open_scope(e, &in, f, s->last, s->map, f->count) || !telescope_text(e, &p, want, row, at, f->count)) goto done;
    for (uint32_t i = 0; i < f->count; ++i) {
        if (!telescope_ready(e, &p, f->count - i)) goto done;
        Value d = later(e, telescope_domain(&p), p.s.last, p.s.map);
        if (!d) goto done;
        if (!agrees(e, f->ref[i], in.last, in.map, d)) {
            Value have = eval(e, f->ref[i], in.last, in.map);
            if (!have || !type_level(e, f->ref[i], &in, true) || !conv(e, have, d)) goto done;
        }
        Value x = fresh(e, d);
        if (!x) goto done;
        add(&in, x);
        telescope_next(&p, x);
    }
    if (p.f->op == L_PI) ok = check(e, f->body, &in, telescope_part(&p), p.s.last, p.s.map, NULL);
    else {
        Value rest = telescope_rest(e, &p);
        ok = rest && check(e, f->body, &in, REF_INDEX, &rest, 0, NULL);
    }
done:
    e->top = top;
    e->bounds = bounds;
    return ok && !e->stop;
}

/* Has the term the type WANT, which stands with its own values? */
static bool check(E *e, Ref r, const Scope *s, Ref want, const Value *row, LeanTerm at, Value *self) {
    if (!(r & REF_INDEX)) {
        const Flat *f = flat(e, r);
        if (f->op == L_LAM || f->op == L_LET) return check_open(e, f, s, want, row, at);
    }
    Value have = infer(e, r, s, true, self);
    return have && fits(e, want, row, at, have);
}

/* ---- the engine in its kernel ------------------------------------------- */

void lean_values_free(LeanKernel *k) {
    E *e = k->values;
    if (!e) return;
    free(e->node);
    free(e->item);
    free(e->slot);
    drop_numbers(e);
    free(e->number);
    free(e->flat_room[0]);
    free(e->flat_room[1]);
    free(e);
    k->values = NULL;
}

/* The values name terms. They go when the numbers of the terms do: those of a
 * wave, or all if RENUMBERED. */
void lean_values_forget(LeanKernel *k, bool renumbered) {
    E *e = k->values;
    if (!e) return;
    e->collection = UINT64_MAX;
    e->renumbered |= renumbered;
}

static E *engine(LeanKernel *k) {
    E *e = k->values;
    if (!e) {
        if (k->kind || !(e = calloc(1, sizeof *e))) return NULL;
        e->k = k;
        e->terms = k->terms;
        e->collection = UINT64_MAX;
        k->values = e;
        e->node = malloc((size_t)VALUE_NODES * sizeof *e->node);
        e->item = malloc((size_t)VALUE_ITEMS * sizeof *e->item);
        for (int i = 0; i < 2; ++i) e->flat_room[i] = malloc((size_t)FLAT_ROOM * sizeof **e->flat_room);
        e->renumbered = true;
    }
    if (!e->node || !e->item || !e->flat_room[0] || !e->flat_room[1]) return NULL;
    if (e->collection != k->terms->collections || e->count > VALUE_KEEP ||
        e->flat_used[0] > FLAT_KEEP || e->flat_used[1] > FLAT_KEEP) {
        if (e->collection != UINT64_MAX && e->collection != k->terms->collections) e->renumbered = true;
        e->node[0] = (ValueNode){0};
        e->count = 1;
        e->items = 0;
        ++e->age;
        drop_numbers(e);
        for (int i = !e->renumbered && e->flat_used[0] <= FLAT_KEEP; i < 2; ++i) {
            e->flat_used[i] = 0;
            memset(e->flats[i], 0, sizeof e->flats[i]);
        }
        e->renumbered = false;
        e->base = k->terms->base_nodes;
        memset(e->level, 0, sizeof e->level);
        memset(e->constant, 0, sizeof e->constant);
        memset(e->spelled, 0, sizeof e->spelled);
        memset(e->pair, 0, sizeof e->pair);
        if (e->slots) memset(e->slot, 0, e->slots * sizeof *e->slot);
        else if (!more_slots(e)) return NULL;
        e->collection = k->terms->collections;
    }
    e->top = 1;
    e->bounds = 0;
    e->stop = false;
    return e;
}

enum { VALUE_WORK = 1 << 20 };

/* Is this closed term a type, and in which universe? */
bool lean_value_formation(LeanKernel *k, LeanTerm type, LeanTerm *level) {
    E *e = engine(k);
    if (!e) return false;
    Scope s = {e->scope, 0, 0};
    LeanAttempt a = lean_begin_attempt(k, VALUE_WORK);
    LeanTerm u = type_level(e, type, &s, true);
    if (lean_end_attempt(k, a) || e->stop || k->status != LEAN_ACCEPT || !u) return false;
    *level = u;
    return true;
}

/* Has this closed term this type, which is known to be one? */
bool lean_value_check(LeanKernel *k, LeanTerm term, LeanTerm type) {
    E *e = engine(k);
    if (!e) return false;
    Scope s = {e->scope, 0, 0};
    LeanAttempt a = lean_begin_attempt(k, VALUE_WORK);
    bool ok = check(e, term, &s, type, e->scope, 0, NULL);
    return !lean_end_attempt(k, a) && ok && !e->stop && k->status == LEAN_ACCEPT;
}
