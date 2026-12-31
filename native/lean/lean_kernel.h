#ifndef CETTA_LEAN_KERNEL_H
#define CETTA_LEAN_KERNEL_H

/* Lean expressions live in the host's immutable term store. A product,
 * lambda or let contains an actual scoped body. Universe parameters are
 * names, distinct from the ordinary variables bound in expressions. */
#include "lean_history.h"
#include "native/mam/cetta_mam_place_head.h"
#include "native/mam/cetta_mam_spine_order.h"
#include "native/tcalc/tcalc_binder.h"
#include "native/tcalc/tcalc_cursor.h"
#include "native/tcalc/tcalc_pool.h"
#include "native/tcalc/tcalc_term_memo.h"

typedef TcTerm LeanTerm;
typedef uint32_t LeanProof;

typedef enum {
    L_NONE, L_VAR, L_SORT, L_CONST, L_APP, L_LAM, L_PI, L_LET, L_PROJ,
    L_NAT, L_STRING, L_BYTES, L_ZERO, L_SUCC, L_MAX, L_IMAX, L_PARAM, L_NAME,
    L_NUMBER, L_SCOPE, L_TAGS
} LeanTag;

/* An export format determines a declaration language. Releases using
 * the same language can expose different recursor heads. */
typedef enum {
    LEAN_RECORD_DATA_OR_LARGE, /* a data instance or an admitted motive universe */
    LEAN_RECORD_LARGE,     /* the recursor has a motive universe */
    LEAN_RECORD_DECLARED   /* both computation and eta are declared */
} LeanRecordElimination;

typedef struct {
    const char *format;
    /* An inductive type declares what its values may be used for, and the
     * declaration is checked. Otherwise the type itself decides, at each use. */
    bool declares_features;
    /* The quotient of a proposition is a type. */
    bool quotient_is_data;
    /* A recursor can inspect a proof by reducing its major premise.
     * Quotient elimination has its own rule. */
    bool evaluates_proof_major;
    /* The checked value of a theorem is visible to an elimination. */
    bool reveals_theorems;
    LeanRecordElimination record_elimination;
    /* Arrays of bytes have literals. */
    bool has_byte_arrays;
    /* Eta for partial eliminators and types with unit-like fields. */
    bool extended_eta;
} LeanVersion;

const LeanVersion *lean_export_version(const char *format, const char *release);
const LeanVersion *lean_version(const char *format);

/* What a family may be used for. */
enum {
    LEAN_IMPREDICATIVE = 1,  /* a proposition with fields in any universe */
    LEAN_K = 2,              /* its recursor needs no constructor */
    LEAN_PROJECTIONS = 4,    /* each field can be projected */
    LEAN_ETA = 8,            /* each value is the constructor at its fields */
    LEAN_LARGE = 16          /* it eliminates into every universe */
};

typedef enum {
    LD_DEF, LD_THM, LD_OPAQUE, LD_AXIOM, LD_FAMILY, LD_CTOR, LD_REC, LD_QUOT
} LeanDeclKind;

typedef struct {
    LeanTerm constructor, value;
    uint32_t fields;
    /* A consumer may request the full typed equation computed at
     * admission. These two terms never come from the export. */
    LeanTerm lhs, type;
} LeanEquation;

/* The height of a definition suggests which side of a comparison to
 * unfold first. Lean keeps it in 32 bits. An abbreviation precedes every
 * other definition. */
#define LEAN_ABBREVIATION (UINT64_C(1) << 32)

typedef struct {
    LeanDeclKind kind;
    LeanTerm name, params, type, value;
    LeanTerm family, members, ctors, field_levels;
    /* The level of the sort a family lives in, which the type need not show. */
    LeanTerm level;
    /* For each field of a constructor, zero if nothing after it mentions it. */
    LeanTerm field_uses;
    uint32_t num_params, indices, fields, ordinal, nested, motives, minors;
    uint32_t lam_arity, pi_arity;
    LeanTerm lam_body, body_head;
    uint64_t height, prop_args;
    unsigned features;
    bool recursive, reflexive, singleton, hidden, visible_data, on_record;
    unsigned arithmetic;
    LeanTerm radix;
    /* A selector with a trailing argument retains the sequence domain
     * F.{us} A for its universe vector and its exact parameter slot. */
    struct { LeanTerm constructor; uint32_t arity; LeanTerm sequence; } lookup;
    uint32_t rule_count;
    LeanEquation *rules;
    const TcStoredTerm *stored;
} LeanDecl;

static inline const LeanEquation *lean_method(const LeanDecl *rec, LeanTerm ctor) {
    for (uint32_t j = 0; j < rec->rule_count; ++j)
        if (rec->rules[j].constructor == ctor) return rec->rules + j;
    return NULL;
}

typedef struct {
    LeanDecl *decls;
    uint32_t families, constructors, recursors, size;
} LeanBlock;

/* Typing has target type B. Conversion relates A and B at well-formed
 * occurrences. An application of conversion to a typing always carries
 * the typing proof as well. Premises refer only to earlier nodes. */
typedef enum {
    LT_VAR, LT_SORT, LT_CONST, LT_PI, LT_LAM, LT_APP, LT_SPINE, LT_CONV, LT_LET,
    LT_PROJ, LT_WEAKEN, LT_CONTEXT, LT_LITERAL, LE_REFL, LE_WEAKEN, LE_SYMM, LE_TRANS, LE_SORT, LE_CONST,
    LE_APP, LE_PI, LE_LAM, LE_PROJ, LE_BETA, LE_ZETA, LE_LOOKUP,
    LE_DELTA, LE_IRREL, LE_ETA, LE_FIELD, LE_IOTA, LE_QUOT,
    LE_STRUCT, LE_LITERAL, LE_COMPUTE, LE_OFFSET, LE_OBSERVE, LE_CONTEXT, LE_UNIQUE, LE_SUSPENDED, LE_COUNT
} LeanJustification;

enum { LE_FORWARD = 1, LE_BACKWARD = 2 };

/* Application premises type the function and then each argument in order.
 * LT_APP keeps up to three arguments inline. For a longer prefix LT_SPINE
 * holds the offset and length of the complete sequence in the graph's
 * input array. No other step needs space for a wide sequence. */
enum {
    LEAN_PREMISES = 4, LEAN_ARGUMENTS = LEAN_PREMISES - 1,
    LEAN_OBSERVED_SPINE = 6, LEAN_SPINE = 24
};

typedef struct {
    /* A direction records which endpoint's formation suffices to
     * establish the other. It is determined by the checker. */
    uint8_t why, directions;
    LeanTerm context, a, b;
    /* A verdict-only graph repurposes this payload for the local
     * support and inverse of the conclusion. It cannot export evidence. */
    LeanProof premise[LEAN_PREMISES];
} LeanStep;

typedef struct {
    const TcTerms *terms;
    const LeanVersion *version;
    size_t declarations;
    LeanTerm parameters;
    const LeanStep *nodes;
    size_t count;
    LeanProof root;
    const LeanProof *inputs;
    size_t input_count;
} LeanEvidence;

typedef struct {
    uint64_t *masks;
    size_t count, capacity;
    uint32_t *indices;
    size_t used, room;
} LeanReads;

enum { LEAN_POSITIVE_SLOTS = 16384, LEAN_LEVEL_KEYS = 4096, LEAN_HEAD_PLANS = 2048 };
/* The source judgment belongs to this graph. Its type is the literal
 * product at the actual universes, before applying term arguments. */
enum { LEAN_DOMAIN_SLOTS = 1024 };
typedef struct LeanFilling LeanFilling;
typedef struct {
    uint32_t stamp;
    LeanTerm type;
    LeanProof source;
    uint8_t count, depth;
    bool hidden;
    uint64_t support;
} LeanDomainFormation;
_Static_assert(LEAN_SPINE <= UINT8_MAX && 2 * LEAN_SPINE < 61, "domain support bounds");

/* Syntax only. The key names the source and its exact universe
 * assignment in the same pinned view. Term arguments and checked
 * transitions do not belong to this plan. */
typedef struct {
    CettaMamPlace key;
    uint32_t stamp;
    LeanTerm body, tail, projection;
    uint8_t take, count, captures, body_only;
    CettaMamPlaceOperand operands[CETTA_MAM_FORWARD_ARGS + 1];
} LeanHeadPlan;
typedef struct {
    uint32_t stamp;
    LeanTerm params, levels, key;
    uint8_t changed_mask;
} LeanLevelKey;
typedef struct {
    uint32_t stamp;
    LeanProof id;
    bool unfold, forcing, hidden;
} LeanTransition;

typedef struct {
    const void *owner;
    TcTerms *terms;
    const LeanVersion *version;
    CettaLeanProfile policy;
    LeanTerm parameters, name, statement, value;
    LeanDeclKind member_kind;
    bool hidden;
    uint64_t collection;
    size_t declarations, checked, before;
    uint64_t work_before;
    bool active, reusable;
    LeanTransition transitions[LEAN_POSITIVE_SLOTS];
    LeanLevelKey maps[LEAN_LEVEL_KEYS];
    LeanHeadPlan plans[LEAN_HEAD_PLANS];
    bool forming_domain;
    LeanDomainFormation formed[LEAN_DOMAIN_SLOTS];
    /* Parent links only, valid while this term view is pinned. */
    CettaMamSpines scopes;
} LeanPositiveHistory;

typedef struct {
    LeanStep *nodes;
    const LeanStep *replay;
    size_t size, capacity;
    LeanProof formation, witness;
    TcTermMemo inferred, weak, head, reusable, unshifted, place_closed;
    TcTripleMemo compared;
    LeanPositiveHistory *history;
    uint32_t stamp;
    bool weak_dirty, support_only, place_admitted;
    /* A failed comparison remembers its residual pair, never a proof.
     * Only the admission boundary can decide if this pair mattered. */
    TcTripleMemo blocked;
    /* The work spent on a comparison that ran out of its allowance. */
    TcTripleMemo unfinished;
    LeanReads reads;
    LeanProof *inputs;
    size_t input_count, input_room;
    const LeanProof *replay_inputs;
    size_t replay_count;
} LeanGraph;

typedef enum { LEAN_NO_LIMIT, LEAN_SPENT, LEAN_TOO_LARGE } LeanLimit;

/* What this kernel has accepted before, by content (frontend/facts.c). */
typedef struct LeanFacts LeanFacts;
struct LeanFacts {
    bool (*known)(LeanFacts *, const LeanDecl *);
};

typedef struct {
    TcTerms *terms;
    TcBinder *binder;
    LeanTerm tags[L_TAGS], nil, zero, prop, anonymous;
    LeanTag *kind;
    size_t kinds;
    LeanTerm nat, nat_zero, nat_succ, boolean, yes, no;
    LeanTerm string, string_of_list, list, cons, nil_ctor, character, char_of_nat;
    LeanTerm eq, quot[4];
    LeanTerm byte_array, byte_size, byte_get, byte, byte_of_nat, array_of_list;
    const LeanVersion *version;
    uint8_t quot_seen;
    LeanTerm parameters;
    LeanTerm param_mask_for;
    uint8_t param_allowed_mask;
    LeanTerm tracked_params[6];
    LeanDecl *decls;
    size_t count, capacity;
    TcTermMemo names, levels, instances, valid, head_cache, positions, extents;
    LeanGraph graph;
    struct LeanPausedGraphs *paused;
    struct LeanEvaluation *evaluation;
    struct LeanExpansion *expanding;
    struct LeanPlaceState *place_state;
    bool borrowed_terms, retain_equations, group_products, retain_history;
    CettaLeanProfile policy;
    LeanVerdict status;
    const char *reason;
    LeanTerm conflict;
    uint64_t remaining, work, proofs;
    uint64_t spine_gen;
    struct { LeanTerm call, head; uint32_t arity; } spine_l1[8];
    uint32_t inst_walk;
    /* What terms become under a level map. KEY is the tuple of the map, and the rows
     * live as long as the terms keep their numbers. */
    struct { LeanTerm term, key, out; uint32_t walk; } *inst_rows;
    uint64_t decl_cache_gen;
    struct { LeanTerm name; uint32_t index; } *decl_cache;
    uint64_t rollback_gen;
    uint32_t base_inst_gen;
    struct { LeanTerm t, params, levels, out; uint32_t gen; } *base_inst;
    /* The allowance of a search that may be given up, how many of
     * them are under way, and how many ended by budget truncation. */
    uint64_t attempt;
    uint64_t attempt_truncations;
    uint32_t attempts;
    uint32_t unfold_probes;
    LeanLimit limit;
    bool checking_equations, support_only, verdict_only, default_work;
    /* The numeral or truth value that the last observation ended with. */
    LeanTerm observed;
    /* Why nothing is known about a declaration, the first such one in
     * a document. The document goes on without it being settled, because
     * a later declaration can still be wrong. */
    bool document;
    LeanFacts *facts; /* the record, if this kernel keeps one */
    const char *doubt;
    unsigned skipped_literals; /* Missing literal types declared outside the logic. */
    /* Does the declaration refer to a constant that is hidden, that is,
     * one that is opaque or an axiom or itself refers to such a one? */
    bool hidden;
    size_t line, checked;
    uintptr_t stack_anchor;
    size_t stack_budget;
    size_t stack_hard;
    /* On a worker, the call that its caller stops when the evaluator asks. */
    struct CettaDeepCall *call;
    /* Optional worker-only hooks used during parallel-prefix waves (NULL/false on master). */
    void *wave_neg_footprint;
    const void *wave_cancel;
    bool wave_aborted;
    bool wave_worker;
    bool wave_field_level_miss;
    FILE *trace;
    FILE *receipt_log;
    struct LeanValues *values;
} LeanKernel;

typedef struct {
    size_t collections, peak_terms, max_work_line, max_proofs_line;
    uint64_t max_work, max_proofs;
    LeanTerm max_work_name;
    size_t waves_par, items_par, waves_serial, items_serial, wave_barriers;
    size_t wave_workers, waves_fallback;
    uint64_t wave_wall_us;
    size_t region_batches, region_items, region_resets;
    uint64_t region_nodes_dropped, region_peak_nodes, region_wall_us;
} LeanReadStats;

/* A session owns its admitted prefix. Names, expression indices and
 * levels in the input reader are local to each new export. */
const char *lean_decl_kind(LeanDeclKind);

struct LeanHistory {
    LeanKernel kernel;
    LeanTerm *roots;
    size_t size, capacity, start;
    size_t pinned, collect_at;
    LeanTerm attempted;
    uint64_t budget, total_work;
    /* Only a verdict is wanted. */
    bool checking;
    bool per_declaration;
    char digest[65];
    double elapsed_ms;
    LeanReadStats stats;
    TcRootPrefix *prefix;
};

bool lean_history_open(LeanHistory *, const CettaLeanCliOpts *);
void lean_history_close(LeanHistory *);
void lean_history_print_stats(FILE *, const LeanHistory *);
const LeanDecl *lean_history_root(LeanHistory *, const char *);
typedef struct {
    TcTermMemo seen;
    LeanTerm *todo;
    size_t size, capacity;
} LeanReferences;

bool lean_collect(const LeanKernel *, LeanReferences *, LeanTerm, bool transitive);
void lean_references_free(LeanReferences *);
/* The decimal digits of a natural number, in SMALL unless it is large. */
const char *lean_digits(const LeanKernel *, LeanTerm number, char small[24], size_t *length);

bool lean_fail(LeanKernel *, LeanVerdict, const char *);
bool lean_tick_slow(LeanKernel *, uintptr_t frame, bool ticked);
void lean_set_stack_limits(LeanKernel *k, uintptr_t anchor, size_t total_bytes);
bool lean_stack_hop(LeanKernel *k, void (*fn)(void *), void *arg);
static inline __attribute__((always_inline)) bool lean_stack_low(const LeanKernel *k) {
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    size_t used = here < k->stack_anchor ? k->stack_anchor - here : here - k->stack_anchor;
    return __builtin_expect(k->stack_budget != 0 && used > k->stack_budget, 0);
}
static inline __attribute__((always_inline)) bool lean_tick(LeanKernel *k) {
    if (__builtin_expect(k->status != LEAN_ACCEPT || !k->remaining, 0))
        return lean_tick_slow(k, (uintptr_t)__builtin_frame_address(0), false);
    k->remaining -= (k->remaining != UINT64_MAX);
    uint64_t w = ++k->work;
    if (__builtin_expect((w & 63u) == 0, 0))
        return lean_tick_slow(k, (uintptr_t)__builtin_frame_address(0), true);
    return true;
}
/* A search can end without an answer because its allowance is spent, or
 * at another limit, such as the size of a numeral. */
bool lean_give_up(LeanKernel *, LeanLimit, const char *);
enum { LEAN_ATTEMPT = 4096 };
bool lean_reserve(LeanKernel *, void **, size_t *capacity, size_t need, size_t width);
/* A kernel owns its terms unless it is given those of another one. Then
 * evidence from there can be replayed here, and neither may recycle a
 * term as long as the other exists. */
bool lean_init(LeanKernel *, const CettaLeanCliOpts *);
bool lean_init_shared(LeanKernel *, const CettaLeanCliOpts *, TcTerms *);
void lean_destroy(LeanKernel *);
void lean_start_value(LeanKernel *, const LeanDecl *);
void lean_finish_value(LeanKernel *, const LeanDecl *);
void lean_graph_free(LeanGraph *);
void lean_release_scratch(LeanKernel *);
void lean_place_free(LeanKernel *);
void lean_place_invalidate_base(LeanKernel *);
void lean_reset_wave_scratch(LeanKernel *, bool clear_decl);
void lean_end_evaluation(LeanKernel *);
bool lean_put_grow(LeanKernel *, TcTermMemo *, uint64_t key, uint32_t value);
static inline __attribute__((always_inline)) bool lean_put(LeanKernel *k, TcTermMemo *map,
                                                           uint64_t key, uint32_t value) {
    if (__builtin_expect(!value, 0)) return false;
    if (__builtin_expect(map->used * 2u >= map->capacity, 0))
        return lean_put_grow(k, map, key, value);
    TcTermEntry *slot = tc_memo_slot(map->slots, map->capacity, key);
    if (!slot->value) ++map->used;
    *slot = (TcTermEntry){key, value};
    return true;
}
static inline uint64_t lean_key(uint32_t a, uint32_t b) {
    return ((uint64_t)a << 32) | b;
}
static inline __attribute__((always_inline)) LeanTerm part(const LeanKernel *k, LeanTerm x, uint32_t i) {
    return tc_item_at(k->terms, x, i);
}
static inline __attribute__((always_inline)) uint32_t width(const LeanKernel *k, LeanTerm x) {
    return x && x < tc_total_nodes(k->terms) ? tc_length_fast(k->terms, x) : 0;
}
static inline __attribute__((always_inline)) LeanTag tag(const LeanKernel *k, LeanTerm x) {
    LeanTerm head = tc_first_item(k->terms, x);
    if (__builtin_expect(k->kind == NULL, 1)) return head < L_TAGS ? (LeanTag)head : L_NONE;
    return head < k->kinds ? k->kind[head] : L_NONE;
}
static inline __attribute__((always_inline)) uint32_t index_of(const LeanKernel *k, LeanTerm x) {
    return (uint32_t)tc_scalar_at(k->terms, x);
}
static inline __attribute__((always_inline)) LeanTerm first(const LeanKernel *k, LeanTerm x) { return part(k, x, 1); }
static inline __attribute__((always_inline)) LeanTerm second(const LeanKernel *k, LeanTerm x) { return part(k, x, 2); }
static inline __attribute__((always_inline)) LeanTerm third(const LeanKernel *k, LeanTerm x) { return part(k, x, 3); }
static inline __attribute__((always_inline)) LeanTerm domain(const LeanKernel *k, LeanTerm x) { return first(k, x); }
static inline __attribute__((always_inline)) LeanTerm body_of(const LeanKernel *k, LeanTerm x) {
    return first(k, part(k, x, tag(k, x) == L_LET ? 3 : 2));
}
static inline LeanTerm lean_term(LeanKernel *k, LeanTerm t) {
    if (!t) lean_fail(k, LEAN_RESOURCE, "term allocation");
    return t;
}
static inline LeanTerm lean_vector(LeanKernel *k, const LeanTerm *items, uint32_t n) {
    return lean_term(k, tc_expression(k->terms, items, n));
}
#define LEAN_TUPLE(k, ...) lean_vector(k, (const LeanTerm[]){__VA_ARGS__}, \
    (uint32_t)(sizeof((const LeanTerm[]){__VA_ARGS__}) / sizeof(LeanTerm)))
#define LEAN_NODE(k, op, ...) LEAN_TUPLE(k, (k)->tags[op], __VA_ARGS__)
static inline LeanTerm small(LeanKernel *k, uint32_t n) {
    return lean_term(k, tc_integer(k->terms, n));
}
static inline LeanTerm var(LeanKernel *k, uint32_t i) {
    return LEAN_NODE(k, L_VAR, small(k, i));
}
static inline LeanTerm sort(LeanKernel *k, LeanTerm u) { return LEAN_NODE(k, L_SORT, u); }
static inline LeanTerm succ(LeanKernel *k, LeanTerm u) { return LEAN_NODE(k, L_SUCC, u); }
static inline LeanTerm constant(LeanKernel *k, LeanTerm name, LeanTerm levels) {
    return LEAN_NODE(k, L_CONST, name, levels);
}
static inline LeanTerm app(LeanKernel *k, LeanTerm f, LeanTerm x) {
    return LEAN_NODE(k, L_APP, f, x);
}
static inline LeanTerm bind_term(LeanKernel *k, LeanTerm body) {
    return lean_term(k, tc_binding_form(k->terms, TC_BINDER_LAMBDA, &body, 1));
}
static inline LeanTerm pi(LeanKernel *k, LeanTerm a, LeanTerm b) {
    return LEAN_NODE(k, L_PI, a, bind_term(k, b));
}
static inline LeanTerm lam(LeanKernel *k, LeanTerm a, LeanTerm b) {
    return LEAN_NODE(k, L_LAM, a, bind_term(k, b));
}
static inline __attribute__((always_inline)) bool lean_is_closed(const LeanKernel *k, LeanTerm x) {
    if (__builtin_expect(!x || x >= tc_total_nodes(k->terms), 0)) return false;
    const TcNode *n = tc_node_fast(k->terms, x);
    if (__builtin_expect((n->binder_flags & 8u) != 0, 1))
        return !(n->binder_flags & 4u) && n->loose == 0;
    return tc_locally_closed(k->terms, x) == TC_DECIDED_ADMITTED;
}
static inline LeanTerm lean_open(LeanKernel *k, LeanTerm f, LeanTerm x) {
    return lean_term(k, tc_binder_substitute(k->binder, body_of(k, f), x));
}
/* Count only the original binders. A function supplied by the caller
 * gets its own beta step if more arguments follow. */
static inline uint32_t lean_lambda_prefix(const LeanKernel *k, LeanTerm f, uint32_t n,
                                          LeanTerm *body) {
    uint32_t count = 0;
    while (count < n && tag(k, f) == L_LAM) {
        f = body_of(k, f);
        ++count;
    }
    if (body) *body = f;
    return count;
}
static inline LeanTerm lift(LeanKernel *k, LeanTerm x, uint32_t n) {
    if (!n || lean_is_closed(k, x)) return x;
    return lean_term(k, tc_binder_shift(k->binder, x, n));
}
static inline LeanTerm extend(LeanKernel *k, LeanTerm ctx, LeanTerm type) {
    return LEAN_NODE(k, L_SCOPE, ctx, type);
}
static inline LeanTerm define_local(LeanKernel *k, LeanTerm ctx, LeanTerm type, LeanTerm value) {
    return LEAN_NODE(k, L_SCOPE, ctx, type, value);
}
/* Two variables of one type, beneath a context. */
static inline LeanTerm extend_twice(LeanKernel *k, LeanTerm ctx, LeanTerm type) {
    return extend(k, extend(k, ctx, type), lean_term(k, tc_binder_shift(k->binder, type, 1)));
}
static inline LeanTerm projection(LeanKernel *k, LeanTerm name, uint32_t i, LeanTerm object) {
    return LEAN_NODE(k, L_PROJ, name, small(k, i), object);
}
void lean_wave_note_neg_read(const LeanKernel *k, LeanTerm name);
bool lean_wave_cancelled(const LeanKernel *k);
bool lean_check_value_decl(LeanKernel *k, const LeanDecl *d);
bool lean_post_install_def(LeanKernel *k, LeanDecl *installed);

enum { LEAN_DECL_CACHE = 16384, LEAN_INST_ROWS = 65536, LEAN_BASE_INST_CACHE = 4096 };
static inline const LeanDecl *lean_find(const LeanKernel *k, LeanTerm name) {
    if (__builtin_expect(k->decl_cache != NULL && k->decl_cache_gen == k->terms->collections, 1)) {
        unsigned slot = (name ^ (name >> 5)) & (LEAN_DECL_CACHE - 1u);
        if (k->decl_cache[slot].name == name) {
            uint32_t idx = k->decl_cache[slot].index;
            if (idx && idx <= k->count && k->decls[idx - 1].name == name)
                return &k->decls[idx - 1];
        }
    }
    uint32_t i = tc_memo_get(&k->names, name);
    if (!i || i > k->count || k->decls[i - 1].name != name) {
        if (__builtin_expect(k->wave_neg_footprint != NULL, 0))
            lean_wave_note_neg_read(k, name);
        return NULL;
    }
    if (k->decl_cache && k->decl_cache_gen == k->terms->collections) {
        unsigned slot = (name ^ (name >> 5)) & (LEAN_DECL_CACHE - 1u);
        k->decl_cache[slot].name = name;
        k->decl_cache[slot].index = i;
    }
    return &k->decls[i - 1];
}
/* A nested recursor has equations from the new block, but its major
 * premise can belong to an earlier family. The equations may fire only
 * if that family too permits computation. */
static inline bool lean_recursor_computes(const LeanKernel *k, const LeanDecl *rec) {
    if (!rec || rec->kind != LD_REC || !rec->rule_count) return false;
    if (!k->version->declares_features) return true;
    const LeanDecl *major = lean_find(k, rec->family);
    return major && major->kind == LD_FAMILY && (major->features & LEAN_LARGE);
}
static inline const LeanStep *lean_step(const LeanKernel *k, LeanProof id) {
    const LeanStep *nodes = k->graph.replay ? k->graph.replay : k->graph.nodes;
    return id && id <= k->graph.size ? &nodes[id-1] : NULL;
}
static inline __attribute__((always_inline)) bool lean_fuse_closed_weaken(const LeanKernel *k) {
    return k->retain_history && !k->trace && !k->retain_equations;
}
static inline __attribute__((always_inline)) bool lean_step_in_ctx(
        const LeanKernel *k, const LeanStep *p, LeanTerm ctx) {
    return p->context == ctx ||
           (lean_fuse_closed_weaken(k) &&
            p->context == k->nil && lean_is_closed(k, p->a) && lean_is_closed(k, p->b));
}
static inline LeanTerm result(const LeanKernel *k, LeanProof id) {
    const LeanStep *step = lean_step(k, id);
    return step ? step->b : 0;
}

/* Bit 31 tags memo entries recorded while k->hidden was true. */
#define LEAN_MEMO_HIDDEN (UINT32_C(1) << 31)
static inline LeanProof lean_memo_get(const LeanKernel *k, const TcTermMemo *m, uint64_t key) {
    uint32_t v = tc_memo_get(m, key);
    if (!v) return 0;
    if ((v & LEAN_MEMO_HIDDEN) && !k->hidden) return 0;
    return v & ~LEAN_MEMO_HIDDEN;
}
/* A caller can use this result immediately while the graph is unchanged.
 * A nonzero context records a lookup even when its answer is absent. */
typedef struct { LeanTerm context; LeanProof answer; } LeanTypingLookup;
static inline LeanTypingLookup lean_lookup_typing(const LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (g != k->nil && lean_fuse_closed_weaken(k) && lean_is_closed(k, a)) g = k->nil;
    return (LeanTypingLookup){g, lean_memo_get(k, &k->graph.inferred, lean_key(g, a))};
}
static inline bool lean_memo_put(LeanKernel *k, TcTermMemo *m, uint64_t key, LeanProof p) {
    return lean_put(k, m, key, p | (k->hidden ? LEAN_MEMO_HIDDEN : 0u));
}
static inline LeanProof lean_triple_get(const LeanKernel *k, const TcTripleMemo *m,
                                        LeanTerm g, LeanTerm a, LeanTerm b) {
    uint32_t v = tc_triple_get(m, g, a, b);
    if (!v) return 0;
    if ((v & LEAN_MEMO_HIDDEN) && !k->hidden) return 0;
    return v & ~LEAN_MEMO_HIDDEN;
}
static inline bool lean_triple_put_raw(LeanKernel *k, TcTripleMemo *m,
                                       LeanTerm g, LeanTerm a, LeanTerm b, uint32_t v) {
    return tc_triple_put(m, g, a, b, v) || lean_fail(k, LEAN_RESOURCE, "memo table");
}
static inline bool lean_triple_put(LeanKernel *k, TcTripleMemo *m,
                                   LeanTerm g, LeanTerm a, LeanTerm b, LeanProof p) {
    return lean_triple_put_raw(k, m, g, a, b, p | (k->hidden ? LEAN_MEMO_HIDDEN : 0u));
}

/* A private opening used while constructing a telescope. It can only be
 * installed after every such occurrence has been abstracted. */
static inline LeanTerm local_name(LeanKernel *k, uint32_t i) {
    LeanTerm id = small(k, i);
    return lean_term(k, tc_binding_form(k->terms, TC_BINDER_NAME, &id, 1));
}
static inline LeanTerm abstract_as(LeanKernel *k, LeanTag op, LeanTerm x,
                                   LeanTerm a, LeanTerm b) {
    LeanTerm fn = b ? lean_term(k, tc_binder_capture(k->terms, &x, 1, b)) : 0;
    return fn ? LEAN_NODE(k, op, a, fn) : 0;
}
static inline LeanTerm forall(LeanKernel *k, LeanTerm x, LeanTerm a, LeanTerm b) {
    return abstract_as(k, L_PI, x, a, b);
}
static inline LeanTerm arrow(LeanKernel *k, LeanTerm a, LeanTerm b) {
    return pi(k, a, lift(k, b, 1));
}
static inline LeanTerm mono(LeanKernel *k, LeanTerm name) {
    return constant(k, name, k->nil);
}
static inline LeanTerm app2(LeanKernel *k, LeanTerm f, LeanTerm a, LeanTerm b) {
    return app(k, app(k, f, a), b);
}
static inline LeanTerm app3(LeanKernel *k, LeanTerm f, LeanTerm a, LeanTerm b, LeanTerm c) {
    return app(k, app2(k, f, a, b), c);
}

LeanTerm lean_name(LeanKernel *, const char *);
LeanTerm lean_suffix(LeanKernel *, LeanTerm, const char *);
LeanTerm lean_lookup(LeanKernel *, LeanTerm context, uint32_t index, bool value);
LeanTerm lean_apply(LeanKernel *, LeanTerm function, const LeanTerm *xs, uint32_t n);
static inline __attribute__((always_inline)) LeanTerm lean_spine(LeanKernel *k, LeanTerm a, uint32_t *argc) {
    if (tag(k, a) != L_APP) { *argc = 0; return a; }
    LeanTerm f = first(k, a);
    if (tag(k, f) != L_APP) { *argc = 1; return f; }
    if (__builtin_expect(k->spine_gen == k->terms->collections, 1)) {
        unsigned idx = (a ^ (a >> 4)) & 7u;
        if (k->spine_l1[idx].call == a) {
            *argc = k->spine_l1[idx].arity;
            return k->spine_l1[idx].head;
        }
    } else {
        for (unsigned j = 0; j < 8; ++j) k->spine_l1[j].call = 0;
        k->spine_gen = k->terms->collections;
    }
    LeanTerm h = tc_binder_spine(k->binder, k->tags[L_APP], a, argc);
    unsigned idx = (a ^ (a >> 4)) & 7u;
    k->spine_l1[idx].call = a;
    k->spine_l1[idx].head = h;
    k->spine_l1[idx].arity = *argc;
    return h;
}
void lean_arguments(const LeanKernel *, LeanTerm application, LeanTerm *out, uint32_t count);
LeanTerm lean_arg(const LeanKernel *, LeanTerm application, uint32_t from_right);
LeanTerm lean_instantiate(LeanKernel *, LeanTerm expr, LeanTerm params, LeanTerm levels);
LeanTerm lean_container_type(LeanKernel *, const LeanDecl *, LeanTerm levels);
LeanTerm lean_rebuild_max(LeanKernel *, LeanTag, LeanTerm, LeanTerm);
bool lean_well_scoped(LeanKernel *, LeanTerm);
bool lean_level_le(LeanKernel *, LeanTerm, LeanTerm);
bool lean_level_eq(LeanKernel *, LeanTerm, LeanTerm);
bool lean_levels_eq(LeanKernel *, LeanTerm, LeanTerm);
bool lean_level_positive(LeanKernel *, LeanTerm);
bool lean_level_nonzero(LeanKernel *, LeanTerm);
LeanTerm lean_product_level(LeanKernel *, LeanTerm, LeanTerm);
bool lean_install(LeanKernel *, const LeanDecl *);
void lean_restore(LeanKernel *, size_t count, uint8_t quot_seen);
void lean_reset_graph(LeanKernel *, LeanTerm parameters);
void lean_begin(LeanKernel *, LeanTerm parameters);
bool lean_admit(LeanKernel *, LeanBlock *);
/* Keep the sequential opening order when a client observes full
 * proof rows, explicit work cuts or the diagnostic trace. */
static inline bool lean_default_history(const LeanKernel *k) {
    return k->default_work && k->support_only && k->retain_history && !k->trace && !k->retain_equations;
}
static inline bool lean_project_fields(const LeanKernel *k) {
    return lean_default_history(k) && !k->checking_equations && !k->attempts;
}
/* Simultaneously open count earlier binders and mark the fields
 * read by body. names is an outermost-first row, or NULL for the
 * identity. reads[0..count-first) accumulates the marks. */
LeanTerm lean_field_image(LeanKernel *k, LeanTerm body, const LeanTerm *names,
                           uint32_t first, uint32_t count, LeanTerm *reads);
bool lean_inductive(LeanKernel *, LeanBlock *);
bool lean_inductive_wave(LeanKernel *k, LeanBlock *block, bool *hidden_fam_out,
                         bool *hidden_rest_out, bool *mismatch_out,
                         LeanTerm *ctor_field_levels_out, uint32_t ctor_cap);
bool lean_quotient_record(LeanKernel *, const LeanDecl *);
bool lean_quotient_name(const LeanKernel *, LeanTerm name);

LeanProof lean_infer(LeanKernel *, LeanTerm ctx, LeanTerm term);
LeanTypingLookup lean_filling_lookup(const LeanFilling *);
LeanProof lean_check_domain(LeanKernel *, LeanTerm context, LeanTerm term, LeanTerm expected,
                            const LeanFilling *, unsigned depth);
LeanProof lean_filled_cast(LeanKernel *, LeanTerm context, LeanProof subject, LeanProof change,
                           const LeanFilling *, unsigned depth);
LeanProof lean_check(LeanKernel *, LeanTerm ctx, LeanTerm term, LeanTerm type);
LeanProof lean_expose(LeanKernel *, LeanProof typing, LeanTag);
LeanProof lean_compare(LeanKernel *, LeanTerm ctx, LeanTerm a, LeanTerm b);
LeanProof lean_whnf(LeanKernel *, LeanTerm ctx, LeanTerm term);
LeanProof lean_head_step(LeanKernel *, LeanTerm, LeanTerm, bool, LeanTerm *);
LeanProof lean_cast(LeanKernel *, LeanProof typing, LeanProof comparison);
const LeanDecl *lean_reference(LeanKernel *, LeanTerm name);
LeanProof lean_issue(LeanKernel *, LeanStep);
const LeanProof *lean_inputs(const LeanKernel *, const LeanStep *, unsigned *limit);
/* Trusted LCF single-compute primitive constructors (owned by lean_evidence.c). */
LeanProof lean_mk_var(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_sort(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_const(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_literal(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_pi(LeanKernel *, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body);
LeanProof lean_mk_lam(LeanKernel *, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body);
LeanProof lean_mk_lam_at(LeanKernel *, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof body,
                         LeanTerm expected);
LeanProof lean_mk_let(LeanKernel *, LeanTerm g, LeanTerm a, LeanProof dom, LeanProof val, LeanProof body);
LeanProof lean_mk_conv(LeanKernel *, LeanProof p, LeanProof eq, LeanProof formed);
LeanProof lean_mk_weaken(LeanKernel *, LeanTerm g, LeanProof root, bool is_conv);
LeanProof lean_mk_sort_eq(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b);
LeanProof lean_mk_const_eq(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b);
LeanProof lean_mk_app_eq(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof p, LeanProof q);
/* The search borrows one spine in each term. The outermost edge
 * comes first. The proof at an edge compares its two arguments. */
typedef struct {
    LeanTerm left, right;
    LeanProof proof;
    bool open;
} LeanComparedEdge;
typedef struct {
    const LeanKernel *owner;
    uint64_t collection;
    LeanTerm parameters;
    uint32_t stamp;
} LeanSpineScope;
static inline LeanSpineScope lean_spine_scope(const LeanKernel *k) {
    return (LeanSpineScope){k, k->terms->collections, k->parameters, k->graph.stamp};
}
LeanProof lean_mk_spine_eq(LeanKernel *, LeanTerm, LeanSpineScope, LeanProof,
                           const LeanComparedEdge *, unsigned);
LeanProof lean_mk_binder_eq(LeanKernel *, LeanJustification why, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof p, LeanProof q);
LeanProof lean_mk_proj_eq(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof obj);
LeanProof lean_mk_beta(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_zeta(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_delta(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_lookup(LeanKernel *, LeanTerm g, LeanTerm a);
LeanProof lean_mk_irrel(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b, LeanProof p, LeanProof q, LeanProof eq, LeanProof prop);
LeanProof lean_mk_computation(LeanKernel *, LeanJustification step, LeanTerm g, LeanTerm a, LeanProof p, LeanProof q);
LeanProof lean_build_application(LeanKernel *, LeanTerm g, LeanTerm a, unsigned limit,
                                 LeanProof (*check_arg)(LeanKernel *, LeanTerm, LeanTerm, LeanTerm),
                                 void (*on_fail)(LeanKernel *, LeanTerm, LeanTerm, unsigned));
LeanProof lean_application(LeanKernel *, LeanTerm context, LeanTerm call, LeanTerm type,
                           const LeanProof *inputs, unsigned count);
LeanProof lean_reuse_typing(LeanKernel *, LeanTerm context, LeanTerm term);
LeanProof lean_reuse_conversion(LeanKernel *, LeanTerm context, LeanTerm a, LeanTerm b);
bool lean_remember_typing(LeanKernel *, LeanTerm context, LeanTerm term, LeanProof);
LeanProof lean_refl(LeanKernel *, LeanTerm, LeanTerm);
LeanProof lean_symm(LeanKernel *, LeanProof);
LeanProof lean_trans(LeanKernel *, LeanProof, LeanProof);
LeanProof lean_observation(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
bool lean_observe(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanTerm lean_observed_number(LeanKernel *, LeanTerm ctx, LeanTerm expr);
bool lean_decides_bool(LeanKernel *, LeanTerm ctx, LeanTerm expr);
static inline const LeanDecl *lean_root_decl(LeanKernel *k, LeanTerm a) {
    LeanTag op = tag(k, a);
    if (op == L_CONST) return lean_find(k, first(k, a));
    if (op != L_APP) return NULL;
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    return tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
}
bool lean_data_family(LeanKernel *, const LeanDecl *);
/* Restrict strict major evaluation to an ordinary data recursor.
 * The typed evaluator handles nested families, K, proof majors,
 * quotients and any revision-specific elimination rules. */
static inline bool lean_strict_recursor(LeanKernel *k, const LeanDecl *d, LeanTerm call,
                                        unsigned available, unsigned *arity) {
    if (!d || d->kind != LD_REC || !lean_recursor_computes(k, d) ||
        tag(k, call) != L_CONST || first(k, call) != d->name ||
        d->singleton || d->nested || d->indices || d->motives != 1 || d->minors != d->rule_count ||
        width(k, d->members) != 1 || part(k, d->members, 0) != d->family ||
        width(k, d->params) != width(k, second(k, call))) return false;
    uint64_t need = (uint64_t)d->num_params + d->motives + d->minors + d->indices + 1;
    if (need > available) return false;
    const LeanDecl *family = lean_find(k, d->family);
    if (!family || family->nested || family->indices || (family->features & LEAN_K) ||
        family->num_params != d->num_params ||
        !lean_data_family(k, family)) return false;
    *arity = (unsigned)need;
    return true;
}
bool lean_validate(LeanKernel *, const LeanStep *);
bool lean_justify(LeanKernel *, LeanProof, LeanTerm ctx, LeanTerm source, LeanTerm type);
LeanEvidence lean_evidence(const LeanKernel *, LeanProof);
bool lean_replay(LeanKernel *, const LeanEvidence *, LeanTerm ctx, LeanTerm source, LeanTerm type);

bool lean_projectable(LeanKernel *, const LeanDecl *family, const LeanDecl *ctor, LeanTerm levels);
bool lean_gives_proofs_only(LeanKernel *, LeanTerm level);
LeanTerm lean_theorem_body(LeanKernel *, LeanTerm);
LeanProof lean_field_head(LeanKernel *, LeanTerm, LeanTerm, LeanTerm *);
LeanTerm lean_major_level(LeanKernel *, const LeanDecl *rec, LeanTerm levels);
bool lean_eliminates_proof(LeanKernel *, const LeanDecl *rec, LeanTerm levels);
bool lean_record_elimination(LeanKernel *, const LeanDecl *rec, LeanTerm levels);
LeanTerm lean_constructor_type(LeanKernel *, LeanTerm type, LeanTerm name, uint32_t index);
LeanTerm lean_specialize(LeanKernel *, LeanTerm product, LeanTerm value, bool *dependent);
uint32_t lean_last_mentioned(LeanKernel *, const LeanDecl *ctor, uint32_t field);
LeanTerm lean_field_type(LeanKernel *, LeanTerm object, LeanTerm type, LeanTerm name, uint32_t index,
                         uint32_t *dependency);
LeanTerm lean_suspended_head(LeanKernel *, LeanTerm, bool full);
LeanProof lean_suspended_contraction_mode(LeanKernel *, LeanTerm, LeanTerm, bool full);
LeanProof lean_suspended_contraction(LeanKernel *, LeanTerm, LeanTerm);
bool lean_ordinary_path(LeanKernel *, LeanTerm, LeanTerm, LeanTerm);
LeanTerm lean_unfold(LeanKernel *, LeanTerm);
LeanTerm lean_beta(LeanKernel *, LeanTerm application);
LeanTerm lean_open_arguments(LeanKernel *, LeanTerm function, LeanTerm arguments);
LeanTerm lean_reduct(LeanKernel *, LeanJustification, LeanTerm context, LeanTerm source,
                      LeanProof premise, LeanProof equality);
LeanTerm lean_literal_type(LeanKernel *, LeanTerm source);
LeanTerm lean_literal_payload(LeanKernel *, LeanTerm source);
bool lean_encoding_check(LeanKernel *, LeanTerm source, LeanTerm *from, LeanTerm *to);
LeanProof lean_encoding_proof(LeanKernel *, LeanTerm source);
bool lean_natural_operation(LeanKernel *, const LeanDecl *, uint32_t);
bool lean_equality_installed(LeanKernel *);
bool lean_is_addition(LeanKernel *, LeanTerm);
LeanTerm lean_natural_reduce(LeanKernel *, LeanTerm source, bool expand);
bool lean_closed(LeanKernel *, LeanTerm);
bool lean_diagnose(LeanKernel *, LeanTerm term, LeanTerm expected);
bool lean_formation(LeanKernel *, LeanTerm, LeanTerm *, LeanProof *);
bool lean_place_formation(LeanKernel *, LeanTerm, LeanTerm *);
bool lean_value_formation(LeanKernel *, LeanTerm type, LeanTerm *level);
bool lean_value_check(LeanKernel *, LeanTerm term, LeanTerm type);
void lean_values_forget(LeanKernel *, bool renumbered);
void lean_values_free(LeanKernel *);
bool lean_place_check(LeanKernel *, LeanTerm, LeanTerm);
bool lean_place_active(const LeanKernel *);
LeanTerm lean_place_infer_in_scope(LeanKernel *, LeanTerm g, LeanTerm term);
bool lean_place_form_in_scope(LeanKernel *, LeanTerm g, LeanTerm type, LeanTerm *level_out);
LeanTerm lean_place_known_type(const LeanKernel *, LeanTerm g, LeanTerm term);
LeanProof lean_mk_place_irrel(LeanKernel *, LeanTerm g, LeanTerm a, LeanTerm b);
LeanTerm lean_converted(const LeanKernel *, LeanProof, LeanTerm ctx, LeanTerm a);
LeanTerm lean_level_of(LeanKernel *, LeanTerm ctx, LeanTerm type, LeanProof *);
bool lean_has_type(LeanKernel *, LeanTerm ctx, LeanTerm term, LeanTerm type);
bool lean_agree(LeanKernel *, LeanTerm ctx, LeanTerm a, LeanTerm b);
LeanTerm lean_value(LeanKernel *, LeanTerm ctx, LeanTerm a);
void lean_recognize_arithmetic(LeanKernel *, LeanDecl *);
void lean_recognize_lookup(LeanKernel *, LeanDecl *);
bool lean_may_recognize_def(const LeanKernel *, const LeanDecl *);
int cetta_lean_check_export(const char *, const CettaLeanCliOpts *);
#endif
