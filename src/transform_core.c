#include "transform_core.h"

#include "checked.h"
#include "eval.h"
#include "match.h"
#include "native/tcalc/tcalc_find.h"
#include "native_query.h"
#include "parser.h"
#include "petta_program.h"
#include "petta_semantics.h"
#include "search_machine.h"
#include "shared_transition.h"
#include "space_match_scan.h"
#include "state_cell.h"
#include "stats.h"
#include "symbol.h"
#include "term_equality.h"
#include "term_parts.h"
#include "space_parts.h"
#include "term_universe.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* CETTA_TRANSFORM_TRACE=1 reports each native step on stderr. */
static bool transform_trace(void) {
    static _Thread_local int trace = -1;
    if (trace < 0) {
        const char *setting = getenv("CETTA_TRANSFORM_TRACE");
        trace = setting && strcmp(setting, "1") == 0;
    }
    return trace != 0;
}

static bool transform_cursor_reference(void) {
    static _Thread_local int reference = -1;
    if (reference < 0) {
        const char *setting = getenv("CETTA_TRANSFORM_CURSOR_REFERENCE");
        reference = setting && strcmp(setting, "1") == 0;
    }
    return reference != 0;
}

/* ── The plan ──────────────────────────────────────────────────────────── */

enum {
    TF_HEAD_PUBLIC_2 = 1u << 0,
    TF_HEAD_PUBLIC_3 = 1u << 1,
    TF_HEAD_PUBLIC_4 = 1u << 2,
    TF_HEAD_NATIVE_2 = 1u << 3,
    TF_HEAD_NATIVE_3 = 1u << 4,
    TF_HEAD_NATIVE_4 = 1u << 5,
    TF_HEAD_RUN_4 = 1u << 6,
    TF_HEAD_NAME = 1u << 7,
    /* of the library waiting, with one argument, two, or some */
    TF_HEAD_WAITS_1 = 1u << 8,
    TF_HEAD_WAITS_2 = 1u << 9,
    TF_HEAD_WAITS_SOME = 1u << 10,
    TF_HEAD_WAITS = TF_HEAD_WAITS_1 | TF_HEAD_WAITS_2 | TF_HEAD_WAITS_SOME,
};

typedef struct {
    SymbolId head;
    uint32_t mask;
} TransformHeadMemo;

typedef struct {
    const SymbolTable *owner;
    uint64_t owner_id;
    SymbolId ids[CETTA_TRANSFORM_NAMES];
    TransformHeadMemo recent[16];
} TransformNameCache;

static void transform_name_cache_reset(TransformNameCache *cache) {
    memset(cache, 0, sizeof(*cache));
    cache->ids[CETTA_TRANSFORM_NAME_TRANSFORM] = atom_symbol_literal_id("transform");
    cache->ids[CETTA_TRANSFORM_NAME_SPLIT] = atom_symbol_literal_id("tf:split");
    cache->ids[CETTA_TRANSFORM_NAME_PROPOSE] = atom_symbol_literal_id("tf:propose");
    cache->ids[CETTA_TRANSFORM_NAME_FIRE] = atom_symbol_literal_id("tf:fire");
    cache->ids[CETTA_TRANSFORM_NAME_FIRE_INTO] = atom_symbol_literal_id("tf:fire-into");
    cache->ids[CETTA_TRANSFORM_NAME_RUN] = atom_symbol_literal_id("tf:run");
    cache->ids[CETTA_TRANSFORM_NAME_SATURATE] = atom_symbol_literal_id("saturate");
    cache->ids[CETTA_TRANSFORM_NAME_POSITIVE_CLOSURE] = atom_symbol_literal_id("tf:saturate");
    cache->ids[CETTA_TRANSFORM_NAME_PREPARE_VIEW] = atom_symbol_literal_id("tf:prepare-view");
    cache->ids[CETTA_TRANSFORM_NAME_AWAIT] = atom_symbol_literal_id("await");
    cache->ids[CETTA_TRANSFORM_NAME_WHENEVER] = atom_symbol_literal_id("whenever");
    cache->ids[CETTA_TRANSFORM_NAME_CHOOSE] = atom_symbol_literal_id("choose");
    cache->ids[CETTA_TRANSFORM_NAME_ELSE] = atom_symbol_literal_id("else");
    cache->ids[CETTA_TRANSFORM_NAME_WAITING] = atom_symbol_literal_id("waiting");
    cache->ids[CETTA_TRANSFORM_NAME_PAR] = atom_symbol_literal_id("par");
    cache->ids[CETTA_TRANSFORM_NAME_WAKE] = atom_symbol_literal_id("tf:wake");
    cache->owner = g_symbols;
    cache->owner_id = g_symbols->instance_id;
}

static inline __attribute__((always_inline)) TransformNameCache *
transform_name_cache(void) {
    /* Ids and their classifications belong to one table incarnation. */
    static _Thread_local TransformNameCache cache;
    if (!g_symbols)
        return NULL;
    if (cache.owner != g_symbols || cache.owner_id != g_symbols->instance_id)
        transform_name_cache_reset(&cache);
    return &cache;
}

static uint32_t transform_head_classify_slow(TransformNameCache *cache,
                                             SymbolId head) {
    /* Apart from a few public names the family begins with t. */
    const char *spelling = symbol_bytes(g_symbols, head);
    if (!spelling || (spelling[0] != 't' && !strchr("sawcep", spelling[0])))
        return 0u;
    uint32_t mask = 0u;
    for (size_t i = 0u; i < sizeof(cache->ids)/sizeof(*cache->ids) && mask == 0u; i++) {
        if (head != cache->ids[i])
            continue;
        mask = TF_HEAD_NAME;
        switch ((CettaTransformName)i) {
        case CETTA_TRANSFORM_NAME_TRANSFORM:
            mask |= TF_HEAD_PUBLIC_3 | TF_HEAD_PUBLIC_4;
            break;
        case CETTA_TRANSFORM_NAME_SPLIT:
        case CETTA_TRANSFORM_NAME_PREPARE_VIEW:
            mask |= TF_HEAD_PUBLIC_2 | TF_HEAD_NATIVE_2;
            break;
        case CETTA_TRANSFORM_NAME_PROPOSE:
        case CETTA_TRANSFORM_NAME_SATURATE:
        case CETTA_TRANSFORM_NAME_POSITIVE_CLOSURE:
            mask |= TF_HEAD_PUBLIC_3 | TF_HEAD_NATIVE_3;
            break;
        case CETTA_TRANSFORM_NAME_FIRE:
            mask |= TF_HEAD_PUBLIC_3 | TF_HEAD_NATIVE_3;
            break;
        case CETTA_TRANSFORM_NAME_FIRE_INTO:
            mask |= TF_HEAD_PUBLIC_4 | TF_HEAD_NATIVE_4;
            break;
        case CETTA_TRANSFORM_NAME_RUN:
            mask |= TF_HEAD_PUBLIC_4 | TF_HEAD_NATIVE_4 | TF_HEAD_RUN_4;
            break;
        case CETTA_TRANSFORM_NAME_AWAIT:
        case CETTA_TRANSFORM_NAME_WHENEVER:
        case CETTA_TRANSFORM_NAME_WAITING:
            mask |= TF_HEAD_WAITS_1;
            break;
        case CETTA_TRANSFORM_NAME_ELSE:
        case CETTA_TRANSFORM_NAME_WAKE:
            mask |= TF_HEAD_WAITS_2;
            break;
        case CETTA_TRANSFORM_NAME_CHOOSE:
        case CETTA_TRANSFORM_NAME_PAR:
            mask |= TF_HEAD_WAITS_SOME;
            break;
        case CETTA_TRANSFORM_NAMES:
            break;
        }
    }
    return mask;
}

static inline __attribute__((always_inline)) uint32_t
transform_head_mask(SymbolId head) {
    TransformNameCache *cache = transform_name_cache();
    if (!cache)
        return 0u;
    TransformHeadMemo *memo = &cache->recent[head & 15u];
    if (memo->head != head) {
        *memo = (TransformHeadMemo){
            head, transform_head_classify_slow(cache, head)};
        if (memo->mask == 0u)
            symbol_table_add_flags(g_symbols, head,
                                   CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME);
    }
    return memo->mask;
}

SymbolId cetta_transform_name_id(CettaTransformName name) {
    TransformNameCache *cache = transform_name_cache();
    return cache && name >= CETTA_TRANSFORM_NAME_TRANSFORM &&
           name < CETTA_TRANSFORM_NAMES
        ? cache->ids[name] : SYMBOL_ID_NONE;
}

bool cetta_transform_waiting_names;

static bool transform_waits(uint32_t mask) {
    return (mask & TF_HEAD_WAITS) != 0u && cetta_library_waiting_imported &&
        cetta_library_waiting_imported();
}

static bool transform_waits_at(uint32_t mask, CettaExprLen arity) {
    uint32_t taken = arity == 0u ? 0u : TF_HEAD_WAITS_SOME |
        (arity == 1u ? TF_HEAD_WAITS_1 : arity == 2u ? TF_HEAD_WAITS_2 : 0u);
    return (mask & taken) != 0u && transform_waits(mask);
}

bool cetta_transform_waits_head_slow(SymbolId head, CettaExprLen arity) {
    return head != SYMBOL_ID_NONE && !symbol_id_is_builtin(head) &&
        transform_waits_at(transform_head_mask(head), arity);
}

bool cetta_transform_waits_name(SymbolId head) {
    return cetta_transform_waiting_names && head != SYMBOL_ID_NONE &&
        !symbol_id_is_builtin(head) && transform_waits(transform_head_mask(head));
}

bool cetta_transform_call_head_slow(SymbolId head, CettaExprLen arity) {
    uint32_t mask = transform_head_mask(head);
    if (mask & TF_HEAD_WAITS)
        return transform_waits_at(mask, arity);
    return arity >= 2u && arity <= 4u &&
        (mask & (TF_HEAD_PUBLIC_2 << (arity - 2u))) != 0u;
}

bool cetta_transform_native_call_head_slow(SymbolId head, CettaExprLen arity) {
    uint32_t mask = transform_head_mask(head);
    if (mask & TF_HEAD_WAITS)
        return transform_waits_at(mask, arity);
    return arity >= 2u && arity <= 4u &&
        (mask & (TF_HEAD_NATIVE_2 << (arity - 2u))) != 0u;
}

bool cetta_transform_run_call_head_slow(SymbolId head, CettaExprLen arity) {
    return arity == 4u &&
        (transform_head_mask(head) & TF_HEAD_RUN_4) != 0u;
}

bool cetta_transform_name_head_slow(SymbolId head) {
    uint32_t mask = transform_head_mask(head);
    return (mask & TF_HEAD_WAITS) != 0u ? transform_waits(mask)
                                        : (mask & TF_HEAD_NAME) != 0u;
}

typedef enum {
    TF_READ = 0,
    TF_TAKE,
    TF_ABSENT,
    TF_UNIQUE,
    TF_COLLECT,
    TF_LET,
    TF_CALL,           /* selected service answer for the admission protocol */
    TF_NAMED,          /* one observation in the PeTTa named-state registry */
    TF_STATE,          /* an observed immutable image of a managed cell */
    TF_PROGRAM,        /* the equations and declarations of another program */
    TF_MEMORY,         /* the answers that functions remember */
    TF_PROBE,          /* a service read, retained until publication */
    TF_AS,             /* a branch's pattern unified with the atom its proposal matched */
    TF_EDIT,           /* a footprint's take of a part: the stored atom it is
                        * in is edited where it stands (transform_core.h,
                        * parts) */
} TfKind;

typedef enum {
    TF_LET_UNGUIDED,
    TF_LET_OPEN_CALL,
    TF_LET_CLOSED_ONE,
    TF_LET_CLOSED_MANY,
    TF_LET_INTEGER_TEST,
} TfLetChoice;

typedef struct {
    TfKind kind;
    TfKind access;     /* TF_READ or TF_TAKE: how a matched atom is used */
    Atom *space_ref;   /* as the conjunct names it */
    Space *space;
    Atom *pattern;     /* the matched pattern, or a let's pattern */
    bool joint;        /* absent, unique, collect of (, p1 ... pn): joint matches */
    bool exact;        /* a branch's read or take of the atom its proposal
                        * matched: it meets the stored atoms that are that
                        * atom, not those the atom unifies with */
    TfLetChoice choice;
    bool own;          /* the row of the waiting rule that fires (TfPlan.rule) */
    /* A read or take of (part:match P [A]) (PART): PATTERN is P, matched at
     * any part of a stored atom, EXPRESSION is A, or NULL, and, guided
     * (exact), GUIDE is (tf:part ATOM PATH), the stored atom and the path its
     * proposal met. */
    bool part;
    union {
        Atom *collection; /* collect: the collection pattern */
        Atom *preferred;  /* explicit tf:let-first operand */
        AtomId row;       /* own: which atom of its space */
        Atom *answer;     /* selected let: (ordinal (value instantiated-call)) */
        Atom *guide;      /* stored witness, or (tf:part ATOM PATH) for a part */
    };
    Atom *expression;  /* let: the code; a part: its address pattern */
    Atom *open;        /* let, once known: the variables of its code that the
                        * rest of the rule names (tf_open_variables) */
    bool tested;       /* let, in the plan of one firing: it has refused atoms of
                        * an `all` unasked (TfPretest) */
} TfConjunct;

typedef struct {
    TfConjunct *items;
    size_t len, cap;
    size_t kernel_len; /* conjuncts before the first `all` */
    size_t propose_len;/* conjuncts before the first `all` or `once` */
    bool has_all;
    bool has_bound;    /* an `all` or a `once` met: propose_len is set */
    bool has_let;
    bool full_guide;    /* explicit proposal, including its selected calls */
    bool has_parts;    /* a read or take of parts */
    Atom *default_space; /* the space a conjunct that names none reads */
    const TfConjunct *rule; /* the row of the waiting rule that fires, which
                             * each firing takes or reads before all else */
    RuleMemory *memory; /* of its firings that take nothing, if there can be */
} TfPlan;

typedef enum {
    TF_MODE_PLAIN = 0,
    TF_MODE_READ,
    TF_MODE_TAKE,
    TF_MODE_ABSENT,
    TF_MODE_UNIQUE,
    TF_MODE_COLLECT,
    TF_MODE_ALL,
    TF_MODE_ONCE,
    TF_MODE_AS,
    TF_MODE_LET,
    TF_MODE_LET_FIRST,
} TfMode;

/* tf:mode: an expression headed by a mode word; anything else is a pattern. */
static TfMode tf_mode(Atom *c) {
    if (!c || c->kind != ATOM_EXPR || c->expr.len == 0u)
        return TF_MODE_PLAIN;
    Atom *head = c->expr.elems[0];
    if (head->kind != ATOM_SYMBOL)
        return TF_MODE_PLAIN;
    static const struct { const char *name; TfMode mode; } words[] = {
        {"read", TF_MODE_READ}, {"take", TF_MODE_TAKE},
        {"absent", TF_MODE_ABSENT}, {"unique", TF_MODE_UNIQUE},
        {"collect", TF_MODE_COLLECT}, {"all", TF_MODE_ALL}, {"once", TF_MODE_ONCE},
        {"let", TF_MODE_LET}, {"tf:let-first", TF_MODE_LET_FIRST},
        {"tf:as", TF_MODE_AS},
    };
    for (size_t i = 0u; i < sizeof(words) / sizeof(words[0]); i++)
        if (atom_is_symbol(head, words[i].name))
            return words[i].mode;
    return TF_MODE_PLAIN;
}

static bool tf_is_comma(Atom *x) {
    return x && x->kind == ATOM_EXPR && x->expr.len > 0u &&
           atom_is_symbol(x->expr.elems[0], ",");
}

typedef struct {
    const CettaTransformHost *host;
    Atom *default_space;
} TfPlanner;

typedef struct {
    Arena *arena;
    Atom *entries;
    CettaExprLen next;
} TfGuide;

static Atom *tf_locate_in(Atom *c);

static Atom *tf_guide_entry(TfGuide *guide) {
    if (guide->next == guide->entries->expr.len)
        return NULL;
    Atom *entry = guide->entries->expr.elems[guide->next++];
    return entry->kind == ATOM_EXPR && entry->expr.len == 3u ? entry : NULL;
}

static bool tf_plan_push(TfPlan *plan, TfConjunct conjunct) {
    if (plan->len == plan->cap) {
        size_t cap = plan->cap ? plan->cap * 2u : 8u;
        TfConjunct *items = cetta_realloc(plan->items, cap * sizeof(*items));
        if (!items)
            return false;
        plan->items = items;
        plan->cap = cap;
    }
    plan->items[plan->len++] = conjunct;
    return true;
}

/* tf:locate for a read, take or plain conjunct: its access, space and pattern. */
/* A proposal's guide names the transform's own space `tf:here`
 * (tf_proposal_atom); a guided conjunct that says so reads that space. */
static bool tf_is_here(Atom *space_ref) {
    return atom_is_symbol_id(space_ref, atom_symbol_literal_id("tf:here"));
}

static bool tf_locate(const TfPlanner *planner, Atom *c, TfKind *access,
                      Atom **space_ref, Atom **pattern) {
    TfMode mode = tf_mode(c);
    if (mode == TF_MODE_PLAIN) {
        *access = TF_READ;
        *space_ref = planner->default_space;
        *pattern = c;
        return true;
    }
    if (mode != TF_MODE_READ && mode != TF_MODE_TAKE && mode != TF_MODE_ABSENT)
        return false;
    *access = mode == TF_MODE_TAKE ? TF_TAKE : TF_READ;
    if (c->expr.len == 3u) {
        *space_ref = tf_is_here(c->expr.elems[1]) ? planner->default_space
                                                  : c->expr.elems[1];
        *pattern = c->expr.elems[2];
        return true;
    }
    if (c->expr.len == 2u) {
        *space_ref = planner->default_space;
        *pattern = c->expr.elems[1];
        return true;
    }
    return false;
}

/* A condition's pattern: a pattern, or (, p1 ... pn) with n > 0 parts none of
 * which is itself headed by `,`, whose joint matches the condition ranges
 * over. */
static bool tf_joint_readable(TfConjunct *conjunct) {
    Atom *p = conjunct->pattern;
    conjunct->joint = tf_is_comma(p);
    if (!conjunct->joint)
        return true;
    if (p->expr.len < 2u)
        return false;
    for (CettaExprLen i = 1u; i < p->expr.len; i++)
        if (tf_is_comma(p->expr.elems[i]))
            return false;
    return true;
}

/* (part:match P) or (part:match P A): the module part's pattern of a read
 * or a take of parts. */
static bool tf_part_match_pattern(const Atom *p) {
    return p && p->kind == ATOM_EXPR &&
           (p->expr.len == 2u || p->expr.len == 3u) &&
           atom_is_symbol(p->expr.elems[0], "part:match");
}

/* CONJUNCT's pattern read as one of parts, where the session imported the
 * module part. */
static bool tf_part_pattern(const TfPlanner *planner, TfConjunct *conjunct) {
    Atom *p = conjunct->pattern;
    if (!planner->host->parts || !tf_part_match_pattern(p))
        return false;
    conjunct->part = true;
    conjunct->pattern = p->expr.elems[1];
    conjunct->expression = p->expr.len == 3u ? p->expr.elems[2] : NULL;
    return true;
}

/* (tf:part ATOM PATH): a guide's entry for a part, the stored atom it is
 * in and its path. */
static bool tf_part_guide(Atom *where, Atom **whole_out, Atom **path_out) {
    if (!where || where->kind != ATOM_EXPR || where->expr.len != 3u ||
        !atom_is_symbol(where->expr.elems[0], "tf:part") ||
        where->expr.elems[2]->kind != ATOM_EXPR)
        return false;
    *whole_out = where->expr.elems[1];
    *path_out = where->expr.elems[2];
    return true;
}

/* The next occurrence of SCAN.  One that its source has not ready is waited
 * for: a plan that may have to wait holds no space (tf_plan_holds). */
static inline SpaceMatchScanStep tf_scan_next(SpaceMatchScan *scan,
                                              SpaceMatchScanOccurrence *occurrence) {
    SpaceMatchScanStep step = space_match_scan_next_occurrence(scan, occurrence);
    while (__builtin_expect(step == SPACE_MATCH_SCAN_WAITS, 0) &&
           space_match_scan_wait(scan))
        step = space_match_scan_next_occurrence(scan, occurrence);
    return step;
}

/* A take in PeTTa finds, of the atoms that fit, the one that has been there
 * longest.  Whoever only reads takes them in the order they are found. */
static inline SpaceMatchScanOrder tf_scan_order(const CettaTransformHost *host,
                                                const TfConjunct *c) {
    return c && c->access == TF_TAKE &&
           host->dialect == CETTA_TRANSFORM_DIALECT_PETTA
        ? SPACE_MATCH_SCAN_ARRIVAL_ORDER : SPACE_MATCH_SCAN_INDEX_ORDER;
}

static bool tf_resolve(const TfPlanner *planner, TfConjunct *conjunct) {
    conjunct->space = NULL;
    /* Cache a pure lookup only. A space may be supplied or rebound by an
     * earlier let; errors belong at that conjunct, after earlier effects. */
    (void)planner->host->resolve_space(planner->host->context,
                                      conjunct->space_ref, &conjunct->space);
    return true;
}

/* The library's walk, flattened: an `all` or a `once` splices its inner
 * conjuncts, and the first `all` ends the kernel.  The library has read the
 * sources already, so a read or take of a pattern headed by `,` is an atom a
 * branch accesses exactly, matched structurally here; an absent, unique or
 * collect of one ranges over its joint matches (tf_each_joint). */
static bool tf_plan_list(const TfPlanner *planner, TfPlan *plan,
                         Atom **conjuncts, size_t len) {
    plan->default_space = planner->default_space;
    for (size_t i = 0u; i < len; i++) {
        Atom *c = conjuncts[i];
        TfConjunct conjunct = {0};
        TfMode mode = tf_mode(c);
        switch (mode) {
        case TF_MODE_ONCE:
        case TF_MODE_ALL: {
            if (c->expr.len != 2u)
                return false;
            /* `once` splices its inner conjuncts into the firing's own: the
             * firing commits the first candidate that validates.  `all`
             * also ends the kernel. */
            if (mode == TF_MODE_ALL && !plan->has_all) {
                plan->has_all = true;
                plan->kernel_len = plan->len;
            }
            /* A proposal is the kernel's match up to the first `all` or
             * `once` (tf:once and tf:all in the propose phase). */
            if (!plan->has_bound) {
                plan->has_bound = true;
                plan->propose_len = plan->len;
            }
            /* tf:conjuncts of the inner sources */
            Atom *inner = c->expr.elems[1];
            bool spliced;
            if (inner->kind == ATOM_EXPR && inner->expr.len == 0u)
                spliced = true;
            else if (tf_is_comma(inner))
                spliced = tf_plan_list(planner, plan, inner->expr.elems + 1,
                                       inner->expr.len - 1u);
            else
                spliced = tf_plan_list(planner, plan, &inner, 1u);
            if (!spliced)
                return false;
            continue;
        }
        case TF_MODE_AS:
            /* (tf:as P A): written by the library, not by programs */
            if (c->expr.len != 3u)
                return false;
            conjunct.kind = TF_AS;
            conjunct.pattern = c->expr.elems[1];
            conjunct.expression = c->expr.elems[2];
            /* The library writes it after the read or take of the atom
             * itself, which is then an access of exactly that atom. */
            if (plan->len != 0u) {
                TfConjunct *before = &plan->items[plan->len - 1u];
                if ((before->kind == TF_READ || before->kind == TF_TAKE) &&
                    !before->joint &&
                    atom_eq(before->pattern, conjunct.expression))
                    before->exact = true;
            }
            break;
        case TF_MODE_LET:
        case TF_MODE_LET_FIRST: {
            bool guided = mode == TF_MODE_LET_FIRST;
            if (c->expr.len != (guided ? 4u : 3u))
                return false;
            conjunct.kind = TF_LET;
            conjunct.preferred = guided ? c->expr.elems[1] : NULL;
            conjunct.pattern = c->expr.elems[guided ? 2u : 1u];
            conjunct.expression = c->expr.elems[guided ? 3u : 2u];
            plan->has_let = true;
            break;
        }
        case TF_MODE_UNIQUE:
        case TF_MODE_COLLECT: {
            bool collect = mode == TF_MODE_COLLECT;
            if (c->expr.len != (collect ? 3u : 2u))
                return false;
            Atom *inner = c->expr.elems[1];
            TfMode inner_mode = tf_mode(inner);
            if (inner_mode != TF_MODE_PLAIN && inner_mode != TF_MODE_READ &&
                inner_mode != TF_MODE_TAKE)
                return false;
            conjunct.kind = collect ? TF_COLLECT : TF_UNIQUE;
            conjunct.collection = collect ? c->expr.elems[2] : NULL;
            if (!tf_locate(planner, inner, &conjunct.access,
                           &conjunct.space_ref, &conjunct.pattern) ||
                !tf_joint_readable(&conjunct) ||
                !tf_resolve(planner, &conjunct))
                return false;
            break;
        }
        case TF_MODE_ABSENT:
            conjunct.kind = TF_ABSENT;
            if (!tf_locate(planner, c, &conjunct.access, &conjunct.space_ref,
                           &conjunct.pattern) ||
                !tf_joint_readable(&conjunct) ||
                !tf_resolve(planner, &conjunct))
                return false;
            conjunct.access = TF_READ;
            break;
        case TF_MODE_PLAIN:
        case TF_MODE_READ:
        case TF_MODE_TAKE:
            if (!tf_locate(planner, c, &conjunct.access, &conjunct.space_ref,
                           &conjunct.pattern) ||
                !tf_resolve(planner, &conjunct))
                return false;
            conjunct.kind = conjunct.access;
            if (tf_part_pattern(planner, &conjunct)) {
                /* Opening a stored atom under a separate binding theory
                 * is a whole-atom operation. Ordinary refinement leaves
                 * part addresses and the matcher's terms intact. */
                if (planner->host->logic && (planner->host->logic->open_atom ||
                                             planner->host->logic->unify))
                    return false;
                plan->has_parts = true;
            }
            break;
        }
        if (!tf_plan_push(plan, conjunct))
            return false;
    }
    return true;
}

/* Source order, the kernel boundaries and the lexical code operands are
 * compiled once. A guide supplies only the concrete selection and its
 * binding equations. Refresh a space lookup for the current continuation. */
static bool tf_plan_prepare(const TfPlanner *planner, TfPlan *plan, Atom *listed) {
    bool held = planner->host->dialect == CETTA_TRANSFORM_DIALECT_HE &&
        listed->kind == ATOM_EXPR && listed->expr.len == 2u &&
        atom_is_symbol_id(listed->expr.elems[0], atom_symbol_literal_id("tf:cs"));
    if (held)
        listed = listed->expr.elems[1];
    if (listed->kind != ATOM_EXPR ||
        !tf_plan_list(planner, plan, listed->expr.elems, listed->expr.len))
        return false;
    if (!plan->has_bound)
        plan->propose_len = plan->len;
    return true;
}

/* The names PLAN uses, read anew. */
static bool tf_plan_resolve(const TfPlanner *planner, TfPlan *plan) {
    bool found = true;
    for (size_t i = 0u; found && i < plan->len; i++)
        found = !plan->items[i].space_ref || tf_resolve(planner, &plan->items[i]);
    return found;
}

static bool tf_plan_use(const TfPlanner *planner, TfPlan *plan, Atom *listed,
                        const TfPlan *prepared) {
    if (!prepared)
        return tf_plan_prepare(planner, plan, listed);
    *plan = *prepared;
    plan->cap = plan->len;
    plan->items = plan->len ? cetta_malloc(plan->len * sizeof(*plan->items)) : NULL;
    if (plan->len && !plan->items) {
        plan->len = plan->cap = 0u;
        return false;
    }
    if (plan->len)
        memcpy(plan->items, prepared->items, plan->len * sizeof(*plan->items));
    return tf_plan_resolve(planner, plan);
}

static Atom *tf_guide_value(TfGuide *guide, const TfConjunct *source) {
    if (!source->joint) {
        Atom *entry = tf_guide_entry(guide);
        return entry ? entry->expr.elems[2] : NULL;
    }
    Atom *pattern = source->pattern;
    CettaExprLen size = pattern->expr.len;
    if (size - 1u > guide->entries->expr.len - guide->next ||
        !cetta_expr_len_mul_fits_size(size, sizeof(Atom *)))
        return NULL;
    Atom *tuple = atom_expr_builder_begin(guide->arena, size);
    if (!tuple)
        return NULL;
    tuple->expr.elems[0] = pattern->expr.elems[0];
    for (CettaExprLen k = 1u; k < size; k++) {
        Atom *entry = tf_guide_entry(guide);
        if (!entry)
            return NULL;
        tuple->expr.elems[k] = entry->expr.elems[2];
    }
    return atom_expr_builder_finish(guide->arena, tuple);
}

/* A public run proposes only the stored prefix. Every later choice is
 * made by the continuation, with the values from earlier premises in
 * scope. An explicit tf:propose can still inspect the entire kernel. */
static size_t tf_stored_prefix(const TfPlan *plan) {
    for (size_t i = 0u; i < plan->propose_len; ++i)
        if (plan->items[i].kind == TF_LET)
            return i;
    return plan->propose_len;
}

static bool tf_plan_select(const TfPlanner *planner, TfPlan *plan,
        const TfPlan *prepared, Atom *selected, Arena *arena) {
    if (selected->kind != ATOM_EXPR)
        return false;
    *plan = *prepared;
    plan->items = NULL;
    plan->len = plan->cap = 0u;
    size_t prefix = prepared->full_guide ? prepared->propose_len : tf_stored_prefix(prepared);
    TfGuide guide = {.arena = arena, .entries = selected};
    if (prepared->rule && !tf_plan_push(plan, *prepared->rule))
        return false;
    for (size_t i = 0u; i < prepared->len; i++) {
        if (i == prepared->propose_len)
            plan->propose_len = plan->len;
        if (prepared->has_all && i == prepared->kernel_len)
            plan->kernel_len = plan->len;
        TfConjunct c = prepared->items[i];
        Atom *bind = NULL, *value = NULL;
        if (i < prefix) {
            if (c.kind == TF_LET && !c.preferred) {
                Atom *entry = tf_guide_entry(&guide);
                if (!entry || !atom_is_symbol_id(entry->expr.elems[0], g_builtin_syms.let))
                    return false;
                Atom *tag = entry->expr.elems[1];
                if (atom_is_symbol_id(tag, atom_symbol_literal_id("tf:open")))
                    c.choice = TF_LET_OPEN_CALL;
                else if (atom_is_symbol_id(tag, atom_symbol_literal_id("tf:single")))
                    c.choice = TF_LET_CLOSED_ONE;
                else if (atom_is_symbol_id(tag, atom_symbol_literal_id("tf:many")))
                    c.choice = TF_LET_CLOSED_MANY;
                else if (atom_is_symbol_id(tag, atom_symbol_literal_id("tf:tested")))
                    c.choice = TF_LET_INTEGER_TEST;
                else
                    return false;
                c.answer = entry->expr.elems[2];
                if (c.answer->kind != ATOM_EXPR || c.answer->expr.len != 2u ||
                    c.answer->expr.elems[0]->kind != ATOM_GROUNDED ||
                    c.answer->expr.elems[0]->ground.gkind != GV_INT ||
                    c.answer->expr.elems[0]->ground.ival < 0 ||
                    c.answer->expr.elems[1]->kind != ATOM_EXPR ||
                    c.answer->expr.elems[1]->expr.len != 2u)
                    return false;
            } else if (c.part) {
                /* The part its proposal met: that stored atom, at that
                 * path, its pattern and address matched again there. */
                Atom *entry = tf_guide_entry(&guide), *where = NULL;
                Atom *whole = NULL, *path = NULL;
                TfMode mode = entry ? tf_mode(entry) : TF_MODE_PLAIN;
                if ((mode != TF_MODE_READ && mode != TF_MODE_TAKE) ||
                    !tf_locate(planner, entry, &c.access, &c.space_ref, &where) ||
                    !tf_part_guide(where, &whole, &path))
                    return false;
                c.guide = where;
                c.kind = c.access;
                c.exact = true;
            } else if (c.kind == TF_READ || c.kind == TF_TAKE || c.kind == TF_AS) {
                bind = c.kind == TF_AS ? c.expression : c.pattern;
                Atom *entry = tf_guide_entry(&guide);
                if (!entry)
                    return false;
                TfMode mode = tf_mode(entry);
                if (mode != TF_MODE_READ && mode != TF_MODE_TAKE)
                    return false;
                if (planner->host->logic && planner->host->logic->open_atom && c.kind != TF_AS) {
                    /* The guide identifies a stored row. Its scoped reading
                     * can have a different head, or freshly opened names.
                     * Match the original pattern only after that opening. */
                    if (!tf_locate(planner, entry, &c.access, &c.space_ref, &c.guide))
                        return false;
                    c.exact = true;
                    bind = NULL;
                } else {
                    c = (TfConjunct){.exact = true};
                    if (!tf_locate(planner, entry, &c.access, &c.space_ref, &c.pattern))
                        return false;
                    c.kind = c.access;
                    value = c.pattern;
                }
            } else if (c.kind == TF_UNIQUE) {
                bind = c.pattern;
                value = tf_guide_value(&guide, &c);
                if (!value)
                    return false;
            }
        }
        if (c.space_ref && !tf_resolve(planner, &c))
            return false;
        if (!tf_plan_push(plan, c) || (bind && !tf_plan_push(plan,
                (TfConjunct){.kind = TF_AS, .pattern = bind, .expression = value})))
            return false;
    }
    if (prepared->propose_len == prepared->len)
        plan->propose_len = plan->len;
    if (prepared->has_all && prepared->kernel_len == prepared->len)
        plan->kernel_len = plan->len;
    return true;
}

/* ── Proposal ──────────────────────────────────────────────────────────── */

typedef struct TfDirectRead {
    SpaceEntry entry;
    struct TfDirectRead *next;
} TfDirectRead;

/* What must still hold of something a let's code read (tf_rest_on). */
typedef struct TfHeld TfHeld;

/* A footprint entry: an atom the firing reads or takes, or a condition its
 * walk asked (absent, unique, collect), which the commit asks again where its
 * space has changed since (tf_conditions_hold). A let whose code read
 * something leaves those reads, and after them its question and answer
 * (TF_LET), which is asked again where a read is no longer current
 * (tf_candidates_asked). Proposing, TF_LET only holds the place of the let's
 * answer. */
typedef struct {
    TfKind access;
    union {
        uint32_t receipt;  /* a read or take: one-based ephemeral match
                            * witness, zero when absent */
        uint32_t conjunct; /* a condition: its position in the firing's plan */
    };
    Atom *space_ref;       /* the space as the conjunct names it; of a read by
                            * a let's code, the location it asked */
    union {
        uint64_t revision; /* a condition: its space's revision when asked */
        struct {
            CettaReadPath begun, found;
        } asked;           /* a let: where its code began, and its answer's path */
    };
    Space *space;
    union {
        Atom *atom;        /* a matched atom, condition, or (PATTERN COLLECTION) */
        TfHeld *held;      /* a read by a let's code, owned by this attempt */
    };
    union {
        CettaIndex slot;   /* one-based logical position for a private batch */
        size_t members;    /* participations that follow a bound question */
    };
    Atom *path;            /* a read of a part, or a take of one (TF_EDIT):
                            * its path in ATOM, a list of positions; NULL
                            * for a whole atom */
    const SpaceEntry *since; /* a condition or a read before a let: from where on
                            * the changes of its space are known (tf_since) */
} TfEntry;

static inline bool tf_condition_kind(TfKind kind) {
    return kind == TF_ABSENT || kind == TF_UNIQUE || kind == TF_COLLECT ||
           kind == TF_PROBE || kind == TF_STATE || kind == TF_NAMED ||
           kind == TF_PROGRAM || kind == TF_MEMORY || kind == TF_LET || kind == TF_CALL;
}

/* A condition of the match on a location that had no space when it was asked. */
static inline bool tf_asks_location(const TfEntry *e) {
    return (e->access == TF_ABSENT || e->access == TF_UNIQUE || e->access == TF_COLLECT) &&
        !e->space && e->space_ref;
}

/* A condition that a let's code has read. */
static inline bool tf_is_read(const TfEntry *e) {
    return e->access == TF_PROBE || e->access == TF_STATE || e->access == TF_NAMED ||
        e->access == TF_PROGRAM || e->access == TF_MEMORY;
}

typedef struct {
    TfEntry *items;
    size_t len, cap;
} TfEntries;

typedef struct {
    TfEntries entries;
    Atom *instance;
    CettaTransformEquation *environment;
    size_t assignments;
} TfFiring;

typedef struct {
    TfEntries kernel;
    size_t chosen;       /* its entries before the first `once` */
    TfFiring *firings;
    size_t firing_len;
    Atom *extension_basis;
    size_t branch;
    Atom *error;
    CettaReadPath path;  /* where it was found (CettaTransformHost.reads) */
    bool fallen;         /* what a question gave it holds no more */
} TfCandidate;

typedef struct {
    SpaceTheoryVersion theory;
    CettaPettaPlanAuthority authority;
    uint64_t modules;
} TfKnowledge;

static TfKnowledge tf_knowledge(Space *program) {
    TfKnowledge k = {.theory = space_theory_version(program)};
    if (eval_current_question_authority)
        eval_current_question_authority(&k.authority);
    k.modules = eval_current_module_mask ? eval_current_module_mask() : 0u;
    return k;
}

static bool tf_authority_current(const TfKnowledge *saved) {
    CettaPettaPlanAuthority now = {0};
    if (eval_current_question_authority)
        eval_current_question_authority(&now);
    return petta_program_plan_authority_eq(&saved->authority, &now) &&
        (!eval_current_module_mask || saved->modules == eval_current_module_mask());
}

static bool tf_knowledge_current(const TfKnowledge *saved) {
    return !saved->theory.space ||
        (space_theory_version_is_current(saved->theory) && tf_authority_current(saved));
}

/* What a question that asks for SPACE finds: inside a step of the thread, its copy. */
static Space *tf_in_step(const CettaTransformHost *host, Space *space) {
    return host->step_space ? host->step_space(host->context, space, false) : space;
}

/* The program that the questions find. */
static Space *tf_program_space(const CettaTransformHost *host) {
    return host->program ? tf_in_step(host, host->program) : NULL;
}

/* A caller may suspend between answers. The active attempt arena owns
 * the terms until the last alternative is retired. A choice under once
 * shares its branch number with the other alternatives of that once. */
typedef struct {
    TfPlan plan;
    TfCandidate *items;
    size_t len, next;
    uint64_t read_clock;
    bool conditions_kept;
    TfKnowledge walked;
    const TfKnowledge *known;
    TfDirectRead *direct;
    bool visited;       /* which search produced the waiting alternatives */
} TfPending;

typedef enum {
    TF_CONTINUE = 0,
    TF_STOP,      /* a candidate validated, or committed */
    TF_FAIL,      /* capacity refusal before anything ran: decline */
    TF_ERROR,     /* an error after something ran: answered */
    TF_INTERRUPTED, /* the host records fuel/cancellation separately */
} TfStatus;

/* COPIES copies of ATOM the commit took from SPACE_REF. */
typedef struct {
    Atom *space_ref;
    Atom *atom;
    size_t copies;
} TfTaken;

#define TF_TAKEN_INLINE 8u

/* A firing into a space.  Should a make be refused after the takes
 * (tf_unmake), TAKEN says what to add back: the copies the commit took, in
 * the order they left, kept in place for a few groups so that the commit
 * allocates nothing more.  EFFECTS, one for each make when the host foresees
 * them (admit_makes), says what each did, so that the undo takes away an
 * atom a make added, nothing where it added nothing, and puts back the atom
 * a make displaced. */
typedef struct {
    Atom *space_ref;
    Atom *count;
    TfTaken *taken;
    size_t taken_len;
    TfTaken taken_inline[TF_TAKEN_INLINE];
    bool split;
    CettaTransformMake *effects;
    size_t effect_count;
} TfDestination;

/* Private until every enclosing question has reported its multiplicity.
 * A proposal needs that information to distinguish one closed result from
 * a choice. Only emit immutable terms after the walk has filled all slots. */
typedef struct {
    Atom **steps;
    CettaExprLen len;
    Atom *error;
} TfProposal;

typedef struct {
    const CettaTransformHost *host;
    Arena *scratch;
    Arena *answer_arena;
    TfPlan plan;
    Atom *template_atom;
    BindingsBuilder builder;
    CettaFrameIdentityScope *scope;
    TfEntries entries;      /* the footprint of the firing being proposed */
    size_t chosen;          /* TfCandidate.chosen */
    Atom **met_parts;       /* the stored atoms a joint match's parts met,
                             * during its visit: NULL for a ground one */
    size_t met_len;
    Atom *stored;           /* the stored atom the match being visited met,
                             * when it has variables: what a read or take of
                             * it reads or takes, whatever the pattern made
                             * of its variables; for a part, always */
    Atom *part_path;        /* the path of the part the match being visited
                             * met, a list of positions */
    bool extension;         /* proposing the firings of an `all` */
    bool unmet;             /* one of them claims more than is stored: the
                             * candidate cannot fire (tf_claims_met) */
    bool bag;               /* the consumer takes every answer as a bag: the
                             * order of the matches is free */
    bool conditions_asked_again; /* the footprint keeps conditions across
                             * evaluation and write admission */
    bool conditions_kept;   /* some candidate's footprint keeps one */
    size_t extension_start; /* entries before the extension */
    struct TfReads *reads;  /* what the code of its lets reads and writes */
    struct TfLetWalk *lets; /* those whose answers the walk goes on from, the
                             * last one first */
    size_t acts;            /* how many of them have done something */
    TfFiring *firings;      /* the extension firings of the current kernel match */
    size_t firing_len, firing_cap;
    TfCandidate *candidates;/* kept when a let may run code: validated after;
                             * otherwise the first that validates, committed
                             * after the proposal has released its readers */
    size_t candidate_len, candidate_cap, branch;
    TfKnowledge knowledge;  /* the program of the present decision, */
    TfKnowledge walked;     /* and when the walk began */
    const TfKnowledge *known; /* by whose permissions the questions went last */
    bool separate_branches;
    TfDirectRead *direct;
    uint64_t read_clock;    /* the prefix-epoch clock when the firing's walk
                             * began: no atom has left a space whose prefix
                             * epoch is older, so every atom the walk read
                             * there is still stored */
    bool effects;           /* code ran: a decline is no longer possible */
    bool interrupted;
    bool committing;        /* the atomic transition was paid before its writes */
    bool propose;           /* the propose phase: each kernel match is kept */
    bool first_valid;       /* skipping later calls cannot hide an observable effect */
    enum { TF_UNASKED, TF_CALCULUS, TF_HOST } admission;
    bool visited;           /* a call or part used a nested visitor */
    bool placed;            /* ordered selection over atoms in the store */
    bool searched;          /* the calculus searched the store itself */
    bool used_match_receipt;
    bool borrow_match;
    bool deferred;          /* a staged step, resumed search or waiting rule */
    bool used_early_checks;
    const CettaTransformWitness *current_witness;
    CettaTransformWitness *witnesses;
    size_t witness_len, witness_cap;
    struct TfReadyReceipt *ready;
    TfDestination *destination;
    struct TfSection *selection;
    CettaGuardSection *publication; /* held through writes or their undo */
    struct TfAnswers *reads_answers; /* reads only: each kernel match's instance */
    CettaTransformCandidateCursor **reader; /* let go before the first write */
    TfProposal *proposals;
    size_t proposal_len, proposal_cap;
    Atom *answer;
    Atom *extension_basis;
    Atom *error;
} TfFire;

/* Natural-number spending is monotone and composes by addition. Refusing
 * a step leaves the pending operation untouched; see CostBoundedReachability
 * (prefix_within_budget) and LibTransform (firing_atomic) in Mettapedia. */
static bool tf_spend(TfFire *f) {
    if (f->interrupted)
        return false;
    if (!f->committing && f->host->spend &&
        !f->host->spend(f->host->context, 1u)) {
        f->interrupted = true;
        return false;
    }
    return true;
}

/* A PeTTa read or take meets a stored atom as PeTTa's match does: a cell of
 * a list whose rest is not yet known (PeTTa's [H|T]) is the list it spells,
 * and meets a flat list there, binding its rest; a `cons` written in a
 * pattern or a stored atom is data.  Until a process has built a cell no
 * value holds one, and the match is structural.  HE matches structurally. */
bool cetta_transform_unify_port(CettaTransformDialect dialect, Arena *arena,
                                Atom *left, Atom *right, BindingsBuilder *builder) {
    if (dialect == CETTA_TRANSFORM_DIALECT_PETTA && petta_semantics_open_cons_built())
        return petta_semantics_match_lowered_head(arena, left, right, builder);
    return match_atoms_builder(left, right, builder, arena);
}

static bool tf_match_in(TfFire *f, Arena *arena, Atom *left, Atom *right) {
    return cetta_transform_unify_port(f->host->dialect, arena, left, right, &f->builder);
}

static bool tf_unify(TfFire *f, Atom *left, Atom *right) {
    if (!f->host->logic || !f->host->logic->unify)
        return tf_match_in(f, f->scratch, left, right);
    int decision = f->host->logic->unify(f->host->context, f->scratch, &f->builder, left, right);
    if (decision == 2 || decision < 0) f->interrupted = true;
    return decision == 1;
}

static bool tf_entries_push(TfEntries *entries, TfEntry entry) {
    if (entries->len == entries->cap) {
        size_t cap = entries->cap ? entries->cap * 2u : 8u;
        TfEntry *items = cetta_realloc(entries->items, cap * sizeof(*items));
        if (!items)
            return false;
        entries->items = items;
        entries->cap = cap;
    }
    entries->items[entries->len++] = entry;
    return true;
}

/* Whether LEFT claims by ACCESS the atom that RIGHT claims, in its space. */
static bool tf_entry_eq(const TfEntry *left, TfKind access, const TfEntry *right, bool exact) {
    if (exact)
        return left->access == access && left->space == right->space &&
            atom_eq(left->atom, right->atom);
    return left->access == access && atom_alpha_eq(left->space_ref, right->space_ref) &&
           atom_alpha_eq(left->atom, right->atom);
}

static Bindings *tf_bindings(TfFire *f) {
    return (Bindings *)bindings_builder_bindings(&f->builder);
}

static Atom *tf_apply(TfFire *f, Atom *atom) {
    return bindings_apply(tf_bindings(f), f->scratch, atom);
}

/* The condition at plan position AT held when the walk asked ASKED of its
 * space at REVISION: kept in the footprint, so the commit asks it again
 * where that space has changed since (tf_conditions_hold). */
static bool tf_keep_condition(TfFire *f, size_t at, const TfConjunct *c,
                              Atom *asked, uint64_t revision,
                              const SpaceEntry *since) {
    if (!asked || at > UINT32_MAX ||
        !tf_entries_push(&f->entries, (TfEntry){
            .access = c->kind, .conjunct = (uint32_t)at,
            .space_ref = c->space_ref, .revision = revision,
            .space = c->space, .atom = asked, .since = since}))
        return false;
    f->conditions_kept = true;
    return true;
}

/* A question that hears F's reads hears that PATTERN is asked of SPACE, or of the
 * place REF, under the bindings so far. */
static void tf_observe_query(TfFire *f, Space *space, Atom *ref, Atom *pattern) {
    if (f->host->observe_query)
        f->host->observe_query(space, ref, pattern && atom_has_vars(pattern)
            ? tf_apply(f, pattern) : pattern);
}

typedef TfStatus (*TfVisit)(TfFire *f, void *data);

/* ── A leg's atoms tested before they are matched ──────────────────────── */

/* The lets that follow a read or take and are tests of integers (the host's
 * guard_filter) can be put to an atom of the leg as the atom is stored: the
 * integers they compare are known before the leg or stand in the atom's own
 * elements.  An atom a test certainly refuses is passed over with nothing
 * decoded, matched or bound; every other atom (one the tests pass, or one
 * they cannot read: an atom with variables, a value that is no integer, a
 * result outside the 64-bit integers, a division the dialect rounds or
 * refuses in its own way) is matched and its lets evaluated as always, so
 * the tests only ever skip what the lets would refuse. */
typedef struct {
    bool known;      /* fixed before the leg */
    int64_t value;
    uint32_t element;/* else the atom's element at this place */
} TfPretestValue;

typedef struct {
    CettaNativeFilterOp op;
    CettaNativeIntOperand as[2];
    TfPretestValue value[2][2];
} TfPretestTest;

typedef struct {
    CettaExprLen arity; /* elements of the leg's pattern */
    TfPretestTest tests[CETTA_NATIVE_QUERY_FILTERS];
    size_t len;
} TfPretest;

static bool tf_pretest_read(const TfPretestValue *value,
                            const TermUniverse *universe, AtomId stored,
                            int64_t *out) {
    if (value->known) {
        *out = value->value;
        return true;
    }
    AtomId id = tu_child(universe, stored, value->element);
    if (id == CETTA_ATOM_ID_NONE || tu_kind(universe, id) != ATOM_GROUNDED ||
        tu_ground_kind(universe, id) != GV_INT)
        return false;
    *out = tu_int(universe, id);
    return true;
}

static bool tf_pretest_side(const TfPretestTest *test, unsigned side,
                            const TermUniverse *universe, AtomId stored,
                            int64_t *out) {
    int64_t a = 0, b = 0;
    if (!tf_pretest_read(&test->value[side][0], universe, stored, &a))
        return false;
    if (test->as[side] == CETTA_NATIVE_INT_VALUE) {
        *out = a;
        return true;
    }
    if (!tf_pretest_read(&test->value[side][1], universe, stored, &b))
        return false;
    switch (test->as[side]) {
    case CETTA_NATIVE_INT_SUM:
        return !__builtin_add_overflow(a, b, out);
    case CETTA_NATIVE_INT_DIFFERENCE:
        return !__builtin_sub_overflow(a, b, out);
    case CETTA_NATIVE_INT_PRODUCT:
        return !__builtin_mul_overflow(a, b, out);
    case CETTA_NATIVE_INT_QUOTIENT:
    case CETTA_NATIVE_INT_REMAINDER:
        if (a < 0 || b <= 0)
            return false;
        *out = test->as[side] == CETTA_NATIVE_INT_QUOTIENT ? a / b : a % b;
        return true;
    case CETTA_NATIVE_INT_VALUE:
        break;
    }
    return false;
}

/* Whether a test certainly refuses the stored atom. */
static bool tf_pretest_refuses(const TfPretest *pretest,
                               const TermUniverse *universe, AtomId stored) {
    if (!universe || stored == CETTA_ATOM_ID_NONE || !tu_hdr(universe, stored) ||
        tu_kind(universe, stored) != ATOM_EXPR || tu_has_vars(universe, stored) ||
        tu_petta_value_representation(universe, stored) != PETTA_VALUE_ORDINARY ||
        tu_arity(universe, stored) != pretest->arity)
        return false;
    for (size_t i = 0u; i < pretest->len; i++) {
        const TfPretestTest *test = &pretest->tests[i];
        int64_t left = 0, right = 0;
        /* A test that cannot be read decides nothing, and neither does any
         * after it: the lets are evaluated in their order. */
        if (!tf_pretest_side(test, 0u, universe, stored, &left) ||
            !tf_pretest_side(test, 1u, universe, stored, &right))
            return false;
        bool met = test->op == CETTA_NATIVE_FILTER_LESS ? left < right
            : test->op == CETTA_NATIVE_FILTER_NOT_LESS ? !(left < right)
            : test->op == CETTA_NATIVE_FILTER_INT_ALIKE ? left == right
            : test->op == CETTA_NATIVE_FILTER_INT_APART ? left != right
            : true;
        if (test->op != CETTA_NATIVE_FILTER_LESS &&
            test->op != CETTA_NATIVE_FILTER_NOT_LESS &&
            test->op != CETTA_NATIVE_FILTER_INT_ALIKE &&
            test->op != CETTA_NATIVE_FILTER_INT_APART)
            return false;
        if (!met)
            return true;
    }
    return false;
}

/* A scan can encounter rows just written by a question. Read them as views
 * in the firing's scratch space. A repeatedly matched row can earn a cached
 * decode, but counting copies and recording their ids need only a loan. */
static Atom *tf_scan_view(const SpaceMatchScan *scan, SpaceMatchScanOccurrence occurrence,
                          Arena *arena, bool counting) {
    if (scan->cursor.source_ops)
        return space_match_scan_occurrence_received(scan, occurrence, arena);
    const Space *space = space_match_scan_space(scan);
    const TermUniverse *universe = space_match_scan_universe(scan);
    CETTA_LOOK_COVER(asked_when_opened);
    CETTA_SCOPED_SPACE_OBSERVE(transition, space);
    return counting || (space && space->strict)
        ? term_universe_view_atom_rented(universe, arena, occurrence.id)
        : term_universe_view_atom(universe, arena, occurrence.id);
}

/* Stored HE variables can come from different calls of the same equation.
 * Give them distinct slots before opening the row in a single fresh frame. */
static Atom *tf_variable_source(const TfFire *f, Arena *arena, Atom *row) {
    return f->host->dialect == CETTA_TRANSFORM_DIALECT_HE
        ? term_universe_canonicalize_atom(arena, row) : row;
}

static Atom *tf_open_row(const TfFire *f, Arena *arena, Atom *row, CettaFrameIdentity epoch) {
    Atom *source = tf_variable_source(f, arena, row);
    return source ? atom_freshen_epoch(arena, source, epoch) : NULL;
}

/* Each stored atom of `space` matching `pattern` under the current bindings,
 * in declaration order, as `match` reads them; `visit` sees the bindings the
 * match adds, which are undone after it.  EXACT: only the stored atoms that
 * are the pattern, the same atom or the same but for the names of its
 * variables.  PRETEST, when given: the atoms it certainly refuses are passed
 * over unmatched (tf_pretest_refuses). */
typedef struct {
    CettaIndex first;
    CettaCount count;
} TfWindow;

/* A port owns the index view and the binding checkpoint of its
 * current occurrence. Opening a second port never changes this view.
 * Both scalar questions and dependent selections use these operations. */
typedef struct {
    SpaceMatchScan scan;
    Space *space;
    Atom *resolved, *selected, *outer;
    ArenaMark received;
    bool matched;
    const CettaTransformWitness *outer_witness;
    CettaTransformWitness witness;
    uint32_t binding;
    bool lends_kept;
} TfRead;

static TfStatus tf_read_open(TfFire *f, TfRead *port, Space *space,
                             Atom *pattern, SpaceMatchScanOrder order, const TfWindow *window) {
    port->space = NULL;
    if (!space)
        return TF_CONTINUE; /* an empty location */
    Atom *resolved = atom_has_vars(pattern) ? tf_apply(f, pattern) : pattern;
    /* A contextual atom can refine its stored skeleton when opened, so its
     * scan reads every atom. */
    Atom *selected = resolved;
    const CettaTransformLogic *logic = f->host->logic;
    if (!window && logic && logic->open_atom) {
        int licensed = logic->indexable && resolved ?
            logic->indexable(f->host->context, space, tf_bindings(f), pattern, resolved) : 0;
        if (licensed < 0) return TF_INTERRUPTED;
        if (!licensed) selected = atom_var_with_id(f->scratch, "stored", fresh_var_id());
    }
    if (window) {
        CettaCount length = space_length64(space);
        if (window->first > length || window->count > length - window->first ||
            window->count > SIZE_MAX / sizeof(CettaIndex)) return TF_ERROR;
        if (!window->count) return TF_CONTINUE;
        CettaIndex *at = cetta_malloc(window->count * sizeof *at);
        if (!at) return TF_ERROR;
        for (CettaIndex i = 0; i < window->count; ++i) at[i] = window->first + i;
        if (space_match_scan_open_positions(&port->scan, space, at, window->count) != SPACE_MATCH_CURSOR_READY)
            return TF_ERROR;
    } else if (!selected ||
               space_match_scan_open(&port->scan, space, f->scratch, selected,
                                     order, NULL) != SPACE_MATCH_CURSOR_READY)
        return f->effects ? TF_ERROR : TF_FAIL;
    port->space = space;
    port->resolved = resolved;
    port->selected = selected;
    bool positions = logic && logic->take_selected;
    port->lends_kept = (f->borrow_match || positions) && space_match_scan_lends_kept(&port->scan);
    return TF_CONTINUE;
}

static TfStatus tf_read_next(TfFire *f, TfRead *port, SpaceMatchScanOccurrence *out,
                             bool *present) {
    *present = false;
    if (!port->space) return TF_CONTINUE;
    if (!tf_spend(f)) return TF_INTERRUPTED;
    SpaceMatchScanStep step = tf_scan_next(&port->scan, out);
    if (step == SPACE_MATCH_SCAN_END) return TF_CONTINUE;
    if (step != SPACE_MATCH_SCAN_OCCURRENCE) return f->effects ? TF_ERROR : TF_FAIL;
    *present = true;
    return TF_CONTINUE;
}

static TfStatus tf_read_solve(TfFire *f, TfRead *port, SpaceMatchScanOccurrence occurrence,
                              Atom *pattern, bool exact, Atom *guide,
                              const TfPretest *pretest, bool *solved) {
    port->outer = f->stored;
    port->outer_witness = f->current_witness;
    port->binding = bindings_builder_save(&f->builder);
    port->received = arena_mark(f->scratch);
    port->matched = false;
    *solved = false;
    /* The atom as stored first: an atom the tests refuse is not lent. */
    if (pretest && !f->host->logic &&
        tf_pretest_refuses(pretest, space_match_scan_universe(&port->scan),
                           occurrence.id))
        return TF_CONTINUE;
    Atom *candidate = tf_scan_view(&port->scan, occurrence, f->scratch, false);
    CettaIndex position = occurrence.index;
    if (!candidate || (guide ? !atom_eq(candidate, guide) :
                       exact && !atom_alpha_eq(candidate, port->resolved)))
        return TF_CONTINUE;
    Atom *open = NULL;
    if (f->host->logic && f->host->logic->open_atom) {
        open = candidate;
        int opened = f->host->logic->open_atom(f->host->context, f->scratch, &f->builder, candidate, &candidate);
        if (opened != 1) {
            if (opened != 0) { f->interrupted = true; return TF_INTERRUPTED; }
            return TF_CONTINUE;
        }
    } else if (atom_has_vars(candidate)) {
        CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
        if (!cetta_frame_identity_scope_try(f->scope, &epoch)) {
            return f->effects ? TF_ERROR : TF_FAIL;
        }
        candidate = tf_open_row(f, f->scratch, candidate, epoch);
        if (!candidate) {
            return f->effects ? TF_ERROR : TF_FAIL;
        }
        open = candidate;
    }
    bool spaces_answer = g_match_spaces_custom;
    g_match_spaces_custom = spaces_answer && !exact;
    port->matched = tf_unify(f, pattern, candidate);
    g_match_spaces_custom = spaces_answer;
    if (port->matched) {
        bool positions = f->host->logic && f->host->logic->take_selected;
        port->witness = (CettaTransformWitness){
            port->space, space_match_scan_read(&port->scan), position, candidate,
            port->lends_kept, f->borrow_match ? space_occurrence_cursor_number(&port->scan.cursor) : 0};
        f->stored = open;
        f->current_witness = f->borrow_match || positions ? &port->witness : NULL;
        *solved = true;
    }
    return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
}

static void tf_read_restore(TfFire *f, TfRead *port) {
    f->stored = port->outer;
    f->current_witness = port->outer_witness;
    bindings_builder_rollback(&f->builder, port->binding);
    if (port->selected) {
        if (port->matched)
            space_look_goes_on(port->space, port->selected);
        else if (!f->host->logic || port->scan.cursor.source_ops)
            arena_reset(f->scratch, port->received);
    }
}

static void tf_read_close(TfRead *port) {
    if (port->space) space_match_scan_release(&port->scan);
    port->space = NULL;
}

static TfStatus tf_each_match(TfFire *f, Space *space, Atom *pattern,
                              bool exact, SpaceMatchScanOrder order, const TfPretest *pretest,
                              const TfWindow *window, TfVisit visit, void *data) {
    TfRead port;
    TfStatus status = tf_read_open(f, &port, space, pattern, order, window);
    while (status == TF_CONTINUE) {
        SpaceMatchScanOccurrence occurrence;
        bool present, solved;
        status = tf_read_next(f, &port, &occurrence, &present);
        if (!present) break;
        status = tf_read_solve(f, &port, occurrence, pattern, exact, NULL, pretest, &solved);
        if (status == TF_CONTINUE && solved) status = visit(f, data);
        tf_read_restore(f, &port);
    }
    tf_read_close(&port);
    return status;
}

/* An occurrence can have several solutions, one per path whose part
 * matches. Keep the path on the port until the consumer asks for another.
 * Reopen a node by identifier after each yield. A nested call can extend
 * the term table while this cursor is suspended. */
typedef struct {
    CettaExprIndex ports, next;
    AtomId node;
    Atom *atom;
} TfPartFrame;

typedef struct {
    Atom *whole, *guide, *outer_path;
    Atom *candidate, *part;
    AtomId node;
    TfPartFrame *frames;
    Atom **positions;
    size_t depth, capacity;
    bool started;
} TfParts;

static bool tf_parts_push(TfParts *q, CettaExprLen count) {
    if (q->depth == q->capacity) {
        size_t n = q->capacity ? 2 * q->capacity : 8u;
        if (n <= q->capacity || n > SIZE_MAX / sizeof(TfPartFrame) ||
            n > SIZE_MAX / sizeof(Atom *)) return false;
        TfPartFrame *frames = cetta_realloc(q->frames, n * sizeof(*frames));
        if (!frames) return false;
        q->frames = frames;
        Atom **positions = cetta_realloc(q->positions, n * sizeof(*positions));
        if (!positions) return false;
        q->positions = positions;
        q->capacity = n;
    }
    q->frames[q->depth++] = (TfPartFrame){count, 0, q->node, q->part};
    return true;
}

/* Preorder. A part containing a variable cannot itself match, but its
 * children can. An address names the whole and so requires it closed. */
static TfStatus tf_parts_solve(TfFire *f, const TfConjunct *c, TfRead *read,
                               TfParts *q, SpaceMatchScanOccurrence occurrence,
                               bool *bound) {
    *bound = false;
    read->binding = bindings_builder_save(&f->builder);
    read->outer = f->stored;
    read->outer_witness = f->current_witness;
    q->outer_path = f->part_path;
    const TermUniverse *u = space_match_scan_universe(&read->scan);
    if (!q->started) {
        Atom *a = space_match_scan_occurrence_received(&read->scan, occurrence, f->scratch);
        if (!a || (q->whole && !atom_alpha_eq(a, q->whole)) ||
            (c->expression && atom_has_vars(a))) return TF_CONTINUE;
        q->node = occurrence.id != CETTA_ATOM_ID_NONE ? occurrence.id
                : u ? term_universe_lookup_atom_id(u, a) : CETTA_ATOM_ID_NONE;
        if (atom_has_vars(a)) {
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            if (!cetta_frame_identity_scope_try(f->scope, &epoch) ||
                !(a = tf_open_row(f, f->scratch, a, epoch)))
                return f->effects ? TF_ERROR : TF_FAIL;
        }
        q->candidate = q->part = a;
        q->started = true;
    } else {
        const CettaTermHdr *header = NULL;
        CettaExprLen count = 0u;
        if (u && q->node != CETTA_ATOM_ID_NONE &&
            cetta_part_node_ports(u, q->node, &header, &count) && count &&
            q->part->kind == ATOM_EXPR && q->part->expr.len == count + 1u &&
            !tf_parts_push(q, count)) return f->effects ? TF_ERROR : TF_FAIL;
        while (q->depth && q->frames[q->depth-1u].next == q->frames[q->depth-1u].ports)
            --q->depth;
        if (!q->depth) {
            q->started = false;
            return TF_CONTINUE;
        }
        if (!tf_spend(f)) return TF_INTERRUPTED;
        TfPartFrame *frame = &q->frames[q->depth-1u];
        CettaExprIndex port = frame->next++;
        if (!cetta_part_node_ports(u, frame->node, &header, &count) || count != frame->ports)
            return TF_ERROR;
        q->node = cetta_part_port_child(u, header, port);
        q->part = frame->atom->expr.elems[port + 1u];
        q->positions[q->depth-1u] = atom_int(f->scratch, (int64_t)port + 1);
        if (!q->positions[q->depth-1u]) return f->effects ? TF_ERROR : TF_FAIL;
    }
    if (atom_has_vars(q->part)) return TF_CONTINUE;
    if ((CettaExprLen)q->depth != q->depth) return f->effects ? TF_ERROR : TF_FAIL;
    Atom *path = q->depth ? atom_expr(f->scratch, q->positions, (CettaExprLen)q->depth)
                          : atom_unit(f->scratch);
    if (!path) return f->effects ? TF_ERROR : TF_FAIL;
    if (q->guide && !atom_eq(path, q->guide)) return TF_CONTINUE;
    Atom *address = c->expression ? atom_expr2(f->scratch, q->candidate, path) : NULL;
    if (c->expression && !address) return f->effects ? TF_ERROR : TF_FAIL;
    if (tf_unify(f, c->pattern, q->part) &&
        (!c->expression || tf_unify(f, c->expression, address))) {
        f->stored = q->candidate;
        f->part_path = path;
        *bound = true;
    }
    return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
}

/* ── Reads of parts narrowed by the containment index ──────────────────────
 * A read or take of parts meets a part only where the pattern matches it,
 * and a part that holds no variable (the match being one way) matches the
 * pattern only if it holds, as a part, each ground term of the pattern at a
 * port the pattern fixes, or is itself the pattern where the pattern is
 * ground, and has the pattern's head.  So the stored atoms a read may meet
 * reach such a term in the space's containment index (space_parts.h):
 * those are read, in the order every atom is read, and no other.  A term is
 * a key only where identity decides the dialect's equality with it and a
 * match meets it only where it stands: a symbol, or a plain expression of
 * such terms; and the index adds the atoms that hold a term it does not
 * enter, whose parts a match may meet by what the index does not know.
 *
 * CETTA_TRANSFORM_PARTS_NARROW=0 reads every stored atom, the reference
 * the tests compare with; =1 narrows a space of any size; otherwise a space
 * of TF_PARTS_NARROW_MIN atoms or more is narrowed, a smaller one read
 * whole, where the index would cost more than it saves. */
enum { TF_PARTS_NARROW_MIN = 64u };

static int tf_parts_narrow_policy(void) {
    static _Thread_local int policy = -1;
    if (policy < 0) {
        const char *setting = getenv("CETTA_TRANSFORM_PARTS_NARROW");
        policy = setting && strcmp(setting, "0") == 0 ? 0
               : setting && strcmp(setting, "1") == 0 ? 1 : 2;
    }
    return policy;
}

/* An expression a match meets only in an expression of its head and length
 * whose elements its own meet: one a path may enter, headed by a symbol. */
static bool tf_parts_plain(const Atom *p) {
    return p && p->kind == ATOM_EXPR && p->expr.len != 0u &&
        p->expr.elems[0]->kind == ATOM_SYMBOL && !atom_is_carrier(p) &&
        atom_petta_value_representation(p) == PETTA_VALUE_ORDINARY;
}

/* A ground term equal to itself alone that a match meets only where it
 * stands: a symbol, or a plain expression of such terms. */
static bool tf_parts_exact(const Atom *t, unsigned depth) {
    if (t->kind == ATOM_SYMBOL)
        return true;
    if (depth >= 64u || atom_has_vars(t) || !tf_parts_plain(t))
        return false;
    for (CettaExprLen i = 0u; i < t->expr.len; i++)
        if (!tf_parts_exact(t->expr.elems[i], depth + 1u))
            return false;
    return true;
}

/* The first exact term at a port of P, in preorder, through plain
 * expressions: every part P meets holds it at the same path. */
static const Atom *tf_parts_port_key(const Atom *p, unsigned depth) {
    if (depth >= 64u || !tf_parts_plain(p))
        return NULL;
    for (CettaExprLen i = 1u; i < p->expr.len; i++) {
        const Atom *e = p->expr.elems[i];
        const Atom *key = !atom_has_vars(e)
            ? (tf_parts_exact(e, depth + 1u) ? e : NULL)
            : tf_parts_port_key(e, depth + 1u);
        if (key)
            return key;
    }
    return NULL;
}

/* PATTERN's key in UNIVERSE: the pattern itself where it is exact, else a
 * term at a port, else its head (*HEADED_OUT).  False when it has none. */
static bool tf_parts_key(const TermUniverse *universe, const Atom *pattern,
                         AtomId *key_out, bool *headed_out) {
    const Atom *key = NULL;
    bool headed = false;
    if (!atom_has_vars(pattern) && tf_parts_exact(pattern, 0u))
        key = pattern;
    else if (!(key = tf_parts_port_key(pattern, 0u)) &&
             tf_parts_plain(pattern)) {
        key = pattern->expr.elems[0];
        headed = true;
    }
    if (!key)
        return false;
    *key_out = term_universe_lookup_atom_id(universe, (Atom *)key);
    *headed_out = headed;
    return true;
}

/* SCAN opened over the stored atoms of SPACE that C's parts may meet, in
 * the order every atom is read; false where the read is not narrowed. */
static bool tf_parts_narrowed(TfFire *f, const TfConjunct *c, Space *space,
                              SpaceMatchScan *scan) {
    int policy = tf_parts_narrow_policy();
    if (policy == 0)
        return false;
    CETTA_SCOPED_SPACE_MATCHES(narrowing, space, c->pattern);
    if (!space->native.universe || space->overlay_base ||
        space_has_dependencies(space) || space_is_priority(space) ||
        atomic_load_explicit(&space->native.has_proof_image,
                             memory_order_acquire) ||
        (policy == 2 && space_length64(space) < TF_PARTS_NARROW_MIN))
        return false;
    Atom *pattern = atom_has_vars(c->pattern) ? tf_apply(f, c->pattern)
                                              : c->pattern;
    AtomId key = CETTA_ATOM_ID_NONE;
    bool headed = false;
    if (!pattern ||
        !tf_parts_key(space->native.universe, pattern, &key, &headed))
        return false;
    /* The positions stand while the space is not written: one written
     * between the question and the pin is read whole. */
    uint64_t revision = space_revision(space);
    CettaIndex *positions = NULL;
    CettaCount count = 0u;
    if (!space_parts_candidates(space, key, headed, &positions, &count))
        return false;
    if (space_match_scan_open_positions(scan, space, positions, count) !=
        SPACE_MATCH_CURSOR_READY)
        return false;
    if (space_revision(space) != revision) {
        space_match_scan_release(scan);
        return false;
    }
    if (transform_trace())
        fprintf(stderr, "[transform] parts narrowed: %llu of %llu atoms read\n",
                (unsigned long long)count,
                (unsigned long long)space_length64(space));
    return true;
}

/* A bound path pins only the matching whole atoms. Otherwise the
 * containment index supplies an ordered superset of possible roots. */
static TfStatus tf_parts_open(TfFire *f, const TfConjunct *c, TfRead *read, TfParts *parts) {
    *parts = (TfParts){0};
    read->space = NULL;
    read->selected = NULL;
    if (!c->space) return TF_CONTINUE;
    if (c->exact && !tf_part_guide(c->guide, &parts->whole, &parts->guide))
        return f->effects ? TF_ERROR : TF_FAIL;
    if (parts->whole || !tf_parts_narrowed(f, c, c->space, &read->scan)) {
        Atom *selected = parts->whole ? parts->whole :
            atom_var_with_id(f->scratch, "stored", fresh_var_id());
        if (!selected || space_match_scan_open(&read->scan, c->space, f->scratch,
                selected, SPACE_MATCH_SCAN_INDEX_ORDER, NULL) != SPACE_MATCH_CURSOR_READY)
            return f->effects ? TF_ERROR : TF_FAIL;
    }
    read->space = c->space;
    return TF_CONTINUE;
}

typedef struct {
    Space *space;
    Atom **parts;
    size_t nparts, k;
    SpaceMatchScanOrder order;
    TfVisit visit;
    void *data;
    /* The stored atom each part met, where it holds variables. */
    Atom **met;
} TfJoint;

static TfStatus tf_joint_next(TfFire *f, void *data) {
    TfJoint *j = data;
    if (j->k != 0u)
        j->met[j->k - 1u] = f->stored;
    if (j->k == j->nparts) {
        Atom **outer = f->met_parts;
        size_t outer_len = f->met_len;
        f->met_parts = j->met;
        f->met_len = j->nparts;
        TfStatus status = j->visit(f, j->data);
        f->met_parts = outer;
        f->met_len = outer_len;
        return status;
    }
    TfJoint deeper = *j;
    deeper.k++;
    return tf_each_match(f, j->space, j->parts[j->k], false, j->order, NULL, NULL,
                         tf_joint_next, &deeper);
}

/* Each joint match of (, p1 ... pn), as `match` reads the conjunction: a match
 * of p1, then a match of p2 under its bindings, and so on; `visit` sees the
 * bindings of all n.  A read may meet one occurrence at several parts. */
static TfStatus tf_each_joint(TfFire *f, Space *space, Atom *pattern,
                              SpaceMatchScanOrder order, TfVisit visit, void *data) {
    if (!space)
        return TF_CONTINUE; /* an empty location */
    size_t nparts = (size_t)pattern->expr.len - 1u;
    Atom **met = arena_alloc(f->scratch, (nparts ? nparts : 1u) * sizeof(*met));
    if (!met)
        return f->effects ? TF_ERROR : TF_FAIL;
    TfJoint j = {space, pattern->expr.elems + 1u, nparts, 0u, order, visit,
                 data, met};
    return tf_joint_next(f, &j);
}

/* A condition's matches: of its pattern, or the joint ones. */
static TfStatus tf_each_query(TfFire *f, const TfConjunct *c, TfVisit visit,
                              void *data) {
    SpaceMatchScanOrder order = tf_scan_order(f->host, c);
    return c->joint ? tf_each_joint(f, c->space, c->pattern, order, visit, data)
                    : tf_each_match(f, c->space, c->pattern, c->exact, order,
                                    NULL, NULL, visit, data);
}

static TfStatus tf_search(TfFire *f, size_t at);
static bool tf_reserve_candidate(TfFire *f);
static bool tf_pretest_build(TfFire *f, size_t at, TfPretest *pretest);
static TfStatus tf_candidate(TfFire *f, TfEntries *kernel, TfFiring *firings,
                             size_t firing_len);

/* ── Reads by the native query engine ──────────────────────────────────────
 * The step's reads are the native query engine's joins (native_query.h): a
 * run of read and take conjuncts is one conjunction over their spaces, and an
 * absence or a unique is one query.  The engine answers a bag, so it reads
 * where the order of the matches is unobservable: a walk whose consumer takes
 * every answer as a bag, with no first match selected, and the conditions
 * whose verdict no order changes.  Proposals, firings and collections read in
 * the occurrence order, which decides which branch takes an atom first and
 * what a collection holds.  The engine declines atoms it cannot read by ids,
 * which the occurrence cursors then read. */

enum { TF_NATIVE_LEGS = 16u };

/* The last conjunct the walk reads in this phase, plus one. */
static size_t tf_phase_end(const TfFire *f) {
    if (f->propose)
        return f->plan.propose_len;
    if (f->plan.has_all && !f->extension)
        return f->plan.kernel_len;
    return f->plan.len;
}

/* One integer of a test, as the atoms of the leg at PATTERN give it: known
 * already (an integer written in the test, or a variable an earlier
 * conjunct bound to one), or the atom's element where PATTERN has the
 * variable.  False for anything else. */
static bool tf_pretest_value(TfFire *f, Atom *pattern, Atom *operand,
                             TfPretestValue *value) {
    Atom *now = operand && atom_has_vars(operand) ? tf_apply(f, operand)
                                                  : operand;
    if (!now)
        return false;
    if (now->kind == ATOM_GROUNDED && now->ground.gkind == GV_INT) {
        *value = (TfPretestValue){.known = true, .value = now->ground.ival};
        return true;
    }
    if (now->kind != ATOM_VAR)
        return false;
    for (CettaExprLen i = 0u; i < pattern->expr.len; i++) {
        Atom *element = pattern->expr.elems[i];
        if (element->kind == ATOM_VAR &&
            var_id_eq(element->var_id, now->var_id)) {
            *value = (TfPretestValue){.element = (uint32_t)i};
            return true;
        }
    }
    return false;
}

static bool tf_pretest_operand(TfFire *f, Atom *pattern, Atom *operand,
                               CettaNativeIntOperand as,
                               TfPretestValue value[2]) {
    if (as == CETTA_NATIVE_INT_VALUE)
        return tf_pretest_value(f, pattern, operand, &value[0]);
    return operand && operand->kind == ATOM_EXPR && operand->expr.len == 3u &&
        tf_pretest_value(f, pattern, operand->expr.elems[1], &value[0]) &&
        tf_pretest_value(f, pattern, operand->expr.elems[2], &value[1]);
}

/* The tests the atoms of the leg at AT can be put to: the lets right after
 * it, in order, up to the first that is no test of integers the atoms give.
 * False when there is none. */
static bool tf_pretest_build(TfFire *f, size_t at, TfPretest *pretest) {
    const TfConjunct *c = &f->plan.items[at];
    pretest->len = 0u;
    if (!f->host->guard_filter || c->joint || c->exact || !c->space ||
        at + 1u >= f->plan.len || f->plan.items[at + 1u].kind != TF_LET)
        return false;
    Atom *pattern = atom_has_vars(c->pattern) ? tf_apply(f, c->pattern)
                                              : c->pattern;
    if (!pattern || pattern->kind != ATOM_EXPR || pattern->expr.len == 0u ||
        tf_is_comma(pattern) || atom_is_list(pattern) ||
        atom_is_list_rest(pattern) ||
        atom_petta_value_representation(pattern) != PETTA_VALUE_ORDINARY)
        return false;
    pretest->arity = pattern->expr.len;
    size_t end = tf_phase_end(f);
    for (size_t j = at + 1u;
         j < end && pretest->len < CETTA_NATIVE_QUERY_FILTERS &&
         f->plan.items[j].kind == TF_LET;
         j++) {
        const TfConjunct *let = &f->plan.items[j];
        CettaNativeQueryFilter filter;
        TfPretestTest *test = &pretest->tests[pretest->len];
        if (!f->host->guard_filter(f->host->context, f->scratch, let->pattern,
                                   let->expression, &filter) ||
            !tf_pretest_operand(f, pattern, filter.left, filter.left_as,
                                test->value[0]) ||
            !tf_pretest_operand(f, pattern, filter.right, filter.right_as,
                                test->value[1]))
            break;
        test->op = filter.op;
        test->as[0] = filter.left_as;
        test->as[1] = filter.right_as;
        pretest->len++;
    }
    return pretest->len != 0u;
}

/* A pattern the engine reads as a leg: an expression, not a query over
 * parts. */
static bool tf_native_leg_pattern(const Atom *p) {
    return p && p->kind == ATOM_EXPR && p->expr.len > 0u &&
           !match_pattern_is_connective(p);
}

/* Run the engine's collection of TEMPLATE over PATTERNS, each read in its
 * space; true with *items the ground instances, or false, having changed
 * nothing, when it declines or an instance holds a variable. */
static bool tf_native_collect(TfFire *f, Space **spaces, Atom **patterns,
                              size_t count, Atom *template_atom,
                              const CettaNativeQueryFilter *filters,
                              size_t filter_count, bool request_protocol,
                              bool *protocol_used, Atom **collection,
                              uint64_t *count_only, bool *failed) {
    *collection = NULL;
    *failed = false;
    if (count_only) *count_only = 0u;
    if (protocol_used) *protocol_used = false;
    /* Whoever observes a joint match hears each pattern with the values that
     * those before it have found: the walk tells them so. */
    if (f->host->spend || !cetta_native_query_enabled() ||
        (f->host->reads && count > 1u) ||
        count == 0u || !spaces[0] || !spaces[0]->native.universe)
        return false;
    bool one_space = true;
    for (size_t i = 1u; i < count; i++) {
        if (!spaces[i] || spaces[i]->native.universe != spaces[0]->native.universe)
            return false;
        one_space = one_space && spaces[i] == spaces[0];
    }
    CettaNativeQuery query = {
        .source = spaces[0],
        .patterns = patterns,
        .pattern_count = count,
        .sources = one_space ? NULL : spaces,
        .template_atom = template_atom,
        .consumer = CETTA_NATIVE_QUERY_COLLECT,
        .count_only = count_only != NULL,
        /* A joint match a guard refuses is no match. */
        .filters = filter_count ? filters : NULL,
        .filter_count = filter_count,
        .else_empty = filter_count != 0u,
        .read_protocol = request_protocol,
    };
    CettaNativeQueryResult result = {0};
    CettaNativeQueryStatus status =
        cetta_native_query_run(&query, f->scratch, &result);
    if (status == CETTA_NATIVE_QUERY_DECLINED)
        return false;
    /* A fused query may consume more than the first leg. Record its
     * actual inputs here, never while merely resolving a plan. */
    if (f->host->observe_query)
        for (size_t i = 0u; i < count; ++i)
            f->host->observe_query(spaces[i], NULL, patterns[i]);
    if (result.protocol_mismatch) {
        f->error = atom_error(f->scratch, template_atom,
                              atom_symbol(f->scratch, "TransformProtocolBatchMismatch"));
        *failed = true;
        return true;
    }
    if (status != CETTA_NATIVE_QUERY_DONE) {
        *failed = true;
        return true;
    }
    if (protocol_used) *protocol_used = result.read_protocol;
    if (count_only) {
        *count_only = result.answers;
        return true;
    }
    if (!result.collection || result.collection->kind != ATOM_EXPR) {
        *failed = true;
        return true;
    }
    for (CettaExprLen r = 0u; r < result.collection->expr.len; r++)
        if (atom_has_vars(result.collection->expr.elems[r]))
            return false;
    *collection = result.collection;
    return true;
}

/* The run of read and take conjuncts from AT, joined in one query: each joint
 * match of their patterns under the bindings so far, as `match` reads the
 * conjunction.  Lets that follow the run and are tests of integers
 * (the host's guard_filter) are made by the join as it joins, so a joint
 * match they refuse is never built; the plan may hold no other let.
 * *HANDLED false, having read nothing, when it declines. */
static TfStatus tf_native_legs(TfFire *f, size_t at, bool *handled) {
    *handled = false;
    if (f->host->logic) return TF_CONTINUE;
    if (!f->bag || (f->plan.has_let && !f->host->guard_filter))
        return TF_CONTINUE;
    size_t end = tf_phase_end(f);
    Space *spaces[TF_NATIVE_LEGS];
    Atom *parts[TF_NATIVE_LEGS + 1u];
    Atom **patterns = parts + 1u;
    size_t k = 0u;
    bool open = false;
    for (size_t j = at; j < end && k < TF_NATIVE_LEGS; j++) {
        const TfConjunct *c = &f->plan.items[j];
        if ((c->kind != TF_READ && c->kind != TF_TAKE) || !c->space ||
            c->exact || c->part || atom_has_vars(c->space_ref))
            break;
        Atom *p = atom_has_vars(c->pattern) ? tf_apply(f, c->pattern) : c->pattern;
        if (!tf_native_leg_pattern(p))
            break;
        spaces[k] = c->space;
        patterns[k] = p;
        open = open || atom_has_vars(p);
        k++;
    }
    /* A run of ground patterns is a few exact lookups: the cursors' work. */
    if (k == 0u || !open)
        return TF_CONTINUE;
    /* The lets right after the run that the join can test.  Every let of
     * the plan must be among them: code that is evaluated runs in the walk,
     * in the conjuncts' order, which a join made first would not keep. */
    CettaNativeQueryFilter filters[CETTA_NATIVE_QUERY_FILTERS];
    size_t tested = 0u;
    size_t after = at + k;
    if (f->plan.has_let) {
        size_t lets = 0u;
        for (size_t j = 0u; j < f->plan.len; j++)
            lets += f->plan.items[j].kind == TF_LET ? 1u : 0u;
        while (after < end && tested < CETTA_NATIVE_QUERY_FILTERS &&
               f->plan.items[after].kind == TF_LET) {
            const TfConjunct *c = &f->plan.items[after];
            CettaNativeQueryFilter *filter = &filters[tested];
            if (!f->host->guard_filter(f->host->context, f->scratch,
                                       c->pattern, c->expression, filter))
                break;
            /* Variables bound before the run are their values. */
            filter->left = atom_has_vars(filter->left)
                ? tf_apply(f, filter->left) : filter->left;
            filter->right = atom_has_vars(filter->right)
                ? tf_apply(f, filter->right) : filter->right;
            if (!filter->left || !filter->right)
                break;
            tested++;
            after++;
        }
        if (tested != lets)
            return TF_CONTINUE;
    }
    parts[0] = atom_symbol(f->scratch, "tf:legs");
    Atom *legs = atom_expr(f->scratch, parts, (CettaExprLen)(k + 1u));
    Atom *found = NULL;
    bool failed = false;
    if (!legs || !tf_native_collect(f, spaces, patterns, k, legs, filters,
                                    tested, false, NULL, &found, NULL, &failed))
        return TF_CONTINUE;
    *handled = true;
    if (failed)
        return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = TF_CONTINUE;
    size_t entries_before = f->entries.len;
    for (CettaExprLen r = 0u; r < found->expr.len && status == TF_CONTINUE; r++) {
        Atom *tuple = found->expr.elems[r];
        uint32_t mark = bindings_builder_save(&f->builder);
        bool bound = tuple->kind == ATOM_EXPR && tuple->expr.len == k + 1u;
        for (size_t i = 0u; bound && i < k; i++) {
            const TfConjunct *c = &f->plan.items[at + i];
            Atom *atom = tuple->expr.elems[i + 1u];
            bound = tf_unify(f, c->pattern, atom) &&
                tf_entries_push(&f->entries, (TfEntry){
                    .access = c->access, .space_ref = c->space_ref, .space = c->space, .atom = atom});
        }
        /* The engine and match agree on ground atoms; a disagreement is a
         * failure of the realization, which declines while nothing ran. */
        status = bound ? tf_search(f, after) : (f->effects ? TF_ERROR : TF_FAIL);
        f->entries.len = entries_before;
        bindings_builder_rollback(&f->builder, mark);
    }
    return status;
}

/* A condition's matches.  ITEMS are the pattern's instances, which are the
 * condition's value.  MET, where it is kept, holds for each the stored
 * atoms the match met, in the instance's shape: the instance itself where
 * they are ground, and the stored atoms where they hold variables, which
 * are what a take of the match removes (tf_record_match). */
typedef struct {
    Atom **items;
    Atom **met;
    size_t len, cap;
    size_t limit;
    const TfConjunct *conjunct;
} TfFound;

static void tf_found_free(TfFound *found) {
    free(found->items);
    free(found->met);
}

/* What the match of instance I met. */
static Atom *tf_found_met(const TfFound *found, size_t i) {
    return found->met ? found->met[i] : found->items[i];
}

static TfStatus tf_each_copy(TfFire *f, Space *space, Atom *atom,
                             size_t limit, size_t *count, AtomId *id);

/* An exact cardinality question can stop at the first excess
 * occurrence. A single port already has an ordered cursor with this
 * limit. For a joint question, ask the intersection for the bounded
 * count and retain a template only on a successful singleton. */
static TfStatus tf_native_condition(TfFire *f, const TfConjunct *c,
                                    TfFound *found, bool *handled) {
    *handled = false;
    if (!found->limit || !c->joint || c->exact || !c->space ||
        f->host->logic || f->host->spend || !atom_has_vars(c->pattern))
        return TF_CONTINUE;
    Atom *resolved = tf_apply(f, c->pattern);
    if (!resolved || !tf_is_comma(resolved) || !atom_has_vars(resolved))
        return TF_CONTINUE;
    CettaNativeQueryProbe result;
    CettaNativeQueryStatus status = cetta_native_query_probe(
        c->space, f->scratch, resolved->expr.elems + 1u, resolved->expr.len - 1u,
        found->limit, c->kind == TF_UNIQUE ? resolved : NULL, &result);
    if (status == CETTA_NATIVE_QUERY_DECLINED) return TF_CONTINUE;
    *handled = true;
    if (status != CETTA_NATIVE_QUERY_DONE)
        return f->effects ? TF_ERROR : TF_FAIL;
    if (result.only) {
        found->items = cetta_malloc(sizeof(*found->items));
        if (!found->items) return f->effects ? TF_ERROR : TF_FAIL;
        found->items[0] = result.only;
        found->cap = 1u;
    }
    found->len = (size_t)result.observed;
    return TF_CONTINUE;
}

static bool tf_stored(TfFire *f, const TfEntry *entry, size_t limit,
                      size_t *out);
static TfStatus tf_claims_met(TfFire *f, bool *met);

/* The entry of a read or take is the stored atom its match met: the pattern
 * under its bindings for a ground atom, and the atom itself for one with
 * variables, which the pattern may have bound. */
static TfStatus tf_record_match(TfFire *f, const TfConjunct *c, bool *bound) {
    *bound = false;
    Atom *matched = !c->joint && f->stored
        ? f->stored : tf_apply(f, c->pattern);
    /* A part's entry is its stored atom and its path: a read reads the
     * atom, a take edits it (TF_EDIT). */
    TfKind access = c->access;
    Atom *path = c->part ? f->part_path : NULL;
    if (path && access == TF_TAKE)
        access = TF_EDIT;
    CettaIndex slot = 0;
    if (f->host->logic && f->host->logic->take_selected && f->current_witness &&
        !f->current_witness->kept && !c->joint && !path) {
        slot = f->current_witness->position + 1u;
        /* Multiple reads can share one occurrence. A take cannot reuse a
         * read or an earlier take, even if a different slot holds a copy. */
        for (size_t i = 0; i < f->entries.len; ++i) {
            const TfEntry *earlier = &f->entries.items[i];
            if (!tf_condition_kind(earlier->access) &&
                earlier->space == c->space && earlier->slot == slot &&
                (access == TF_TAKE || earlier->access == TF_TAKE)) return TF_CONTINUE;
        }
    }
    uint32_t receipt = 0u;
    if (f->borrow_match && f->current_witness && f->witness_len < UINT32_MAX) {
        if (f->witness_len == f->witness_cap) {
            size_t capacity = f->witness_cap ? f->witness_cap * 2u : 8u;
            CettaTransformWitness *next = cetta_realloc(f->witnesses, capacity * sizeof(*next));
            if (!next) return TF_FAIL;
            f->witnesses = next; f->witness_cap = capacity;
        }
        f->witnesses[f->witness_len++] = *f->current_witness;
        receipt = (uint32_t)f->witness_len;
    }
    if (!matched ||
        !tf_entries_push(&f->entries, (TfEntry){
            .access = access, .receipt = receipt, .slot = slot,
            .space_ref = c->space_ref,
            .space = c->space, .atom = matched, .path = path}))
        return f->effects ? TF_ERROR : TF_FAIL;
    *bound = true;
    return TF_CONTINUE;
}

/* Save an exact occurrence in a requested route only for an accepted
 * selection. A replay must have used the corresponding pinned slot. */
static TfStatus tf_record_route(TfFire *f, TfStatus status, size_t at, size_t entry) {
    if (status == TF_STOP && f->host->logic && f->host->logic->route) {
        CettaTransformRoute *route = f->host->logic->route;
        CettaIndex slot = entry < f->entries.len ? f->entries.items[entry].slot : 0u;
        if (!slot || (route->replay && slot != route->slots[at])) status = TF_ERROR;
        else if (!route->replay) route->slots[at] = slot;
    }
    return status;
}

static bool tf_row_held(Space *list, AtomId row) {
    CETTA_LOOK_COVER(own); /* its list tells a rule that it has gone */
    return space_holds_atom_id_exact(list, row);
}

/* A trial match may narrow its branch. Before counting a witness or
 * publishing a firing the host must also discharge its obligations.
 * A refutation skips only this occurrence. */
static bool tf_refine(TfFire *f, Atom *scope, bool publication, TfStatus *status) {
    const CettaTransformLogic *logic = f->host->logic;
    if (!logic || !logic->refine)
        return true;
    Atom *error = NULL;
    int decision = logic->refine(f->host->context, f->scratch, &f->builder, scope, publication, &error);
    if (decision == 1)
        return true;
    if (error) {
        f->error = error;
        *status = TF_ERROR;
    } else if (decision == 0)
        *status = TF_CONTINUE;
    else {
        f->interrupted = true;
        *status = TF_INTERRUPTED;
    }
    return false;
}

static TfStatus tf_collect(TfFire *f, void *data) {
    TfFound *found = data;
    TfStatus disposition;
    if (!tf_refine(f, found->conjunct->pattern, false, &disposition))
        return disposition;
    if (found->len == found->cap) {
        size_t cap = found->cap ? found->cap * 2u : 8u;
        Atom **items = cetta_realloc(found->items, cap * sizeof(*items));
        if (!items)
            return f->effects ? TF_ERROR : TF_FAIL;
        found->items = items;
        Atom **met = cetta_realloc(found->met, cap * sizeof(*met));
        if (!met)
            return f->effects ? TF_ERROR : TF_FAIL;
        found->met = met;
        found->cap = cap;
    }
    const TfConjunct *c = found->conjunct;
    Atom *instance = tf_apply(f, c->pattern);
    if (!instance)
        return f->effects ? TF_ERROR : TF_FAIL;
    Atom *met = instance;
    if (!c->joint) {
        if (f->stored)
            met = f->stored;
    } else {
        bool open = false;
        for (size_t i = 0u; i < f->met_len; i++)
            open = open || f->met_parts[i] != NULL;
        if (open) {
            /* The tuple of what the parts met, under the instance's head. */
            Atom **parts = arena_alloc(f->scratch,
                                       instance->expr.len * sizeof(*parts));
            if (!parts)
                return f->effects ? TF_ERROR : TF_FAIL;
            parts[0] = instance->expr.elems[0];
            for (CettaExprLen i = 1u; i < instance->expr.len; i++)
                parts[i] = (size_t)(i - 1u) < f->met_len &&
                           f->met_parts[i - 1u]
                    ? f->met_parts[i - 1u] : instance->expr.elems[i];
            met = atom_expr(f->scratch, parts, instance->expr.len);
            if (!met)
                return f->effects ? TF_ERROR : TF_FAIL;
        }
    }
    found->items[found->len] = instance;
    found->met[found->len++] = met;
    return found->limit && found->len >= found->limit ? TF_STOP : TF_CONTINUE;
}

static TfStatus tf_found_status(TfStatus status) {
    return status == TF_STOP ? TF_CONTINUE : status;
}

/* When a prefix proves excess, only its length is observable. A
 * successful condition retains each instance in its requested order. */
static TfStatus tf_condition(TfFire *f, const TfConjunct *c, TfFound *found) {
    /* A new witness to a single-row negative must be a new row.
     * Joint witnesses may mix old and new: keep their full search. */
    const CettaTransformRoute *route = f->host->logic ? f->host->logic->route : NULL;
    if (route && route->replay && route->old_prefix && c->kind == TF_ABSENT &&
        !c->joint && c->space) {
        CettaCount length = space_length64(c->space);
        if (route->old_prefix > length) return TF_ERROR;
        TfWindow delta = {route->old_prefix, length - route->old_prefix};
        if (delta.count <= route->old_prefix)
            return tf_found_status(tf_each_match(f, c->space, c->pattern, c->exact,
                                                 tf_scan_order(f->host, c), NULL,
                                                 &delta, tf_collect, found));
    }
    bool handled = false;
    TfStatus status = tf_native_condition(f, c, found, &handled);
    if (handled)
        return status;
    return tf_found_status(tf_each_query(f, c, tf_collect, found));
}

static TfStatus tf_record_proposal(TfFire *f, TfProposal guide) {
    if (!guide.steps && !guide.error)
        return f->effects ? TF_ERROR : TF_FAIL;
    if (f->proposal_len == f->proposal_cap) {
        size_t cap = f->proposal_cap ? f->proposal_cap * 2u : 16u;
        if (cap < f->proposal_cap || cap > SIZE_MAX / sizeof(TfProposal))
            return f->effects ? TF_ERROR : TF_FAIL;
        TfProposal *items = cetta_realloc(f->proposals, cap * sizeof(*items));
        if (!items)
            return f->effects ? TF_ERROR : TF_FAIL;
        f->proposals = items;
        f->proposal_cap = cap;
    }
    f->proposals[f->proposal_len++] = guide;
    return TF_CONTINUE;
}

/* Entry errors participate in HE's ordinary let/superpose selection. In a
 * firing, its first error stops that attempt, preserving earlier effects. */
static TfStatus tf_semantic_error(TfFire *f, Atom *error) {
    if (f->host->dialect == CETTA_TRANSFORM_DIALECT_HE && f->propose)
        return tf_record_proposal(f, (TfProposal){
            .error = atom_deep_copy(f->answer_arena, error)});
    f->error = error;
    return TF_ERROR;
}

static TfProposal tf_guide(TfFire *f) {
    Arena *a = f->answer_arena;
    size_t n = f->entries.len;
    if (n > SIZE_MAX / sizeof(Atom *) || (CettaExprLen)n != n)
        return (TfProposal){0};
    Atom **guide = arena_alloc(f->scratch, sizeof(Atom *) * (n ? n : 1u));
    if (!guide)
        return (TfProposal){0};
    Atom *read = atom_symbol(a, "read"), *take = atom_symbol(a, "take");
    /* The transform's own space is named, not held: the branch that fires
     * a guide is given the space again (tf:fire), and a guide of names and
     * data is one stored term however many branches carry it, where a guide
     * holding a space's value is copied for each of them.  The HE library
     * may read a guide itself, so it keeps the space written out. */
    Atom *own = f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA
        ? f->plan.default_space : NULL;
    Atom *here = NULL;
    for (size_t i = 0u; i < n; i++) {
        const TfEntry *e = &f->entries.items[i];
        if (e->access == TF_LET) {
            guide[i] = NULL; /* filled by the enclosing question */
            continue;
        }
        Atom *space_ref = NULL;
        if (own && (e->space_ref == own || atom_eq(e->space_ref, own))) {
            if (!here)
                here = atom_symbol(a, "tf:here");
            space_ref = here;
        } else {
            space_ref = atom_deep_copy(a, e->space_ref);
        }
        Atom *mode = e->access == TF_TAKE || e->access == TF_EDIT ? take : read;
        Atom *atom = atom_deep_copy(a, e->atom);
        /* A part's: (tf:part ATOM PATH), the stored atom and the path. */
        if (atom && e->path) {
            Atom *where[3] = {atom_symbol(a, "tf:part"), atom,
                              atom_deep_copy(a, e->path)};
            atom = where[0] && where[2] ? atom_expr(a, where, 3u) : NULL;
        }
        Atom *triple[3] = {mode, space_ref, atom};
        guide[i] = mode && space_ref && atom ? atom_expr(a, triple, 3u) : NULL;
        if (!guide[i])
            return (TfProposal){0};
    }
    return (TfProposal){.steps = guide, .len = (CettaExprLen)n};
}

static Atom *tf_guide_atom(Arena *a, TfProposal guide) {
    if (!guide.steps)
        return guide.error;
    for (CettaExprLen i = 0u; i < guide.len; i++)
        if (!guide.steps[i])
            return NULL;
    Atom *candidate[2] = {atom_symbol(a, "tf:cand"),
                         atom_expr(a, guide.steps, guide.len)};
    return candidate[0] && candidate[1] ? atom_expr(a, candidate, 2u) : NULL;
}

static Atom *tf_proposal_atom(TfFire *f) {
    return tf_guide_atom(f->answer_arena, tf_guide(f));
}

static Atom *tf_proposal_list(TfFire *f) {
    const size_t n = f->proposal_len;
    if (n > SIZE_MAX / sizeof(Atom *) || (CettaExprLen)n != n)
        return NULL;
    Atom **all = arena_alloc(f->scratch, sizeof(Atom *) * (n ? n : 1u));
    if (!all)
        return NULL;
    for (size_t i = 0u; i < n; i++)
        if (!(all[i] = tf_guide_atom(f->answer_arena, f->proposals[i])))
            return NULL;
    return atom_expr(f->answer_arena, all, (CettaExprLen)n);
}

/* A kernel match in the propose phase: (tf:cand GUIDE), GUIDE the atoms its
 * reads, takes and uniques matched as (MODE SPACE ATOM), in conjunct order.
 * Record (let KIND (ORDINAL (VALUE CALL))) for each computed condition;
 * the pair is copied together to preserve variable sharing. SPACE is
 * `tf:here` for its transform's own space. */
static TfStatus tf_propose(TfFire *f) {
    bool met;
    TfStatus status = tf_claims_met(f, &met);
    return status == TF_CONTINUE && met ? tf_record_proposal(f, tf_guide(f)) : status;
}

/* ── Demand-driven entry proposals ─────────────────────────────────────── */

/* The places at which each atom stands in a level's capture, the first one first. */
typedef struct {
    AtomId *atoms;   /* by place */
    uint32_t *again; /* by place: where its atom stands next, plus 1 */
    uint32_t *slots; /* a table by atom: where it stands first, plus 1 */
    uint32_t len, mask;
} TfPlaces;

typedef struct {
    SpaceMatchScan unstarted;
    SpaceMatchScan active;
    /* The point the level is read at by its bound pattern, how many atoms the
     * capture offers at most, and the atoms read at the point after a write. */
    SpaceEntry entry;
    CettaCount offer;
    Atom **listed;
    CettaCount listed_len, listed_next;
    /* Such a list in the capture's order: which of its atoms had gone, NULL for none,
     * from the state of the space that it was made in. */
    bool *gone;
    SpaceReadToken listed_from;
    TfPlaces places;
    SpaceEntry claims; /* where a level may meet an atom that an earlier one
                        * claims: the point of the call (tf_cursor_claim_met) */
    ArenaMark arena_origin;
    ArenaMark candidate_origin;
    uint32_t binding_origin;
    uint32_t candidate_binding;
    size_t entries_origin;
    bool active_owned;
    bool from_list;   /* entered at LISTED, not at a scan */
    bool as_captured; /* from now on the level reads its capture */
    bool clashes;     /* such a level */
    bool pair_checked, pair_met; /* two copies at entry, for the current first match */
} TfCursorLevel;

struct CettaTransformCandidateCursor {
    TfFire fire;
    Arena scratch;
    CettaFrameIdentityScope scope;
    TfCursorLevel *levels;
    TcFindCursor search;
    bool finished;
    bool opened;
};

static void tf_cursor_note_bytes(CettaTransformCandidateCursor *cursor) {
    /* The peaks are counters: nothing reads these sums where none count. */
    if (!cetta_runtime_stats_is_enabled())
        return;
    size_t count = cursor->fire.plan.len;
    uint64_t owned = (uint64_t)(sizeof(*cursor) +
        count * sizeof(*cursor->levels) +
        cursor->fire.plan.cap * sizeof(*cursor->fire.plan.items) +
        cursor->fire.entries.cap * sizeof(*cursor->fire.entries.items) +
        bindings_builder_owned_vector_bytes(&cursor->fire.builder) +
        (cursor->scope.identities != cursor->scope.inline_identities
            ? cursor->scope.cap * sizeof(*cursor->scope.identities) : 0u) +
        arena_accounted_live_bytes(&cursor->scratch));
    uint64_t retained = 0u;
    for (size_t i = 0u; i < count; i++) {
        TfCursorLevel *level = &cursor->levels[i];
        size_t unstarted = space_match_scan_accounted_bytes(
            &level->unstarted, false);
        owned += unstarted;
        if (level->active_owned)
            owned += space_match_scan_accounted_bytes(&level->active, false);
        owned += (uint64_t)level->listed_len *
                (sizeof(*level->listed) + (level->gone ? sizeof(*level->gone) : 0u)) +
            (uint64_t)level->places.len *
                (sizeof(*level->places.atoms) + sizeof(*level->places.again)) +
            (level->places.slots
                 ? ((uint64_t)level->places.mask + 1u) * sizeof(*level->places.slots) : 0u);
        bool first_view = space_match_scan_is_open(&level->unstarted);
        for (size_t j = 0u; first_view && j < i; j++)
            if (space_match_scan_shares_view(&cursor->levels[j].unstarted,
                                             &level->unstarted))
                first_view = false;
        if (first_view)
            retained += space_match_scan_accounted_bytes(
                &level->unstarted, true) - unstarted;
    }
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_OWNED_BYTES_PEAK, owned);
    cetta_runtime_stats_update_max(
        CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_ACCOUNTED_BYTES_PEAK,
        owned + retained);
}

static void tf_cursor_release_level(TfCursorLevel *level) {
    if (level->active_owned)
        space_match_scan_release(&level->active);
    free(level->listed);
    free(level->gone);
    level->listed = NULL;
    level->gone = NULL;
    level->listed_len = level->listed_next = 0u;
    level->active_owned = level->from_list = false;
    level->pair_checked = false;
}

/* Whether no atom matches both patterns, by their heads and lengths. */
static bool tf_heads_apart(const Atom *left, const Atom *right) {
    if (left->kind != ATOM_EXPR || right->kind != ATOM_EXPR ||
        atom_is_carrier(left) || atom_is_carrier(right))
        return false;
    return left->expr.len != right->expr.len ||
        (left->expr.len && left->expr.elems[0]->kind == ATOM_SYMBOL &&
         right->expr.elems[0]->kind == ATOM_SYMBOL &&
         !atom_eq(left->expr.elems[0], right->expr.elems[0]));
}

/* Whether level AT may meet an atom an earlier level claims, one of the two
 * to take it. */
static bool tf_cursor_level_clashes(const TfPlan *plan, size_t at) {
    const TfConjunct *c = &plan->items[at];
    for (size_t i = 0u; c->space && i < at; i++) {
        const TfConjunct *before = &plan->items[i];
        if (before->space == c->space &&
            (before->kind == TF_TAKE || c->kind == TF_TAKE) &&
            !tf_heads_apart(before->pattern, c->pattern))
            return true;
    }
    return false;
}

static bool tf_cursor_has_copies(TfFire *f, TfCursorLevel *level, Atom *atom,
                                 size_t needed, bool *met);

/* Whether the space held, when the call began, the copies that the levels up
 * to AT claim of the atom AT met.  The candidates are the matches of that
 * moment: what a firing or its reader writes meanwhile adds none.  The space
 * is read as it stood by its index, and where it keeps no journal to do so
 * in the level's capture.  False when it could not be read. */
static bool tf_cursor_claim_met(CettaTransformCandidateCursor *cursor,
                                size_t at, bool *met) {
    TfFire *f = &cursor->fire;
    TfCursorLevel *level = &cursor->levels[at];
    const TfEntry *claims = f->entries.items;
    Atom *atom = claims[at].atom;
    size_t takes = 0u, reads = 0u;
    for (size_t i = 0u; i <= at; i++) {
        if (!tf_entry_eq(&claims[i], claims[i].access, &claims[at], false))
            continue;
        if (claims[i].access == TF_TAKE)
            takes++;
        else
            reads = 1u;
    }
    const size_t needed = takes + reads;
    *met = true;
    if (!takes || needed < 2u)
        return true;
    /* At the second conjunct this question can only concern a second
     * copy of the first match. Its answer at entry stays the same until
     * we backtrack past that first match. The firing still checks the
     * live store. Keep HE's unification and metered scans unchanged. */
    if (at == 1u && f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA &&
        !f->host->spend && !atom_has_vars(atom)) {
        if (!level->pair_checked) {
            if (!tf_cursor_has_copies(f, level, atom, needed, &level->pair_met))
                return false;
            level->pair_checked = true;
        }
        *met = level->pair_met;
        return true;
    }
    return tf_cursor_has_copies(f, level, atom, needed, met);
}

static bool tf_cursor_has_copies(TfFire *f, TfCursorLevel *level, Atom *atom,
                                 size_t needed, bool *met) {
    size_t copies = 0u;
    Atom **stored = NULL;
    CettaCount len = 0u;
    Atom *selector = level->claims.space
        ? match_index_selector(f->scratch, atom, NULL) : NULL;
    if (selector && space_entry_candidates(&level->claims, selector, &stored, &len)) {
        for (CettaCount i = 0u; copies < needed && i < len; i++)
            copies += atom_alpha_eq(stored[i], atom) ? 1u : 0u;
        free(stored);
        *met = copies == needed;
        return true;
    }
    SpaceMatchScan scan;
    space_match_scan_init_empty(&scan);
    if (!space_match_scan_clone(&level->unstarted, &scan))
        return false;
    SpaceMatchScanStep step = SPACE_MATCH_SCAN_OCCURRENCE;
    while (copies < needed && step == SPACE_MATCH_SCAN_OCCURRENCE) {
        SpaceMatchScanOccurrence occurrence;
        step = space_match_scan_next_occurrence(&scan, &occurrence);
        Atom *one = step == SPACE_MATCH_SCAN_OCCURRENCE
            ? space_match_scan_occurrence_stored(&scan, occurrence) : NULL;
        copies += one && atom_alpha_eq(one, atom) ? 1u : 0u;
    }
    space_match_scan_release(&scan);
    *met = copies == needed;
    return *met || step == SPACE_MATCH_SCAN_END;
}

/* Spaces to hold at one moment, each in the strongest mode asked for. */
typedef struct {
    const CettaTransformHost *host;
    Arena *arena;
    const Space **spaces;
    CettaGuardMode *modes;
    size_t len, cap;
} TfHold;

static bool tf_hold_space(TfHold *hold, Space *space, bool writes) {
    if (!space)
        return true;
    CettaGuardMode mode = writes ? CETTA_GUARD_WRITE : space_observation_mode(space);
    size_t at = 0u;
    while (at < hold->len && hold->spaces[at] != space)
        at++;
    if (at < hold->len && hold->modes[at] >= mode)
        return true;
    if (at == hold->cap) {
        size_t cap = hold->cap ? hold->cap * 2u : 8u;
        const Space **spaces = arena_alloc(hold->arena, cap * sizeof(*spaces));
        CettaGuardMode *modes = arena_alloc(hold->arena, cap * sizeof(*modes));
        if (!spaces || !modes)
            return false;
        if (hold->len) {
            memcpy(spaces, hold->spaces, hold->len * sizeof(*spaces));
            memcpy(modes, hold->modes, hold->len * sizeof(*modes));
        }
        hold->spaces = spaces;
        hold->modes = modes;
        hold->cap = cap;
    }
    hold->spaces[at] = space;
    hold->modes[at] = mode;
    hold->len += at == hold->len ? 1u : 0u;
    Space *lands = writes && hold->host->write_lands
        ? hold->host->write_lands(hold->host->context, space) : space;
    return lands == space || tf_hold_space(hold, lands, true);
}

/* ── A firing among other branches ─────────────────────────────────────── */

/* Where branches run at once, each firing is one step among theirs.  From the
 * last check of its reads to its last make it holds every space it names,
 * those it takes from and the one it makes into for writing. A host whose
 * checks can wait gets owned terms before this last check. On one thread
 * nothing is held.
 *
 * A plan that names its spaces outright and runs none of the program's code
 * is held from the look on, so what the look finds is there when it fires.  A
 * let's code runs, a space that an earlier match names, or that a stored atom
 * holds and answers for (g_match_spaces_custom), is found, and a source that has
 * nothing ready yet is waited for, with nothing held: such a firing leaves
 * with the spaces what it asks (space_look.h), takes them all when it has
 * walked its plan, and walks it again if another branch has changed an
 * answer. */
static bool tf_plan_waits(const TfPlan *plan, size_t len) {
    bool waits = false;
    for (size_t i = 0u; !waits && i < len; i++)
        waits = space_match_scan_may_wait(plan->items[i].space);
    return waits;
}

static bool tf_plan_holds(const TfPlan *plan, bool proposes) {
    size_t len = proposes ? plan->propose_len : plan->len;
    bool holds = !g_match_spaces_custom && !tf_plan_waits(plan, len);
    for (size_t i = 0u; holds && i < len; i++)
        holds = plan->items[i].kind != TF_LET &&
                (!plan->items[i].space_ref ||
                 !atom_has_vars(plan->items[i].space_ref));
    return holds;
}

/* NAMES: the host whose names are held with the spaces. */
typedef struct TfSection {
    CettaGuardSection section;
    const CettaTransformHost *names;
    TfHold guards;
} TfSection;

static void tf_step_close(TfSection *step) {
    cetta_guard_section_end(&step->section);
    if (step->names)
        step->names->hold_names(step->names->context, false);
    step->names = NULL;
    step->guards = (TfHold){0};
}

/* The space that the program names, where SPACE is a step's copy of it. */
static Space *tf_named_space(const Space *space) {
    while (space && space->stands_for)
        space = space->stands_for;
    return (Space *)space;
}

/* SPACE is asked, and the one that it is a step's copy of. */
static bool tf_hold_asked(TfHold *hold, Space *space) {
    return tf_hold_space(hold, space, false) &&
        tf_hold_space(hold, tf_named_space(space), false);
}

static bool tf_hold_entries(TfHold *hold, const TfEntries *entries) {
    const CettaTransformHost *host = hold->host;
    bool held = true;
    const Space *before = NULL;     /* what the last read asks is held */
    for (size_t i = 0u; held && i < entries->len; i++) {
        const TfEntry *e = &entries->items[i];
        if (!tf_is_read(e)) {
            held = tf_hold_space(hold, e->space, e->access == TF_TAKE || e->access == TF_EDIT);
            continue;
        }
        if (e->space != before) {
            CettaTransformCopy copy = {0};
            if (e->space && host->step_copy)
                (void)host->step_copy(host->context, e->space, &copy);
            held = tf_hold_asked(hold, e->space) && tf_hold_asked(hold, copy.space);
            before = e->space;
        }
        Space *named = NULL;
        if (held && e->space_ref) {
            (void)host->resolve_space(host->context, e->space_ref, &named);
            held = tf_hold_asked(hold, named);
        }
    }
    return held;
}

static bool tf_hold_looked(void *hold, Space *space) {
    return tf_hold_space(hold, space, false);
}

static bool tf_name_stands(const CettaTransformHost *host, Atom *space_ref,
                           const Space *space) {
    Space *now = NULL;
    (void)host->resolve_space(host->context, space_ref, &now);
    return now == space;
}

typedef enum { TF_HOLD_FAILED, TF_HOLD_RENAMED, TF_HOLD_STOPPED, TF_HELD } TfHoldFate;

/* STEP holds, together, the spaces PLAN names, or those it reads where it only
 * PROPOSES, or, for a NULL plan, those LOOK asked, those of the CANDIDATES
 * its walk found and the program, and the one TARGET names.  A target that no
 * branch has made yet is made by the first firing into it, alone in the
 * program: the world comes before every space.  The names were read before
 * their spaces were held: from here on they stay as they are, and
 * TF_HOLD_RENAMED says that TARGET's or one of PLAN's had come to stand for
 * another (LOOK is told of those it asked). */
static TfHoldFate tf_step_hold(TfSection *step, const CettaTransformHost *host,
                               Arena *arena, const TfPlan *plan, bool proposes,
                               const CettaLook *look, const TfCandidate *candidates,
                               size_t candidate_len, Atom *target) {
    TfHold hold = {.host = host, .arena = arena};
    Space *into = NULL;
    if (target &&
        host->resolve_space(host->context, target, &into) && !into &&
        !step->section.spaces) {
        cetta_world_section_enter(&step->section);
        (void)host->resolve_space(host->context, target, &into);
    }
    size_t len = !plan ? 0u : proposes ? plan->propose_len : plan->len;
    bool held = tf_hold_space(&hold, into, true);
    for (size_t i = 0u; held && i < len; i++)
        held = tf_hold_space(&hold, plan->items[i].space,
                             plan->items[i].access == TF_TAKE && !proposes);
    if (held && plan && plan->rule && !proposes)
        held = tf_hold_space(&hold, plan->rule->space,
                             plan->rule->access == TF_TAKE);
    for (size_t i = 0u; held && !plan && i < candidate_len; i++) {
        held = tf_hold_entries(&hold, &candidates[i].kernel);
        for (size_t r = 0u; held && r < candidates[i].firing_len; r++)
            held = tf_hold_entries(&hold, &candidates[i].firings[r].entries);
    }
    if (held && !plan)
        held = tf_hold_space(&hold, host->program, false);
    if (!held || (look && !space_look_each_space(look, tf_hold_looked, &hold)))
        return TF_HOLD_FAILED;
    if (hold.len) {
        /* What is read of them is asked where it is read. */
        CETTA_LOOK_COVER(taking);
        space_guard_section_enter_spaces(&step->section, hold.spaces,
                                         hold.modes, hold.len);
    }
    step->guards = hold;
    if (step->names || !host->hold_names)
        return TF_HELD;
    host->hold_names(host->context, true);
    step->names = host;
    bool stand = !target || tf_name_stands(host, target, into);
    for (size_t i = 0u; stand && i < len; i++)
        stand = !plan->items[i].space_ref ||
            tf_name_stands(host, plan->items[i].space_ref, plan->items[i].space);
    return stand ? TF_HELD : TF_HOLD_RENAMED;
}

/* What ATOM may meet is about to change in SPACE, and where that lands, or is
 * TAKEN there. */
static void tf_claim_change(CettaClaim **claim, const CettaTransformHost *host,
                            Space *space, const Atom *atom, bool takes) {
    space_claim_change(claim, space, atom, takes);
    Space *lands = host->write_lands ? host->write_lands(host->context, space) : space;
    if (lands != space)
        space_claim_change(claim, lands, atom, takes);
}

static bool tf_writes(TfKind access) {
    return access == TF_TAKE || access == TF_EDIT;
}

/* CLAIM is also on what TARGET gets where MAKES fires. */
static void tf_makes_claim(const CettaTransformHost *host, Atom *target,
                           Atom *makes, CettaClaim **claim) {
    Space *into = NULL;
    if (!target || !host->resolve_space(host->context, target, &into) || !into)
        return;
    bool split = tf_is_comma(makes);
    for (CettaExprLen i = split ? 1u : 0u; i < (split ? makes->expr.len : 1u); i++)
        tf_claim_change(claim, host, into, split ? makes->expr.elems[i] : makes, false);
}

/* CLAIM is also on what a firing of PLAN takes. */
static void tf_plan_claim(const CettaTransformHost *host, const TfPlan *plan,
                          CettaClaim **claim) {
    for (size_t i = 0u; i < plan->len; i++)
        if (tf_writes(plan->items[i].access) && plan->items[i].space)
            tf_claim_change(claim, host, plan->items[i].space, plan->items[i].pattern,
                            true);
}

static void tf_entries_claim(const CettaTransformHost *host, const TfEntries *entries,
                             CettaClaim **claim) {
    for (size_t i = 0u; i < entries->len; i++)
        if (tf_writes(entries->items[i].access) && entries->items[i].space)
            tf_claim_change(claim, host, entries->items[i].space, entries->items[i].atom,
                            true);
}

/* Whether STEP, which holds what it is about to change, has to wait, or to wait
 * again, since somebody claims it.  *TURN is its place in the line. */
static bool tf_step_waits(const TfSection *step, CettaClaim **turn, bool waited) {
    return *turn && cetta_guard_section_alone(&step->section) &&
        space_claim_waits(*turn, waited);
}

/* The same for a PLAN just read, once it is its turn to take what it takes and
 * make MAKES; for NULL it waits for nobody.  A name given to another space
 * before its space was held is read again: some branch has gone on each time.
 * TF_HOLD_STOPPED: the evaluation stopped before that. */
static TfHoldFate tf_plan_hold(TfSection *step, const TfPlanner *planner,
                               TfPlan *plan, bool proposes, Atom *target,
                               Atom *makes, Arena *arena) {
    CettaClaim *turn = NULL;
    TfHoldFate took;
    bool waits, waited = false;
    do {
        took = tf_step_hold(step, planner->host, arena, plan, proposes,
                            NULL, NULL, 0u, target);
        if (took == TF_HELD && makes && (turn || space_claims_any())) {
            tf_plan_claim(planner->host, plan, &turn);
            tf_makes_claim(planner->host, target, makes, &turn);
        }
        waits = took == TF_HELD && tf_step_waits(step, &turn, waited);
        waited = waited || waits;
        if (waits || took == TF_HOLD_RENAMED)
            tf_step_close(step);
        if (waits)
            took = space_claim_wait(turn, NULL) ? TF_HOLD_RENAMED : TF_HOLD_STOPPED;
    } while (took == TF_HOLD_RENAMED && tf_plan_resolve(planner, plan));
    space_claim_end(&turn);
    return took;
}

static void tf_trace_again(void) {
    if (transform_trace())
        fprintf(stderr, "[transform] looks again\n");
}

/* What a search or a firing asks among other branches: a look alone or, where
 * its questions run code, a step of the host's, which also keeps to itself
 * what they do.  All zero at first, but for GOES_ON (CettaTransformSteps). */
typedef struct {
    const CettaTransformHost *host;
    void *step;
    CettaLook own;
    CettaClaim *claim;   /* of OWN, and of what a firing changes at once */
    bool goes_on;
    bool did;            /* the questions asked in it have done something */
    bool spoilt;         /* and all had answered, and it fires on none of that */
} TfLook;

/* What the thread reads is asked for LOOK from here to tf_look_rest; *READS:
 * whether anybody could change it meanwhile.  RUNS_CODE: a question may act.
 * False where the host cannot begin the step. */
static bool tf_look_read(TfLook *look, const CettaTransformHost *host,
                         bool runs_code, bool *reads) {
    if (!look->host) {
        look->host = host;
        look->step = runs_code && host->steps
            ? host->steps->open(host->context, look->goes_on) : NULL;
    }
    *reads = look->step || cetta_shared_transition_scope_active();
    if (look->step)
        return host->steps->enter(look->step);
    if (*reads && !look->own.reads) {
        space_look_read(&look->own);
        if (look->claim)
            space_claim_look(&look->claim, &look->own);
    }
    return true;
}

static void tf_look_rest(TfLook *look) {
    if (look->step)
        look->host->steps->rest(look->step);
    else
        space_look_rest(&look->own);
}

static CettaLook *tf_look_asked(TfLook *look) {
    return look->step ? look->host->steps->look(look->step) : &look->own;
}

static bool tf_look_acted(const TfLook *look) {
    return look->step && look->host->steps->acted(look->step);
}

/* Whether another branch has changed what LOOK read.  INTERRUPTED: the reading
 * was stopped; the news itself can only have stopped a step that does not go
 * on, and any other interruption ends the evaluation. */
static bool tf_look_changed(TfLook *look, bool interrupted) {
    return look->step && !look->goes_on
        ? look->host->steps->told(look->step)
        : !interrupted && space_look_told(tf_look_asked(look));
}

typedef struct TfWaiting TfWaiting;
static bool tf_waiting_lands(void *context);
static CettaTransformStepFate tf_waiting_commit(TfLook *look, Atom *source, Arena *a,
                                                TfPending *pending, Atom **error);

/* What the questions of LOOK did is done now, together with OUTCOME, and the
 * answers that wait in PENDING, if any, wait on outside its step.  False where
 * another branch came before it, and nothing is done.  Of a reading that was
 * interrupted nothing is done either, and an error that names SOURCE may take
 * the place of *ANSWER. */
static bool tf_look_commit(TfLook *look, Atom *source, Arena *a, TfPending *pending,
                           CettaTransformOutcome *outcome, Atom **answer) {
    if (*outcome == CETTA_TRANSFORM_INTERRUPTED || !tf_look_acted(look))
        return true;
    Atom *error = NULL;
    bool fired = *outcome == CETTA_TRANSFORM_FIRED;
    if (!fired)
        space_look_settle();
    CettaTransformStepFate fate = pending && pending->items
        ? tf_waiting_commit(look, source, a, pending, &error)
        : look->host->steps->commit(look->step, source, a, &error, NULL, NULL);
    if (!fired)
        space_look_settled(fate == CETTA_TRANSFORM_STEP_STANDS);
    if (fate == CETTA_TRANSFORM_STEP_BROKEN) {
        *outcome = error ? CETTA_TRANSFORM_ERROR : CETTA_TRANSFORM_INTERRUPTED;
        if (error)
            *answer = error;
    }
    return fate != CETTA_TRANSFORM_STEP_LOST;
}

/* LOOK begins again: nothing of it has happened.  Some branch has gone on each
 * time. */
static void tf_look_again(TfLook *look) {
    tf_trace_again();
    if (look->step) {
        look->host->steps->again(look->step);
        space_look_settled(false);
        space_claim_end(&look->claim);
        return;
    }
    (void)space_claim_again(&look->claim, &look->own, false);
    space_look_end(&look->own);
    (void)space_claim_wait(look->claim, NULL);
}

/* LOOK is over, and what was not committed has not happened. */
static void tf_look_end(TfLook *look) {
    if (look->step)
        look->host->steps->close(look->step);
    look->step = NULL;
    space_look_end(&look->own);
    space_claim_end(&look->claim);
}

/* LOOK is over: whether another branch changed what it read, so that who
 * looked looks again, with *CLAIM, unless he was INTERRUPTED.  Some branch has
 * gone on each time. */
static bool tf_look_lost(CettaLook *look, bool interrupted, CettaClaim **claim) {
    bool lost = !interrupted && space_look_told(look);
    if (lost)
        (void)space_claim_again(claim, look, false);
    space_look_end(look);
    if (lost) {
        tf_trace_again();
        (void)space_claim_wait(*claim, NULL);
    } else {
        space_claim_end(claim);
    }
    return lost;
}

static bool tf_candidate_cursor_open(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    const TfPlan *prepared, CettaTransformCandidateCursor **cursor_out) {
    (void)program;
    if (cursor_out)
        *cursor_out = NULL;
    if (!cursor_out || !a || !call || call->kind != ATOM_EXPR ||
        call->expr.len != 4u || !host || !host->resolve_space ||
        !host->remove_atom || !host->add_atom || !host->evaluate || host->logic || host->environment)
        return false;
    CettaTransformCandidateCursor *cursor = cetta_malloc(sizeof(*cursor));
    if (!cursor)
        return false;
    *cursor = (CettaTransformCandidateCursor){0};
    /* Fresh candidate terms belong to the cursor, not the process-wide
     * interner. Escaping proposals are copied into the answer arena. */
    arena_init_detached(&cursor->scratch);
    cursor->fire = (TfFire){
        .host = host,
        .scratch = &cursor->scratch,
        .answer_arena = a,
        .template_atom = call->expr.elems[3],
        .scope = &cursor->scope,
        .propose = true,
    };
    TfPlanner planner = {host, call->expr.elems[1]};
    bool ok = tf_plan_use(&planner, &cursor->fire.plan, call->expr.elems[2], prepared) &&
        !cursor->fire.plan.has_bound && !cursor->fire.plan.has_all &&
        !cursor->fire.plan.has_let &&
        bindings_builder_init(&cursor->fire.builder, NULL);
    size_t count = cursor->fire.plan.len;
    if (ok && count > 0u) {
        cursor->levels = cetta_malloc(count * sizeof(*cursor->levels));
        ok = cursor->levels != NULL;
    }
    if (ok && cursor->levels)
        memset(cursor->levels, 0, count * sizeof(*cursor->levels));
    __attribute__((cleanup(tf_step_close))) TfSection moment = {0};
    if (ok && CETTA_COORDINATION_ACTIVE())
        ok = tf_plan_hold(&moment, &planner, &cursor->fire.plan, true, NULL, NULL,
                          &cursor->scratch) == TF_HELD;
    for (size_t i = 0u; ok && i < count; i++) {
        TfConjunct *c = &cursor->fire.plan.items[i];
        if ((c->kind != TF_READ && c->kind != TF_TAKE) || c->joint || c->part ||
            atom_has_vars(c->space_ref)) {
            ok = false;
            break;
        }
        c->space = NULL;
        space_match_scan_init_empty(&cursor->levels[i].unstarted);
        space_match_scan_init_empty(&cursor->levels[i].active);
        ok = host->resolve_space(host->context, c->space_ref, &c->space);
    }
    for (size_t i = 0u; ok && i < count; i++) {
        TfConjunct *c = &cursor->fire.plan.items[i];
        /* Capture every level's frontier before the first publication, all at
         * one moment.  The unstarted scan is never advanced; each entry clones
         * its pinned occurrences and selection state, including after the
         * space detaches. */
        if (c->space && space_match_scan_open(&cursor->levels[i].unstarted,
                c->space, &cursor->scratch, c->pattern,
                tf_scan_order(host, c), NULL) != SPACE_MATCH_CURSOR_READY) {
            ok = false;
            break;
        }
        cursor->levels[i].clashes = tf_cursor_level_clashes(&cursor->fire.plan, i);
        if (cursor->levels[i].clashes &&
            space_entry_open_watching(c->space, &cursor->levels[i].claims))
            space_entry_watch(c->space, c->pattern);
    }
    if (!ok) {
        cetta_transform_candidate_cursor_close(cursor);
        return false;
    }
    cursor->fire.plan.propose_len = count;
    cursor->search = tc_find_start(count);
    *cursor_out = cursor;
    cursor->opened = true;
    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_OPEN, 1u);
    if (transform_trace())
        fprintf(stderr, "[transform] candidate cursor opened (%zu levels)\n", count);
    tf_cursor_note_bytes(cursor);
    return true;
}

bool cetta_transform_candidate_cursor_open(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    CettaTransformCandidateCursor **cursor_out) {
    return tf_candidate_cursor_open(program, a, call, host, NULL, cursor_out);
}

static void tf_cursor_backtrack(CettaTransformCandidateCursor *cursor,
                                    size_t at) {
    TfFire *f = &cursor->fire;
    TfCursorLevel *level = &cursor->levels[at];
    /* Rollback releases scratch syntax and binding history.  Preserve their
     * high-water mark before a failed match or successful yield can erase it. */
    tf_cursor_note_bytes(cursor);
    bindings_builder_rollback(&f->builder, level->candidate_binding);
    arena_reset(&cursor->scratch, level->candidate_origin);
    f->entries.len = level->entries_origin;
}

/* Begin the point a later level is read at, which is its capture's where the
 * conjunct still names the captured space in the state the capture read.  The
 * point holds that space and journals the writes the pattern's head may meet.
 * A space read atom by atom (a small or a strict one) has nothing to choose. */
static bool tf_cursor_point_begin(TfFire *f, const TfConjunct *c,
                                  TfCursorLevel *level) {
    Space *named = NULL;
    if (!f->host->resolve_space(f->host->context, c->space_ref, &named) ||
        named != c->space)
        return false;
    CETTA_SCOPED_SPACE_MATCHES(point, named, c->pattern);
    if (!space_read_token_unmoved(
            space_match_scan_read(&level->unstarted), named) ||
        space_match_reads_occurrences(named, space_length64(named)) ||
        !space_entry_open_watching(named, &level->entry))
        return false;
    space_entry_watch(named, c->pattern);
    level->offer = space_occurrence_cursor_offer(&level->unstarted.cursor);
    return level->entry.space == named;
}

static void tf_places_free(TfPlaces *places) {
    free(places->atoms);
    free(places->again);
    free(places->slots);
    *places = (TfPlaces){0};
}

static uint32_t *tf_places_slot(const TfPlaces *places, AtomId atom) {
    uint32_t at = (uint32_t)((uint64_t)atom * UINT64_C(0x9E3779B97F4A7C15) >> 32);
    for (at &= places->mask; places->slots[at] &&
         places->atoms[places->slots[at] - 1u] != atom; at = (at + 1u) & places->mask)
        continue;
    return &places->slots[at];
}

/* Read the places off CAPTURE, which is not advanced.  False when it cannot be read or
 * out of memory. */
static bool tf_places_read(TfPlaces *places, const SpaceMatchScan *capture) {
    SpaceMatchScan scan;
    space_match_scan_init_empty(&scan);
    if (!space_match_scan_clone(capture, &scan))
        return false;
    size_t cap = 0u;
    SpaceMatchScanOccurrence occurrence;
    SpaceMatchScanStep step;
    while ((step = space_match_scan_next_occurrence(&scan, &occurrence)) ==
               SPACE_MATCH_SCAN_OCCURRENCE &&
           occurrence.id != CETTA_ATOM_ID_NONE) {
        if (places->len == cap) {
            cap = cap ? 2u * cap : 64u;
            AtomId *atoms = cap <= UINT32_MAX / 4u
                ? realloc(places->atoms, cap * sizeof(*atoms)) : NULL;
            if (!atoms)
                break;
            places->atoms = atoms;
        }
        places->atoms[places->len++] = occurrence.id;
    }
    space_match_scan_release(&scan);
    uint32_t slots = 16u;
    while (slots < 2u * places->len)
        slots *= 2u;
    if (step == SPACE_MATCH_SCAN_END) {
        places->mask = slots - 1u;
        places->again = malloc(((size_t)places->len + 1u) * sizeof(*places->again));
        places->slots = calloc(slots, sizeof(*places->slots));
    }
    if (!places->again || !places->slots) {
        tf_places_free(places);
        return false;
    }
    for (uint32_t place = places->len; place-- > 0u;) {
        uint32_t *first = tf_places_slot(places, places->atoms[place]);
        places->again[place] = *first;
        *first = place + 1u;
    }
    return true;
}

static int tf_place_compare(const void *left, const void *right) {
    uint64_t a = *(const uint64_t *)left, b = *(const uint64_t *)right;
    return (a > b) - (a < b);
}

/* List what SELECTOR may meet in the order of LEVEL's capture, as if that were walked: an
 * atom stands at each of its places there for as long as an equal one is in the space,
 * also when those that stood there have gone and others came.  One that is not there now
 * may be again when its turn comes. */
static bool tf_cursor_list_in_place(TfCursorLevel *level, const Space *space,
                                    Atom *selector) {
    const TermUniverse *universe = NULL;
    AtomId *ids = NULL;
    CettaCount held = 0u, len = 0u;
    if (!space_entry_candidate_ids(&level->entry, selector, &universe, &ids, &held, &len))
        return false;
    TfPlaces *places = &level->places;
    bool ok = len <= level->offer && len <= SIZE_MAX / 16u &&
        universe == space_match_scan_universe(&level->unstarted) &&
        (places->slots || tf_places_read(places, &level->unstarted));
    /* A place is told apart by its lowest bit from the same one of an atom that has gone.
     * Equal atoms are listed as often as they were there: each place counts once. */
    uint64_t *at = ok ? malloc(((size_t)len + 1u) * sizeof(*at)) : NULL;
    size_t atoms = 0u, count = 0u;
    for (CettaCount i = 0u; at && i < len; i++) {
        uint32_t place = *tf_places_slot(places, ids[i]);
        if (place)
            at[atoms++] = (uint64_t)place << 1u | (i >= held);
    }
    free(ids);
    if (atoms > 1u)
        qsort(at, atoms, sizeof(*at), tf_place_compare);
    size_t apart = 0u;
    for (size_t i = 0u; i < atoms; i++)
        if (apart == 0u || at[apart - 1u] >> 1u != at[i] >> 1u) {
            at[apart++] = at[i];
            for (uint32_t place = (uint32_t)(at[i] >> 1u); place;
                 place = places->again[place - 1u])
                count++;
        }
    if (at && count > atoms) {
        uint64_t *more = realloc(at, count * sizeof(*at));
        if (!more) {
            free(at);
            return false;
        }
        at = more;
    }
    size_t all = apart;
    for (size_t i = 0u; i < apart; i++)
        for (uint32_t place = places->again[(at[i] >> 1u) - 1u]; place;
             place = places->again[place - 1u])
            at[all++] = (uint64_t)place << 1u | (at[i] & 1u);
    if (all > apart)
        qsort(at, all, sizeof(*at), tf_place_compare);
    level->listed = at ? malloc((all + 1u) * sizeof(*level->listed)) : NULL;
    level->gone = level->listed ? malloc((all + 1u) * sizeof(*level->gone)) : NULL;
    for (size_t i = 0u; level->gone && i < all; i++) {
        level->listed[i] = term_universe_get_atom(
            universe, places->atoms[(at[i] >> 1u) - 1u]);
        level->gone[i] = at[i] & 1u;
    }
    free(at);
    level->listed_len = level->gone ? all : 0u;
    level->listed_from = space_read_token(space);
    return level->gone != NULL;
}

/* Whether LEVEL lists one more atom.  One that had gone when the list was made is passed
 * over while the space stands as it stood then. */
static bool tf_cursor_lists_more(TfCursorLevel *level, const Space *space) {
    if (level->gone && level->listed_next < level->listed_len &&
        level->gone[level->listed_next] &&
        space_read_token_unmoved(level->listed_from, space))
        while (level->listed_next < level->listed_len && level->gone[level->listed_next])
            level->listed_next++;
    return level->listed_next < level->listed_len;
}

/* Enter a later level at the atoms its pattern under the bindings so far may
 * meet, as match reads a conjunction's later patterns (space.h, "Entry
 * reads"): in the space as it is while no write since the level's point
 * concerns it, and after one in the space as it stood at that point.  The
 * matcher still decides each atom on the pattern as written.  False: the
 * level reads its capture.  It does so from then on once a choice fails,
 * once it offers more atoms than the capture, and once an ordered space is
 * written, whose atoms then no longer come in its order; it always does so
 * under a meter, whose charges are the capture's scan. */
static bool tf_cursor_choose(CettaTransformCandidateCursor *cursor, size_t at) {
    TfFire *f = &cursor->fire;
    TfCursorLevel *level = &cursor->levels[at];
    const TfConjunct *c = &f->plan.items[at];
    if (at == 0u || level->as_captured || f->host->spend)
        return false;
    Atom *selector = tf_apply(f, c->pattern);
    if (!selector || atom_eq(selector, c->pattern))
        return false;
    bool chosen = level->entry.space || tf_cursor_point_begin(f, c, level);
    if (chosen) {
        CETTA_SCOPED_SPACE_MATCHES(choice, c->space, c->pattern);
        if (!space_entry_written_at(c->space, &level->entry)) {
            level->active_owned = space_match_scan_open(&level->active,
                c->space, &cursor->scratch, selector,
                tf_scan_order(f->host, c), NULL) == SPACE_MATCH_CURSOR_READY;
            chosen = level->active_owned &&
                space_occurrence_cursor_offer(&level->active.cursor) <= level->offer;
        } else {
            selector = match_index_selector(&cursor->scratch, selector, NULL);
            chosen = selector && space_plan_plain_bag(c->space) &&
                (tf_scan_order(f->host, c) == SPACE_MATCH_SCAN_ARRIVAL_ORDER
                     ? tf_cursor_list_in_place(level, c->space, selector)
                     : space_entry_candidates(&level->entry, selector, &level->listed,
                                              &level->listed_len) &&
                       level->listed_len <= level->offer);
            level->from_list = chosen;
        }
    }
    if (!chosen) {
        tf_cursor_release_level(level);
        space_entry_close(&level->entry);
        level->as_captured = true;
    }
    return chosen;
}

CettaTransformOutcome cetta_transform_candidate_cursor_next(
    CettaTransformCandidateCursor *cursor, Atom **proposal_out) {
    if (proposal_out)
        *proposal_out = NULL;
    if (!cursor || !proposal_out)
        return CETTA_TRANSFORM_DECLINED;
    if (cursor->finished)
        return CETTA_TRANSFORM_NONE;
    TfFire *f = &cursor->fire;
    if (f->interrupted)
        return CETTA_TRANSFORM_INTERRUPTED;
    TcFindCursor *search = &cursor->search;
    TfStatus failure = TF_CONTINUE;
    SpaceMatchScanOccurrence occurrence;
    while (search->action != TC_FIND_EXHAUSTED) {
        if (search->action == TC_FIND_CHECK) {
            if (!tf_spend(f)) {
                failure = TF_INTERRUPTED;
                break;
            }
            bool met = true, read = true;
            for (size_t i = 1u; met && read && i < search->count; i++)
                if (cursor->levels[i].clashes)
                    read = tf_cursor_claim_met(cursor, i, &met);
            if (!read) {
                failure = TF_FAIL;
                break;
            }
            if (!met) {
                tc_find_reply(search, false);
                continue;
            }
            *proposal_out = tf_proposal_atom(f);
            if (!*proposal_out) {
                failure = TF_FAIL;
                break;
            }
            size_t n = f->entries.len;
            cetta_runtime_stats_add(
                CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_CANDIDATE, 1u);
            cetta_runtime_stats_add(
                CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_PROPOSAL_ALLOC,
                (uint64_t)(2u + 4u * n));
            if (transform_trace()) {
                fprintf(stderr, "[transform] candidate cursor proposal ");
                atom_print(*proposal_out, stderr);
                fprintf(stderr, "\n");
            }
            /* The proposal owns its syntax. Restore the solver now, so
             * calls between answers never see speculative bindings. */
            tc_find_reply(search, true);
            tc_find_reply(search, false);
            if (search->action == TC_FIND_RESTORE) {
                tf_cursor_backtrack(cursor, search->at);
                tc_find_reply(search, false);
            } else {
                cursor->finished = true;
            }
            return CETTA_TRANSFORM_FIRED;
        }
        size_t at = search->at;
        TfCursorLevel *level = &cursor->levels[at];
        TfConjunct *c = &f->plan.items[at];
        if (search->action == TC_FIND_OPEN) {
            tf_observe_query(f, c->space, c->space_ref, c->pattern);
            if (!tf_spend(f)) {
                failure = TF_INTERRUPTED;
                break;
            }
            level->arena_origin = arena_mark(&cursor->scratch);
            level->binding_origin = bindings_builder_save(&f->builder);
            level->entries_origin = f->entries.len;
            level->candidate_origin = level->arena_origin;
            level->candidate_binding = level->binding_origin;
            if (c->space && !tf_cursor_choose(cursor, at)) {
                if (!space_match_scan_clone(&level->unstarted,
                                            &level->active)) {
                    failure = TF_FAIL;
                    break;
                }
                level->active_owned = true;
            }
            tc_find_reply(search, true);
            continue;
        }
        if (search->action == TC_FIND_RESTORE) {
            tf_cursor_backtrack(cursor, at);
            tc_find_reply(search, false);
            continue;
        }
        if (search->action == TC_FIND_CLOSE) {
            /* Active selection buffers and this level's scratch high-water mark
             * disappear here even when the whole traversal yields no proposal. */
            tf_cursor_note_bytes(cursor);
            bindings_builder_rollback(&f->builder, level->binding_origin);
            arena_reset(&cursor->scratch, level->arena_origin);
            f->entries.len = level->entries_origin;
            tf_cursor_release_level(level);
            tc_find_reply(search, false);
            continue;
        }
        if (search->action == TC_FIND_FETCH) {
            if (!tf_spend(f)) {
                failure = TF_INTERRUPTED;
                break;
            }
            SpaceMatchScanStep step = level->from_list
                ? (tf_cursor_lists_more(level, c->space) ? SPACE_MATCH_SCAN_OCCURRENCE
                                                          : SPACE_MATCH_SCAN_END)
                : c->space
                ? tf_scan_next(&level->active, &occurrence)
                : SPACE_MATCH_SCAN_END;
            if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) {
                failure = TF_FAIL;
                break;
            }
            tc_find_reply(search, step == SPACE_MATCH_SCAN_OCCURRENCE);
            continue;
        }
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_SCAN_OCCURRENCE, 1u);
        level->candidate_origin = arena_mark(&cursor->scratch);
        Atom *candidate = level->from_list ? level->listed[level->listed_next++]
            : space_match_scan_occurrence_received(&level->active, occurrence, &cursor->scratch);
        if (transform_trace()) {
            fprintf(stderr, "[transform] candidate cursor occurrence %zu ", at);
            atom_print(candidate, stderr);
            fprintf(stderr, "\n");
        }
        level->candidate_binding = bindings_builder_save(&f->builder);
        if (!candidate) {
            tc_find_reply(search, false);
            continue;
        }
        if (atom_has_vars(candidate)) {
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            if (!cetta_frame_identity_scope_try(f->scope, &epoch)) {
                failure = TF_FAIL;
                break;
            }
            candidate = tf_open_row(f, &cursor->scratch, candidate, epoch);
            if (!candidate) {
                failure = TF_FAIL;
                break;
            }
        }
        if (!tf_match_in(f, &cursor->scratch, c->pattern, candidate)) {
            tc_find_reply(search, false);
            continue;
        }
        if (!tf_entries_push(&f->entries, (TfEntry){
                .access = c->access, .space_ref = c->space_ref, .space = c->space, .atom = candidate})) {
            failure = TF_FAIL;
            break;
        }
        tc_find_reply(search, true);
    }
    tf_cursor_note_bytes(cursor);
    cursor->finished = true;
    if (transform_trace())
        fprintf(stderr, "[transform] candidate cursor stopped: %d\n", (int)failure);
    if (failure == TF_INTERRUPTED || f->interrupted)
        return CETTA_TRANSFORM_INTERRUPTED;
    if (failure == TF_ERROR || f->effects)
        return CETTA_TRANSFORM_ERROR;
    return failure == TF_FAIL ? CETTA_TRANSFORM_DECLINED
                              : CETTA_TRANSFORM_NONE;
}

void cetta_transform_candidate_cursor_close(
    CettaTransformCandidateCursor *cursor) {
    if (!cursor)
        return;
    if (cursor->opened)
        tf_cursor_note_bytes(cursor);
    if (cursor->levels) {
        for (size_t i = 0u; i < cursor->fire.plan.len; i++) {
            tf_cursor_release_level(&cursor->levels[i]);
            space_match_scan_release(&cursor->levels[i].unstarted);
            tf_places_free(&cursor->levels[i].places);
            space_entry_close(&cursor->levels[i].entry);
            space_entry_close(&cursor->levels[i].claims);
        }
    }
    free(cursor->levels);
    free(cursor->fire.entries.items);
    free(cursor->fire.plan.items);
    bindings_builder_free(&cursor->fire.builder);
    cetta_frame_identity_scope_clear(&cursor->scope);
    arena_free(&cursor->scratch);
    bool opened = cursor->opened;
    free(cursor);
    if (opened)
        cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_CLOSE, 1u);
}

typedef struct TfAnswers {
    Atom **items;
    size_t len, cap;
    bool count_only;
    bool open_result;
    bool protocol;
} TfAnswers;

static bool tf_rest_on(TfFire *f);
static bool tf_own_aside(TfFire *f, size_t met, TfEntries *kernel);
static CettaReadMark tf_begin_extension(const TfFire *f);
static void tf_end_extension(TfFire *f, const CettaReadMark *mark, bool named);

static TfStatus tf_read_answer(TfFire *f, const TfFiring *row, bool *accepted);

/* A pure refinement can bind variables that do not occur in any
 * pattern. Record the resulting substitution as tells, so a detached
 * decision checks the same question as a lent binding frame. This is
 * captured before instance construction and includes framed bindings. */
static bool tf_capture_tells(TfFire *f, TfFiring *firing) {
    if ((!f->host->logic || !f->host->logic->refine) && !f->host->environment)
        return true;
    Bindings *b = tf_bindings(f);
    size_t count = 0;
    if (!bindings_current_binding_count(b, &count) ||
        count > SIZE_MAX / sizeof(CettaTransformEquation))
        return false;
    if (!count) return true;
    firing->environment = arena_alloc(f->scratch, count * sizeof(*firing->environment));
    if (!firing->environment) return false;
    BindingsIterator it = {.bindings = b};
    Binding entry;
    while (bindings_iterator_next(&it, &entry)) {
        if (firing->assignments >= count) return false;
        Atom *name = binding_variable_atom(f->scratch, &entry);
        Atom *value = name ? bindings_apply_if_vars(b, f->scratch, name) : NULL;
        if (!value) return false;
        firing->environment[firing->assignments++] = (CettaTransformEquation){name, value};
    }
    return firing->assignments == count;
}

static TfStatus tf_finish(TfFire *f) {
    if (f->plan.has_let) { /* else the commit asks at once (tf_valid) */
        bool met;
        TfStatus status = tf_claims_met(f, &met);
        if (status != TF_CONTINUE || !met)
            return status;
    }
    TfFiring firing = {0};
    if ((!f->reads_answers || f->reads_answers->protocol) && f->host->decide_firing &&
        !tf_capture_tells(f, &firing))
        return f->effects ? TF_ERROR : TF_FAIL;
    Atom *instance = tf_apply(f, f->template_atom);
    if (instance && f->host->logic && f->host->logic->capture)
        instance = f->host->logic->capture(f->host->context, f->answer_arena, instance,
            bindings_builder_bindings(&f->builder));
    if (!instance)
        return f->effects ? TF_ERROR : TF_FAIL;
    /* The step with reads only: no branch changes the store, so each kernel
     * match fires, answering its instance. */
    if (f->reads_answers) {
        TfAnswers *answers = f->reads_answers;
        /* An open result must leave through the scoped caller. Do
         * not ask a ground publication carrier to reconstruct it. */
        if (answers->protocol) {
            if (atom_has_vars(instance)) return TF_FAIL;
            firing.instance = instance;
            bool accepted = false;
            TfStatus checked = tf_read_answer(f, &firing, &accepted);
            if (checked != TF_CONTINUE || !accepted) return checked;
        }
        if (answers->count_only) {
            bool split = tf_is_comma(f->template_atom);
            if (split && (instance->kind != ATOM_EXPR || instance->expr.len == 0u))
                return TF_FAIL;
            answers->open_result |= atom_has_vars(instance);
            CettaExprLen made = split ? instance->expr.len - 1u : 1u;
            if (made > SIZE_MAX - answers->len)
                return TF_FAIL;
            answers->len += (size_t)made;
            return TF_CONTINUE;
        }
        if (answers->len == answers->cap) {
            size_t cap = answers->cap ? answers->cap * 2u : 64u;
            Atom **items = cetta_realloc(answers->items, cap * sizeof(*items));
            if (!items)
                return TF_FAIL;
            answers->items = items;
            answers->cap = cap;
        }
        Atom *kept = atom_deep_copy(f->answer_arena, instance);
        if (!kept)
            return TF_FAIL;
        /* tf:split: a comma template gives its parts */
        if (!tf_is_comma(f->template_atom)) {
            answers->items[answers->len++] = kept;
            return TF_CONTINUE;
        }
        for (CettaExprLen k = 1u; k < kept->expr.len; k++) {
            if (answers->len == answers->cap) {
                size_t cap = answers->cap * 2u;
                Atom **items = cetta_realloc(answers->items, cap * sizeof(*items));
                if (!items)
                    return TF_FAIL;
                answers->items = items;
                answers->cap = cap;
            }
            answers->items[answers->len++] = kept->expr.elems[k];
        }
        return TF_CONTINUE;
    }
    firing.instance = instance;
    size_t met = f->entries.len;
    if (!tf_rest_on(f))
        return f->effects ? TF_ERROR : TF_FAIL;
    if (!f->extension) {
        TfEntries kernel = f->entries;
        size_t chosen = f->chosen;
        if (!tf_own_aside(f, met, &kernel))
            return f->effects ? TF_ERROR : TF_FAIL;
        TfStatus status = tf_candidate(f, &kernel, &firing, 1u);
        f->chosen = chosen;
        f->entries.len = met;
        return status;
    }
    if (f->firing_len == f->firing_cap) {
        size_t cap = f->firing_cap ? f->firing_cap * 2u : 8u;
        TfFiring *firings = cetta_realloc(f->firings, cap * sizeof(*firings));
        if (!firings)
            return f->effects ? TF_ERROR : TF_FAIL;
        f->firings = firings;
        f->firing_cap = cap;
    }
    size_t own = f->entries.len - f->extension_start;
    for (size_t i = 0u; i < own; i++)
        if (!tf_entries_push(&firing.entries,
                             f->entries.items[f->extension_start + i]))
            return f->effects ? TF_ERROR : TF_FAIL;
    f->entries.len = met;
    f->firings[f->firing_len++] = firing;
    return TF_CONTINUE;
}

static void tf_firings_free(TfFiring *firings, size_t len) {
    for (size_t i = 0u; i < len; i++)
        free(firings[i].entries.items);
}

/* The kernel match is complete: every extension of it forms one candidate. */
static TfStatus tf_extend(TfFire *f, size_t at) {
    TfFiring *saved_firings = f->firings;
    size_t saved_len = f->firing_len, saved_cap = f->firing_cap;
    f->firings = NULL;
    f->firing_len = f->firing_cap = 0u;
    f->extension = true;
    f->unmet = false;
    size_t met = f->extension_start = f->entries.len;
    size_t candidates = f->candidate_len;
    CettaReadMark mark = tf_begin_extension(f);
    TfStatus status = tf_search(f, at);
    f->extension = false;
    if (status == TF_CONTINUE && !f->unmet) {
        status = TF_ERROR;
        TfEntries kernel;
        size_t chosen = f->chosen;
        if (tf_rest_on(f) && (kernel = f->entries, tf_own_aside(f, met, &kernel)))
            status = tf_candidate(f, &kernel, f->firings, f->firing_len);
        f->chosen = chosen;
        f->entries.len = met;
    }
    tf_end_extension(f, &mark, f->host->reads && f->candidate_len > candidates);
    tf_firings_free(f->firings, f->firing_len);
    free(f->firings);
    f->firings = saved_firings;
    f->firing_len = saved_len;
    f->firing_cap = saved_cap;
    return status;
}

/* How many stored atoms `match` finds for `atom` in the condition's space. */
static TfStatus tf_stored_in(TfFire *f, const TfConjunct *c, Atom *atom,
                             size_t *out) {
    TfEntry entry = {.access = TF_TAKE, .space_ref = c->space_ref, .space = c->space, .atom = atom};
    return tf_stored(f, &entry, 0u, out) ? TF_CONTINUE
                                     : (f->effects ? TF_ERROR : TF_FAIL);
}

/* tf:distinct-tuples: the joint matches whose take positions are distinct
 * occurrences, no atom more often in the tuple than it is stored; in order. */
static TfStatus tf_distinct_tuples(TfFire *f, const TfConjunct *c,
                                   TfFound *found) {
    size_t kept = 0u;
    for (size_t t = 0u; t < found->len; t++) {
        Atom *tuple = tf_found_met(found, t);
        bool fits = true;
        for (CettaExprLen i = 1u; fits && i < tuple->expr.len; i++) {
            size_t occurrences = 0u, stored = 0u;
            for (CettaExprLen k = 1u; k < tuple->expr.len; k++)
                occurrences += atom_alpha_eq(tuple->expr.elems[k],
                                             tuple->expr.elems[i]) ? 1u : 0u;
            TfStatus status = tf_stored_in(f, c, tuple->expr.elems[i], &stored);
            if (status != TF_CONTINUE)
                return status;
            fits = occurrences <= stored;
        }
        if (fits) {
            if (found->met)
                found->met[kept] = found->met[t];
            found->items[kept++] = found->items[t];
        }
    }
    found->len = kept;
    return TF_CONTINUE;
}

/* A take-mode joint collect's footprint: the atoms that take part in some
 * joint match (tf:participants, in order of first appearance), each with
 * every stored copy (tf:every-copy-onto). */
static TfStatus tf_participant_copies(TfFire *f, const TfConjunct *c,
                                      const TfFound *found) {
    size_t first = f->entries.len;
    for (size_t t = 0u; t < found->len; t++) {
        Atom *tuple = tf_found_met(found, t);
        for (CettaExprLen i = 1u; i < tuple->expr.len; i++) {
            Atom *a = tuple->expr.elems[i];
            bool seen = false;
            for (size_t e = first; !seen && e < f->entries.len; e++)
                seen = atom_alpha_eq(f->entries.items[e].atom, a);
            if (seen)
                continue;
            size_t stored = 0u;
            TfStatus status = tf_stored_in(f, c, a, &stored);
            if (status != TF_CONTINUE)
                return status;
            for (size_t k = 0u; k < stored; k++)
                if (!tf_entries_push(&f->entries, (TfEntry){
                        .access = TF_TAKE, .space_ref = c->space_ref, .space = c->space, .atom = a}))
                    return f->effects ? TF_ERROR : TF_FAIL;
        }
    }
    return TF_CONTINUE;
}

/* The distinct variables of E, in order of first occurrence, pushed onto
 * *VARS (a cetta_malloc'd array). */
static bool tf_collect_vars(Atom *e, Atom ***vars, size_t *len, size_t *cap) {
    if (e->kind == ATOM_VAR) {
        for (size_t i = 0u; i < *len; i++)
            if (var_id_eq((*vars)[i]->var_id, e->var_id))
                return true;
        if (*len == *cap) {
            size_t grown = *cap ? *cap * 2u : 8u;
            Atom **items = cetta_realloc(*vars, grown * sizeof(*items));
            if (!items)
                return false;
            *vars = items;
            *cap = grown;
        }
        (*vars)[(*len)++] = e;
        return true;
    }
    if (e->kind == ATOM_EXPR && atom_has_vars(e))
        for (CettaExprLen i = 0u; i < e->expr.len; i++)
            if (!tf_collect_vars(e->expr.elems[i], vars, len, cap))
                return false;
    return true;
}

/* The tuple of the variables ATOM holds. Of a let's code under the
 * firing's bindings, those are the ones its evaluation may bind. */
static Atom *tf_variable_tuple(TfFire *f, Atom *atom) {
    Atom **vars = NULL;
    size_t len = 0u, cap = 0u;
    Atom *tuple = tf_collect_vars(atom, &vars, &len, &cap)
        ? atom_expr(f->scratch, vars, (CettaExprLen)len) : NULL;
    free(vars);
    return tuple;
}

/* The variables of the code of the let at AT that the rest of the transform names:
 * an answer is its value and what it gave these. Any other variable of the
 * code is the code's own business. */
static Atom *tf_open_variables(TfFire *f, size_t at) {
    TfConjunct *let = &f->plan.items[at];
    if (let->open) return let->open;
    Atom **code = NULL, **rest = NULL;
    size_t code_len = 0u, code_cap = 0u, rest_len = 0u, rest_cap = 0u;
    Atom *ends[] = {f->template_atom, f->destination ? f->destination->space_ref : NULL};
    bool ok = tf_collect_vars(let->expression, &code, &code_len, &code_cap);
    for (size_t i = 0u; ok && i < sizeof(ends) / sizeof(*ends); i++)
        ok = !ends[i] || tf_collect_vars(ends[i], &rest, &rest_len, &rest_cap);
    for (size_t i = 0u; ok && i < f->plan.len; i++) {
        const TfConjunct *c = &f->plan.items[i];
        Atom *parts[] = {c->space_ref, c->pattern, c->own ? NULL : c->collection,
                         i == at ? NULL : c->expression};
        for (size_t k = 0u; ok && k < sizeof(parts) / sizeof(*parts); k++)
            ok = !parts[k] || tf_collect_vars(parts[k], &rest, &rest_len, &rest_cap);
    }
    size_t open = 0u;
    for (size_t i = 0u; ok && i < code_len; i++)
        for (size_t k = 0u; k < rest_len; k++)
            if (var_id_eq(code[i]->var_id, rest[k]->var_id)) {
                code[open++] = code[i];
                break;
            }
    if (ok) let->open = atom_expr(f->scratch, code, (CettaExprLen)open);
    free(code);
    free(rest);
    return let->open;
}

/* Ranks count copies within a joint alpha class, local to this one
 * invocation. Count before the result pattern or later checks filter
 * anything. The hash selects a bucket only. */
typedef struct TfLetClass {
    Atom *answer;
    size_t count;
    struct TfLetClass *next;
} TfLetClass;

static bool tf_let_rank(Arena *arena, TfLetClass **classes, size_t len,
                        Atom *answer, size_t *rank) {
    if (len <= 1u) {
        *rank = 0u;
        return true;
    }
    TfLetClass **slot = &classes[cetta_term_key_of_atom(answer) % len];
    for (TfLetClass *p = *slot; p; p = p->next) {
        if (atom_alpha_eq(p->answer, answer)) {
            *rank = p->count++;
            return true;
        }
    }
    TfLetClass *fresh = arena_alloc(arena, sizeof(*fresh));
    if (!fresh)
        return false;
    *fresh = (TfLetClass){answer, 1u, *slot};
    *slot = fresh;
    *rank = 0u;
    return true;
}

/* Revalidate the very answer that gave rise to this branch. Choosing a
 * different substitution would silently replace the caller's proof.
 * A closed calculation over changed inputs (e.g. a shrinking collection)
 * may produce a new value when both evaluations had just one answer.
 * For closed choices retain only the selected value. */
static bool tf_let_replays(const TfConjunct *c, Atom *answer,
                           bool closed, size_t count, size_t *seen) {
    Atom *old = c->answer->expr.elems[1];
    bool same;
    if (c->choice != TF_LET_OPEN_CALL && closed &&
        !atom_alpha_eq(old->expr.elems[1], answer->expr.elems[1]))
        same = ((c->choice == TF_LET_CLOSED_ONE ||
                 c->choice == TF_LET_INTEGER_TEST) && count == 1u) ||
               atom_alpha_eq(old->expr.elems[0], answer->expr.elems[0]);
    else
        same = atom_alpha_eq(old, answer);
    return same && (*seen)++ == (uint64_t)c->answer->expr.elems[0]->ground.ival;
}

typedef struct {
    Atom *answer;
    size_t first;
} TfLetGroup;

/* ── What the code of a let read ──────────────────────────────────────────
 * The commit comes after the code ran, and something the code read may have
 * changed by then: another alternative of the same code, a firing of one of
 * its answers or another thread can have written it.  An answer rests on
 * what was read on its own path of the search (read_log.h), and the commit
 * asks of each such reading that no one else changed it since.  What the
 * path wrote itself does not count: a clock's tick reads the time and
 * replaces it, and stands although the time it read is over.
 *
 *  - A path that read a state's value and then replaced that very value
 *    asks nothing more of it, and a value it had left there itself it knows.
 *  - Of a space, no one else may have changed an atom the pattern can match.
 *    A path that went on from one atom that a match met asks only for that
 *    copy, until it removes the copy itself.
 *  - A location that had no space must have none still, or one in which the
 *    pattern matches nothing.
 *  - Evaluation reads the equations and declarations of its space.  They have
 *    to be as they were read, or as the path's own writes left them.  Code
 *    that did something has happened: it is not asked again, and definitions
 *    that others change later leave its answer alone.
 *  - A memoized or tabled function has the answer it gave until its memory
 *    goes, whatever has become of what that answer was made of.
 *  - A space that ended with the code that had it is changed by nobody.
 *
 * Where one of them no longer holds, code that only looked is asked again
 * (tf_let_again).
 *
 * Beside other branches the code runs inside a step, which writes to a copy
 * in place of a space (CettaTransformHost.step_copy).  What was read of the
 * space rests on both then: on the space, and on what the step has written to
 * its copy.  The two are one subject here.
 *
 * Each reading and each write is noted once, and a note can stand on several
 * paths.  The notes live as long as the attempt. */
typedef struct TfLink {
    struct TfLink *next;
    uint64_t key;
} TfLink;

typedef struct {
    TfLink **slots;
    size_t len, cap;
} TfTable;

typedef struct TfNote TfNote;

/* What one path wrote to a subject, as it is found from the path's end: a
 * condition that names the run comes to know the writes before it too. */
typedef struct {
    uint64_t replaced;          /* by the earliest write found so far, */
    const Space *in;            /* in this one, of a space and its copies */
    const TfNote *last;         /* the last of the writes that follow that one
                                 * without anyone else's between them */
    const SpaceEntry *edits;    /* where the journal of a space that the path
                                 * has made itself goes on */
    SpaceEntrySteps *steps;     /* of a space: all of them, the latest first */
    size_t len, cap, sorted;
} TfRun;

/* A space, its program, a state, a named state, or a location that had no
 * space. */
typedef struct {
    TfLink link;
    TfKind kind;                /* TF_PROBE, TF_PROGRAM, TF_STATE, TF_NAMED
                                 * or TF_MEMORY */
    const void *thing;          /* the space, as the program names it, the cell
                                 * or the registry; NULL for a location or the
                                 * memory */
    Atom *name;                 /* of a location or a named state */
    TfTable patterns, copies;
    const TfNote *wrote;        /* the latest write */
    /* Of a space, the steps that the code has made in its journal since the
     * last write that was published; PARTED where others' lie between them. */
    SpaceEntrySteps steps;
    bool parted;
    bool over;                  /* the space has ended */
    /* Of a program, the revision its space had when it was last seen, and how
     * many changes it had had then (tf_program).  Of the memory, its number and
     * how many of the steps to it had been this thread's. */
    uint64_t revision, serial;
    /* Of the path being read: what is sure to be its own, and a part of what
     * was joined to it (cetta_read_log_back).  OPEN is one more than the
     * place of the condition for a value that an earlier write of the path
     * may have left. */
    struct TfNow {
        uint32_t walk, part;
        TfRun *run;
        size_t open;
    } now[2];
} TfSubject;

/* Readings of a subject by one pattern, or of all of it. */
typedef struct {
    TfLink link;
    Atom *pattern;              /* NULL for all */
    TfNote *latest;
    uint32_t let;               /* a reading is the condition AT of this let */
    size_t at;
} TfPattern;

/* A reading, or a write (BY is NULL). */
struct TfNote {
    CettaReadReport report;     /* first */
    TfSubject *of;
    TfPattern *by;
    uint64_t version;           /* what was read, or what the write replaced: a
                                 * state's image, a name's or space's revision, 0
                                 * where there was no space */
    uint64_t left;              /* what the write left */
    const TfKnowledge *known;   /* of a program: the permissions it ran by */
    TfHeld *held;               /* the condition for a path that wrote nothing
                                 * there */
};

/* The note of a space or a location. */
typedef struct {
    TfNote note;                /* first */
    SpaceReadToken token;       /* as read, or as the write left it */
    const SpaceEntry *edits;    /* of a reading, or of a write that made the
                                 * space: where the space's journal goes on, or
                                 * NULL where nobody can say what is written
                                 * there */
    uint64_t serial;            /* the journal's when it was read */
    SpaceEntrySteps steps;      /* of a write, in that journal */
    TfSubject *made;            /* the space a write gave the location */
} TfSpaceNote;

/* A copy of an atom that a match met and a path chose. */
typedef struct {
    TfLink link;
    const TfNote *read;
    AtomId atom;
    uint64_t number;            /* the equal copies before it, and how many
                                 * the path needs (CettaReadEntry) */
    uint32_t let;               /* it is a condition of this let */
    TfHeld *held;
} TfChosen;

struct TfHeld {
    const TfNote *read;         /* NULL: it does not hold any more */
    const TfNote *end;          /* how the path itself left what was read, with
                                 * no one else's write between; else READ */
    TfRun *own;                 /* what the path wrote there, or NULL */
    const TfChosen *chosen;     /* the copy that is all it rests on, or NULL */
    /* Of a space: as it was when it was read, or when this was last found to
     * hold.  What came before is not looked at again. */
    SpaceReadToken token;
    const SpaceEntry *edits;
    size_t before, needed;      /* of the copies equal to the chosen one; none
                                 * is needed once the path has removed it */
};

typedef struct {
    TfHeld *held;               /* NULL where a write of the path left it */
    size_t other;               /* one more than the place of a later let's
                                 * condition for the same value of a state */
} TfCondition;

/* What the code of a transform's lets reads and writes, on the paths to its
 * matches.  The first let asked keeps the record. */
typedef struct TfReads {
    CettaEvalReadScope scope;
    TfFire *fire;
    const Registry *registry;   /* of the names the code reads */
    TfTable subjects;
    bool asking;                /* a let's code runs, not the walk after it */
    CettaReadPath begun;        /* where that code began */
    /* The conditions on the path to a match, by let (tf_rest_on).  The last
     * path read was RESTED, when the log had had RESTED_LOG entries and the
     * walk went on from RESTED_LET.  FIRST is where those of the let being
     * read begin; WALKS and LETS count the paths and lets read. */
    TfCondition *conditions;
    size_t len, cap, first;
    const struct TfLetWalk *rested_let;
    CettaReadPath rested;
    uint64_t rested_log;
    uint32_t walks, lets;
} TfReads;

typedef struct TfLetWalk {
    TfFire *fire;
    const TfConjunct *conjunct;
    Atom *resolved, *unbound;
    size_t at, slot;
    Atom *arguments;        /* of the question asked again (tf_keep_answer) */
    bool integer_test;
    bool did;               /* the code has done something, before the answer */
    CettaEvalOnlyLooks *looks; /* it is asked again, and may only look */
    bool found_again;       /* and its answer has been found */
    TfLetGroup *groups;
    size_t len, cap;
    TfStatus status;
    TfReads record;         /* of the first let */
    CettaEvalAnswerPaths paths, *enclosing; /* what each answer rests on
                             * (read_log.h), and the same of the let whose
                             * code waits */
    CettaReadMark mark;
    CettaReadPath waiting;  /* where that let's code began */
    CettaLook *check;       /* what the code really asks (tf_check_begin) */
    size_t candidates;      /* kept before this let's code ran */
    bool extension;
    /* While the walk goes on from an answer: the let before this one, where
     * this let's code began, the path to the answer, the answer as it is
     * asked again, and the answer's conditions. */
    struct TfLetWalk *outer;
    CettaReadPath begun, path;
    Atom *kept;
    size_t from, to;
} TfLetWalk;

/* A revision that ran out of numbers names nothing. */
static inline bool tf_same(uint64_t left, uint64_t right) {
    return left == right && left != UINT64_MAX;
}

static inline TfLink *tf_table_find(const TfTable *table, uint64_t key) {
    return table->cap ? table->slots[key & (table->cap - 1u)] : NULL;
}

static bool tf_table_add(Arena *arena, TfTable *table, uint64_t key, TfLink *link) {
    if (table->len == table->cap) {
        size_t cap = table->cap ? table->cap * 2u : 4u;
        TfLink **slots = cap <= SIZE_MAX / sizeof(*slots)
            ? arena_alloc(arena, cap * sizeof(*slots)) : NULL;
        if (!slots) return false;
        memset(slots, 0, cap * sizeof(*slots));
        for (size_t i = 0u; i < table->cap; ++i)
            for (TfLink *next, *l = table->slots[i]; l; l = next) {
                next = l->next;
                l->next = slots[l->key & (cap - 1u)];
                slots[l->key & (cap - 1u)] = l;
            }
        table->slots = slots;
        table->cap = cap;
    }
    link->key = key;
    link->next = table->slots[key & (table->cap - 1u)];
    table->slots[key & (table->cap - 1u)] = link;
    table->len++;
    return true;
}

/* Room for one more after LEN items of SIZE bytes. */
static bool tf_room(Arena *arena, void **items, size_t *cap, size_t len, size_t size) {
    if (len < *cap) return true;
    size_t more = *cap ? *cap * 2u : 4u;
    void *grown = more <= SIZE_MAX / size ? arena_alloc(arena, more * size) : NULL;
    if (!grown) return false;
    if (len) memcpy(grown, *items, len * size);
    *items = grown;
    *cap = more;
    return true;
}

/* Follow SPACE from now on, as long as F's attempt lives.  NULL: out of memory. */
static const SpaceEntry *tf_direct_open(TfFire *f, Space *space) {
    TfDirectRead *link = f->direct;
    for (int looked = 0; link && link->entry.space != space && looked < 16; looked++)
        link = link->next;
    if (link && link->entry.space == space && !space_entry_written(&link->entry))
        return &link->entry;
    link = arena_alloc(f->scratch, sizeof(*link));
    if (!link) return NULL;
    link->entry = (SpaceEntry){0};
    if (!space_entry_open(space, &link->entry)) return NULL;
    link->next = f->direct;
    f->direct = link;
    return &link->entry;
}

/* Whether the answers of a pattern are the atoms SPACE has. */
static bool tf_space_answers_by_rows(const Space *space) {
    return (!space->overlay_base || space_layer_has_cursor(space)) &&
        space->match_backend.kind == SPACE_ENGINE_NATIVE && !space_reads_type_evidence(space);
}

/* The subject THING, or the one named NAME; when it is only sought and not
 * known yet, or without memory, NULL.  The attempt keeps what it names. */
static TfSubject *tf_subject(TfReads *reads, TfKind kind, const void *thing,
                             Atom *name, bool sought) {
    Arena *a = reads->fire->scratch;
    if (kind == TF_PROBE || kind == TF_PROGRAM) thing = tf_named_space(thing);
    uint64_t key = name ? cetta_term_key_of_atom(name) : (uint64_t)(uintptr_t)thing >> 4;
    for (TfLink *l = tf_table_find(&reads->subjects, key); l; l = l->next) {
        TfSubject *of = (TfSubject *)l;
        if (l->key == key && of->kind == kind && of->thing == thing && !of->over &&
            (!name || atom_eq(of->name, name))) return of;
    }
    if (sought) return NULL;
    TfSubject *of = arena_alloc(a, sizeof(*of));
    if (!of) return NULL;
    *of = (TfSubject){.kind = kind, .thing = thing,
                      .name = name ? atom_deep_copy(a, name) : NULL};
    if (name ? !of->name : kind == TF_STATE
            ? state_cell_lease_into(a, (StateCell *)thing) != STATE_CELL_HELD
            : thing && !space_retain_in_arena(thing, a)) return NULL;
    return tf_table_add(a, &reads->subjects, key, &of->link) ? of : NULL;
}

/* Two patterns that differ in the names of their variables read the same. */
static TfPattern *tf_pattern(TfReads *reads, TfSubject *of, Atom *pattern) {
    Arena *a = reads->fire->scratch;
    uint64_t key = pattern ? cetta_term_key_of_atom(pattern) : 0u;
    for (TfLink *l = tf_table_find(&of->patterns, key); l; l = l->next) {
        TfPattern *by = (TfPattern *)l;
        if (l->key == key && (pattern ? by->pattern && atom_alpha_eq(by->pattern, pattern)
                                      : !by->pattern)) return by;
    }
    TfPattern *by = arena_alloc(a, sizeof(*by));
    if (!by) return NULL;
    *by = (TfPattern){.pattern = pattern ? atom_deep_copy(a, pattern) : NULL};
    return (!pattern || by->pattern) && tf_table_add(a, &of->patterns, key, &by->link)
        ? by : NULL;
}

static TfNote *tf_note(TfReads *reads, TfSubject *of, TfPattern *by,
                       uint64_t version, uint64_t left) {
    size_t size = of->kind == TF_PROBE ? sizeof(TfSpaceNote) : sizeof(TfNote);
    TfNote *note = arena_alloc(reads->fire->scratch, size);
    if (!note) return NULL;
    memset(note, 0, size);
    note->report.observer = &reads->scope;
    note->report.wrote = !by;
    note->of = of;
    note->by = by;
    note->version = version;
    note->left = left;
    if (by) by->latest = note;
    return note;
}

/* The path the code is on made this reading or write. */
static bool tf_report(TfReads *reads, TfNote *note) {
    if (!note) return false;
    cetta_read_log_report(reads->scope.log, &note->report);
    return !reads->scope.log->failed;
}

/* The code that runs has reported NOTE on its path.  What an earlier let's
 * code read is that let's condition, and none of this one's. */
static bool tf_reported(const TfReads *reads, const TfNote *note) {
    return note->report.place > reads->begun &&
        cetta_read_log_holds(reads->scope.log, &note->report);
}

static bool tf_observe_version(TfReads *reads, TfSubject *of, uint64_t version) {
    TfPattern *by = tf_pattern(reads, of, NULL);
    if (!by) return false;
    if (!by->latest || !tf_same(by->latest->version, version))
        return tf_report(reads, tf_note(reads, of, by, version, 0u));
    return tf_reported(reads, by->latest) ||
        tf_report(reads, by->latest);
}

/* A state had this version, or was given another. */
static bool tf_observe_value(TfReads *reads, TfSubject *of, uint64_t version,
                             bool written, uint64_t left) {
    if (!of) return false;
    if (written) {
        TfNote *note = tf_note(reads, of, NULL, version, left);
        of->wrote = note;
        return tf_report(reads, note);
    }
    if (of->wrote && tf_same(of->wrote->left, version) &&
        cetta_read_log_made(reads->scope.log, &of->wrote->report)) return true;
    return tf_observe_version(reads, of, version);
}

/* A state's image, by its number: a cell that is changed and changed back
 * holds another one. */
static bool tf_observe_state(void *raw, StateCell *cell, StateCellImage *image,
                             StateCellImage *written) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!reads->asking) return true;
    return reads->scope.log && tf_observe_value(reads,
        tf_subject(reads, TF_STATE, cell, NULL, false), state_cell_image_number(image),
        written != NULL, state_cell_image_number(written));
}

/* PeTTa locations have a per-name revision. Two unrelated counters need not
 * block one another. A registry of the question's own, as a parallel branch
 * has one for its named states, ends with it. */
static bool tf_observe_named(void *raw, Registry *registry, const Atom *name,
                             uint64_t revision, bool written) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!reads->asking || !reads->registry || reads->registry != registry) return true;
    return reads->scope.log && tf_observe_value(reads,
        tf_subject(reads, TF_NAMED, registry, (Atom *)name, false), revision,
        written, written ? registry_state_revision(registry, name) : 0u);
}

/* A service can read a space that never appeared in a source pattern, and
 * its reading counts even when it found nothing.  A match is noted each time
 * it is asked, since its path may go on from one atom it met
 * (cetta_read_log_choose). */
static bool tf_observe_match(void *raw, SpaceReadToken read, Atom *pattern,
                             const SpaceEntry *at) {
    TfReads *reads = raw;
    TfFire *f = reads->fire;
    if (!reads->asking || !read.space) return true;
    if (!reads->scope.log) return false;
    bool itemized = tf_space_answers_by_rows(read.space) && !f->host->logic;
    /* A query over parts reads by each of them, not by a pattern so headed.
     * PeTTa joins patterns with a comma, and has no other query over parts. */
    bool parts = pattern && match_pattern_is_connective(pattern) &&
        (f->host->dialect != CETTA_TRANSFORM_DIALECT_PETTA ||
         atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma));
    bool specific = itemized && pattern && !parts;
    TfSubject *of = tf_subject(reads, TF_PROBE, read.space, NULL, false);
    TfPattern *by = of ? tf_pattern(reads, of, specific ? pattern : NULL) : NULL;
    if (!by) return false;
    if (specific) space_look_ask_matches(read.space, pattern);
    CETTA_LOOK_COVER_WHERE(asked, specific);
    /* No revision names the space as it stood at AT, and what is written
     * since changes the order in which its copies are met. */
    uint64_t serial = at ? space_entry_serial((Space *)read.space) : 0u;
    if (at) read.revision = UINT64_MAX;
    TfSpaceNote *note = (TfSpaceNote *)by->latest;
    if (note && note->token.instance_id == read.instance_id &&
        note->token.base_dependency_epoch == read.base_dependency_epoch &&
        (at ? note->token.revision == UINT64_MAX && note->edits &&
              note->edits->serial == at->serial && note->serial == serial
            : tf_same(note->token.revision, read.revision)))
        return (!specific && tf_reported(reads, &note->note)) ||
            tf_report(reads, &note->note);
    note = (TfSpaceNote *)tf_note(reads, of, by, read.revision, 0u);
    if (!note) return false;
    note->token = read;
    note->serial = serial;
    if (itemized && at) {
        TfDirectRead *link = arena_alloc(f->scratch, sizeof(*link));
        if (!link || !space_entry_open((Space *)read.space, &link->entry)) return false;
        /* The caller holds the journal from AT on. */
        link->entry.serial = at->serial;
        link->next = f->direct;
        f->direct = link;
        note->edits = &link->entry;
    } else if (itemized) {
        const SpaceEntry *edits = tf_direct_open(f, (Space *)read.space);
        if (!edits) return false;
        /* Another thread can write before the journal is held. */
        if (space_read_token_is_current(read)) note->edits = edits;
    }
    return tf_report(reads, &note->note);
}

static bool tf_observe_reply(void *raw, SpaceReadToken read) {
    return tf_observe_match(raw, read, NULL, NULL);
}

/* Whether the thread is inside a step, which writes to copies of its own. */
static bool tf_inside_step(const CettaTransformHost *host) {
    return host->step_copy && host->step_copy(host->context, NULL, NULL);
}

/* How often what SPACE's equations and declarations say has changed for the
 * code that runs: in the step's copy of it, too. */
static uint64_t tf_program(const CettaTransformHost *host, const Space *space) {
    Space *named = tf_named_space(space);
    CettaTransformCopy copy = {0};
    if (!host->step_copy || !host->step_copy(host->context, named, &copy)) copy.program = 0u;
    return space_theory_revision(named) + copy.program;
}

/* What is the same as long as nobody else has changed the program of SPACE,
 * which has this REVISION: nobody else changes the copies of a step. */
static uint64_t tf_program_others(const CettaTransformHost *host, const Space *space,
                                  uint64_t revision) {
    return tf_inside_step(host) ? space_theory_revision(tf_named_space(space)) : revision;
}

/* The permissions that code goes by now.  NULL: out of memory. */
static const TfKnowledge *tf_known_now(TfFire *f) {
    if (f->known && tf_authority_current(f->known)) return f->known;
    TfKnowledge *now = arena_alloc(f->scratch, sizeof(*now));
    if (now) *now = tf_knowledge(NULL);
    return f->known = now;
}

static bool tf_observe_program(void *raw, SpaceReadToken read) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!reads->asking || !read.space) return true;
    /* An overlay's program is in part its base's, and a type can follow from
     * the evidence kept with an atom. */
    if ((read.space->overlay_base && !read.space->stands_for) ||
        space_reads_type_evidence(read.space) ||
        !space_read_token_is_current(read)) return tf_observe_reply(raw, read);
    if (!reads->scope.log) return false;
    TfSubject *of = tf_subject(reads, TF_PROGRAM, read.space, NULL, false);
    TfPattern *by = of ? tf_pattern(reads, of, NULL) : NULL;
    const TfKnowledge *known = tf_known_now(reads->fire);
    if (!by || !known) return false;
    of->serial = tf_program_others(reads->fire->host, read.space, read.revision);
    of->revision = tf_program(reads->fire->host, read.space);
    if (by->latest && by->latest->known != known) by->latest = NULL;
    const bool noted = by->latest && tf_same(by->latest->version, of->revision);
    if (!tf_observe_version(reads, of, of->revision)) return false;
    if (!noted) by->latest->known = known;
    return true;
}

static bool tf_observe_remembered(void *raw, uint64_t memory) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!reads->asking) return true;
    if (!reads->scope.log) return false;
    TfSubject *of = tf_subject(reads, TF_MEMORY, NULL, NULL, false);
    if (!of) return false;
    of->revision = memory;
    of->serial = space_theory_changes;
    return tf_observe_version(reads, of, memory);
}

/* A write may have changed a program, and then what functions remember goes.
 * That was the path itself where nobody else has changed one since the memory
 * was last seen. */
static bool tf_observe_memory_write(TfReads *reads) {
    TfSubject *of = tf_subject(reads, TF_MEMORY, NULL, NULL, true);
    if (!of) return true;
    const uint64_t memory = reads->fire->host->memory();
    const uint64_t own = space_theory_changes - of->serial;
    const uint64_t replaced = tf_same(memory - own, of->revision) ? of->revision : UINT64_MAX;
    const bool changed = memory != of->revision;
    of->revision = memory;
    of->serial += own;
    return !reads->asking || !changed ||
        (reads->scope.log && tf_observe_value(reads, of, replaced, true, memory));
}

/* The write that found SPACE at revision BEFORE may have changed its
 * program.  What that was is known when nothing happened to the space since
 * it was last seen. */
static bool tf_observe_program_write(TfReads *reads, Space *space, uint64_t before) {
    TfSubject *of = tf_subject(reads, TF_PROGRAM, space, NULL, true);
    if (!of) return true;
    const CettaTransformHost *host = reads->fire->host;
    uint64_t replaced = tf_same(of->serial, tf_program_others(host, space, before))
        ? of->revision : UINT64_MAX;
    of->serial = tf_program_others(host, space, space_revision(space));
    of->revision = tf_program(host, space);
    return !reads->asking || tf_same(replaced, of->revision) ||
        (reads->scope.log && tf_observe_value(reads, of, replaced, true, of->revision));
}

/* SPACE, if the code has read it, or a pattern of the match has asked it before
 * (TfEntry.since). */
static TfSubject *tf_subject_asked(TfReads *reads, const Space *space) {
    TfSubject *of = tf_subject(reads, TF_PROBE, space, NULL, true);
    const TfEntries *entries = &reads->fire->entries;
    for (size_t i = 0u; !of && i < entries->len; i++)
        if (entries->items[i].since &&
            tf_named_space(entries->items[i].space) == tf_named_space(space))
            return tf_subject(reads, TF_PROBE, space, NULL, false);
    return of;
}

/* CHANGE is a step of the thread's own in the journal of SPACE: part of the
 * write that is published next. */
static void tf_observe_step(void *raw, Space *space, const SpaceChange *change) {
    TfSubject *of = change->serial ? tf_subject_asked(raw, space) : NULL;
    if (!of) return;
    if (!of->steps.last)
        of->steps.after = change->serial - 1u;
    else if (of->steps.last + 1u != change->serial)
        of->parted = true;
    of->steps.last = change->serial;
}

/* A write counts where the code had read, or a pattern of the match. */
static bool tf_observe_write(void *raw, Space *space, uint64_t before) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!tf_observe_program_write(reads, space, before) ||
        !tf_observe_memory_write(reads)) return false;
    TfSubject *of = tf_subject_asked(reads, space);
    if (!of) return true;
    const SpaceEntrySteps steps = of->parted ? (SpaceEntrySteps){0} : of->steps;
    of->steps = (SpaceEntrySteps){0};
    of->parted = false;
    if (!reads->asking) return true;
    if (!reads->scope.log) return false;
    SpaceReadToken now = space_read_token(space);
    TfSpaceNote *note = (TfSpaceNote *)tf_note(reads, of, NULL, before, now.revision);
    if (!note) return false;
    of->wrote = &note->note;
    note->token = now;
    note->steps = steps;
    return tf_report(reads, &note->note);
}

/* SPACE ends, in which there is still a point to read from.  Only the code
 * that runs had it, and nobody changes it any more. */
static void tf_observe_ended(void *raw, const Space *space) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    TfSubject *of = tf_subject(reads, TF_PROBE, space, NULL, true);
    if (of && of->thing == space) of->over = true;
    of = tf_subject(reads, TF_PROGRAM, space, NULL, true);
    if (of && of->thing == space) of->over = true;
    for (TfDirectRead *at = reads->fire->direct; at; at = at->next)
        if (at->entry.space == space) space_entry_end(&at->entry);
}

/* LOCATION, if the code has read it, or a condition of the match has asked it, when it
 * had no space. */
static TfSubject *tf_location_asked(TfReads *reads, Atom *location) {
    TfSubject *of = tf_subject(reads, TF_PROBE, NULL, location, true);
    const TfEntries *entries = &reads->fire->entries;
    for (size_t i = 0u; !of && i < entries->len; i++) {
        const TfEntry *e = &entries->items[i];
        if (tf_asks_location(e) && atom_eq(e->space_ref, location))
            return tf_subject(reads, TF_PROBE, NULL, location, false);
    }
    return of;
}

/* A location without a space was read, or its first write gave it one. */
static bool tf_observe_location(void *raw, Atom *location, Atom *pattern,
                                SpaceReadToken created) {
    CETTA_LOOK_COVER(noting);
    TfReads *reads = raw;
    if (!reads->asking) return true;
    if (!reads->scope.log) return false;
    TfSubject *of = created.space ? tf_location_asked(reads, location)
                                  : tf_subject(reads, TF_PROBE, NULL, location, false);
    if (created.space) {
        if (!of) return true;
        TfSubject *made = tf_subject(reads, TF_PROBE, created.space, NULL, false);
        TfSpaceNote *note = made
            ? (TfSpaceNote *)tf_note(reads, of, NULL, 0u, created.revision) : NULL;
        if (!note) return false;
        note->token = created;
        note->made = made;
        if (tf_space_answers_by_rows(created.space)) {
            const SpaceEntry *edits = tf_direct_open(reads->fire, (Space *)created.space);
            if (!edits) return false;
            if (space_read_token_is_current(created)) note->edits = edits;
        }
        return tf_report(reads, &note->note);
    }
    bool specific = pattern && !tf_is_comma(pattern) && !reads->fire->host->logic;
    TfPattern *by = of ? tf_pattern(reads, of, specific ? pattern : NULL) : NULL;
    if (!by) return false;
    if (!by->latest) return tf_report(reads, tf_note(reads, of, by, 0u, 0u));
    return tf_reported(reads, by->latest) ||
        tf_report(reads, by->latest);
}

/* The copy of an atom that a path chose of what READ matched. */
static TfChosen *tf_chosen(TfReads *reads, const TfNote *read,
                           const CettaReadEntry *choice) {
    TfTable *copies = &read->of->copies;
    uint64_t key = (choice->atom * UINT64_C(0x9e3779b97f4a7c15) ^ choice->number) *
        UINT64_C(0x9e3779b97f4a7c15) ^ (uint64_t)(uintptr_t)read;
    for (TfLink *l = tf_table_find(copies, key); l; l = l->next) {
        TfChosen *other = (TfChosen *)l;
        if (other->atom == choice->atom && other->read == read &&
            other->number == choice->number) return other;
    }
    TfChosen *chosen = arena_alloc(reads->fire->scratch, sizeof(*chosen));
    if (!chosen) return NULL;
    *chosen = (TfChosen){.read = read, .atom = choice->atom, .number = choice->number};
    return tf_table_add(reads->fire->scratch, copies, key, &chosen->link) ? chosen : NULL;
}

static TfRun *tf_run(TfReads *reads, struct TfNow *now) {
    if (!now->run && (now->run = arena_alloc(reads->fire->scratch, sizeof(*now->run))))
        *now->run = (TfRun){0};
    return now->run;
}

/* The space that NOTE was made in, one of a space and its copies. */
static const Space *tf_note_in(const TfNote *note) {
    return note->of->kind == TF_PROBE ? ((const TfSpaceNote *)note)->token.space : NULL;
}

/* Whether the earliest write that RUN knows replaced what VERSION names in IN. */
static bool tf_run_replaced(const TfRun *run, uint64_t version, const Space *in) {
    return run->last && tf_same(run->replaced, version) && run->in == in;
}

static bool tf_rest_on_write(TfReads *reads, struct TfNow *now, const TfNote *note) {
    Arena *a = reads->fire->scratch;
    TfRun *run = tf_run(reads, now);
    if (!run) return false;
    if (!tf_run_replaced(run, note->left, tf_note_in(note))) run->last = note;
    run->replaced = note->version;
    run->in = tf_note_in(note);
    if (note->of->kind == TF_PROBE) {
        const TfSpaceNote *write = (const TfSpaceNote *)note;
        if (write->made) {
            const struct TfNow *space = &write->made->now[now->part != 0u];
            const TfRun *there = space->walk == now->walk && space->part == now->part
                ? space->run : NULL;
            if (there && tf_run_replaced(there, note->left, tf_note_in(note)))
                run->last = there->last;
            run->in = NULL;
            run->edits = write->edits;
            /* A step has written to its copy of what it made. */
            for (size_t i = 0u; there && i < there->len; i++) {
                if (!tf_room(a, (void **)&run->steps, &run->cap, run->len,
                             sizeof(*run->steps))) return false;
                run->steps[run->len++] = there->steps[i];
            }
        }
        if (write->steps.after < write->steps.last) {
            if (!tf_room(a, (void **)&run->steps, &run->cap, run->len,
                         sizeof(*run->steps))) return false;
            run->steps[run->len++] = write->steps;
        }
    } else if (now->open &&
               tf_same(reads->conditions[now->open - 1u].held->read->version, note->left)) {
        for (size_t at = now->open; at; at = reads->conditions[at - 1u].other)
            reads->conditions[at - 1u].held = NULL;
    }
    now->open = 0u;
    return true;
}

static bool tf_rest_on_reading(TfReads *reads, struct TfNow *now, TfNote *note,
                               const CettaReadEntry *choice) {
    Arena *a = reads->fire->scratch;
    TfRun *run = now->run;
    /* A write replaces all of a state, and a part of a space or a program. */
    bool state = note->of->kind == TF_STATE || note->of->kind == TF_NAMED;
    bool own = run && tf_run_replaced(run, note->version, tf_note_in(note));
    if (state && own) return true;
    /* Each let that read a value of a state has a condition for it. */
    bool again = state && now->open &&
        tf_same(reads->conditions[now->open - 1u].held->read->version, note->version);
    if (again && now->open > reads->first) return true;
    TfChosen *chosen = NULL;
    if (choice && note->of->kind == TF_PROBE && ((const TfSpaceNote *)note)->edits) {
        chosen = tf_chosen(reads, note, choice);
        if (!chosen) return false;
        if (chosen->let == reads->lets) return true;
        chosen->let = reads->lets;
    }
    TfHeld **bare = chosen ? &chosen->held : &note->held;
    TfHeld *held = run ? NULL : *bare;
    if (!held) {
        held = arena_alloc(a, sizeof(*held));
        if (!held) return false;
        *held = (TfHeld){.read = note, .end = own ? run->last : note, .own = run,
                         .chosen = chosen};
        if (note->of->kind == TF_PROBE) {
            const TfSpaceNote *end = (const TfSpaceNote *)held->end;
            held->token = end->token;
            held->edits = ((const TfSpaceNote *)note)->edits;
            if (own && !held->edits) held->edits = run->edits;
        }
        if (chosen) {
            held->before = (uint32_t)chosen->number;
            held->needed = (size_t)(chosen->number >> 32) + 1u;
        }
        if (!run) *bare = held;
    }
    /* Of several readings by one pattern the first asks the most. */
    bool whole = !state && !chosen && !now->part;
    if (whole && note->by->let == reads->lets) {
        reads->conditions[note->by->at].held = held;
        return true;
    }
    if (!tf_room(a, (void **)&reads->conditions, &reads->cap, reads->len,
                 sizeof(*reads->conditions))) return false;
    if (whole) {
        note->by->let = reads->lets;
        note->by->at = reads->len;
    }
    reads->conditions[reads->len++] = (TfCondition){held, again ? now->open : 0u};
    if (state) now->open = reads->len;
    return true;
}

/* The conditions on the present path, from its end back to where the lets in
 * question began: those of an extension, or else all of the match's. */
static bool tf_read_path(TfReads *reads, TfLetWalk *let) {
    const CettaReadLog *log = reads->scope.log;
    const CettaReadPath last = let->path;
    CettaReadPath end = 0u;
    for (TfLetWalk *each = let; each && each->extension == let->extension; each = each->outer) {
        each->from = each->to = 0u;
        end = each->begun;
    }
    reads->walks++;
    reads->lets++;
    reads->len = reads->first = 0u;
    CettaReadWalk at = {.at = log->path};
    while (at.at > end) {
        TfNote *note = (TfNote *)cetta_read_log_back(log, &at, &reads->scope);
        if (!note || at.entry <= end) break;
        while (at.entry <= let->begun) { /* an earlier let's code made it */
            let->to = reads->len;
            let = let->outer;
            let->from = reads->first = reads->len;
            reads->lets++;
        }
        struct TfNow *now = &note->of->now[at.part != 0u];
        if (now->walk != reads->walks || now->part != at.part)
            *now = (struct TfNow){.walk = reads->walks, .part = at.part};
        /* What an extension read since is a condition of its firings only. */
        if (!note->by ? !tf_rest_on_write(reads, now, note)
                      : at.entry <= last && !note->of->over &&
                        !(let->did && note->of->kind == TF_PROGRAM) &&
                        !tf_rest_on_reading(reads, now, note, at.choice)) return false;
    }
    let->to = reads->len;
    return true;
}

/* Add to the walk's footprint what the match it has come to rests on: of each
 * let whose code read something, what must still hold of that, and after it
 * the let's answer (TF_LET).  A firing of an extension rests on what the
 * extension's own lets read. */
static bool tf_rest_on(TfFire *f) {
    TfReads *reads = f->reads;
    if (!f->lets || !reads) return true;
    const CettaReadLog *log = reads->scope.log;
    if (!log || log->failed) return false;
    if (f->lets->extension != f->extension) return true;
    if (reads->rested_let != f->lets || reads->rested != log->path ||
        reads->rested_log != log->appended) {
        reads->rested_let = NULL;
        if (!tf_read_path(reads, f->lets)) return false;
        reads->rested_let = f->lets;
        reads->rested = log->path;
        reads->rested_log = log->appended;
    }
    for (const TfLetWalk *let = f->lets; let && let->extension == f->extension;
         let = let->outer) {
        size_t before = f->entries.len;
        for (size_t i = let->from; i < let->to; ++i) {
            TfHeld *held = reads->conditions[i].held;
            if (!held) continue;
            const TfSubject *of = held->read->of;
            TfEntry entry = {.access = of->kind, .held = held};
            if (of->kind == TF_PROBE) {
                entry.space_ref = of->thing ? NULL : of->name;
                entry.space = (Space *)held->token.space;
            } else if (of->kind == TF_PROGRAM) {
                entry.space = (Space *)of->thing;
            }
            if (!tf_entries_push(&f->entries, entry)) return false;
        }
        if (f->entries.len == before) continue;
        f->conditions_kept = true;
        if (let->kept && !tf_entries_push(&f->entries, (TfEntry){
                .access = TF_LET, .conjunct = (uint32_t)let->at, .atom = let->kept,
                .asked = {let->begun, let->path}, .slot = let->did}))
            return false;
    }
    return true;
}

/* The log of what the transform's own lets read, or else an enclosing observer's:
 * they are the same one where both are there. */
static CettaReadLog *tf_read_log(const TfFire *f) {
    return f->reads ? f->reads->scope.log : f->host->reads;
}

/* A step of the walk leaves the log where it found it: what one alternative
 * read or met is on no other's path.  The firings of an extension are made
 * together and are on one path, and the firing that was made stays. */
typedef struct {
    const TfFire *fire;
    CettaReadLog *log;
    CettaReadPath path;
} TfWalkPlace;

static TfWalkPlace tf_walk_place(const TfFire *f) {
    CettaReadLog *log = f->extension ? NULL : tf_read_log(f);
    return (TfWalkPlace){f, log, log ? log->path : 0u};
}

static void tf_walk_leave(const TfWalkPlace *place) {
    if (place->log && !place->fire->answer) cetta_read_log_go(place->log, place->path);
}

/* The path a candidate was found on, for an enclosing observer. */
static CettaReadPath tf_keep_path(const TfFire *f) {
    CettaReadLog *log = f->host->reads;
    if (!log) return 0u;
    cetta_read_log_keep(log);
    return log->path;
}

static CettaReadMark tf_begin_extension(const TfFire *f) {
    const CettaReadLog *log = f->lets && f->reads ? f->reads->scope.log : NULL;
    return log ? cetta_read_log_mark(log) : (CettaReadMark){0};
}

/* The conditions of the extension's candidate are in its footprint. NAMED: it
 * was kept. */
static void tf_end_extension(TfFire *f, const CettaReadMark *mark, bool named) {
    if (mark->first)
        cetta_read_log_forget(f->reads->scope.log, mark, &f->reads->scope, named);
}

/* What the evaluator has seen the code do since it was last asked is WALK's. */
static void tf_question_did(TfLetWalk *walk) {
    TfReads *reads = walk->fire->reads;
    if (!reads) return;
    const bool did = reads->scope.acted || reads->scope.wrote;
    reads->scope.acted = reads->scope.wrote = false;
    if (!did || walk->did) return;
    walk->did = true;
    walk->fire->acts++;
    reads->rested_let = NULL;
}

/* ── Whether the reports are complete ────────────────────────────────────
 *
 * With CETTA_CHECK_READS set a look stands around the code of each let and hears what
 * is asked of the spaces there, on whatever route.  What no report covers is written to
 * the error stream: a firing could rest on it, and nobody would know.  A section that
 * does not say what it reads speaks to a look only while others could act, as with
 * CETTA_TRANSACTION_STEPS. */
static bool tf_checks_reads(void) {
    static int checks = -1;
    if (checks < 0) {
        const char *value = getenv("CETTA_CHECK_READS");
        checks = value && *value && strcmp(value, "0") != 0;
    }
    return checks > 0;
}

static bool tf_check_within(const void *question, const Atom *pattern) {
    if (space_look_question_within(question, pattern)) return true;
    for (CettaExprIndex i = 1u; match_pattern_is_connective(pattern) && i < pattern->expr.len; i++)
        if (space_look_question_within(question, pattern->expr.elems[i])) return true;
    return false;
}

/* The name by which the program knows the space, or its place. */
static void tf_check_name(const TfReads *reads, const void *named) {
    const Registry *names = reads->registry;
    while (names && names->through) names = names->through;
    for (uint32_t i = 0u; names && i < names->len; i++) {
        const Atom *value = names->entries[i].value;
        if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_SPACE &&
            value->ground.ptr == named) {
            fputs(symbol_bytes(g_symbols, names->entries[i].key), stderr);
            return;
        }
    }
    fprintf(stderr, "a space without a name (%p)", named);
}

/* A transaction can read inherited rows or definitions from the original
 * while reporting them on its private image. Follow that image back for
 * the read check only. Do not make a new copy or conflate the revisions
 * used to judge a firing. */
static bool tf_check_subject(const TfSubject *of, const Space *space) {
    if (of->kind != TF_PROBE && of->kind != TF_PROGRAM) return false;
    return of->thing == space ||
        (eval_original_space && eval_original_space((Space *)of->thing) == space);
}

static bool tf_check_question(void *context, const Space *space, SpaceLookAsked asked,
                              const void *question) {
    const TfLetWalk *walk = context;
    const TfReads *reads = walk->fire->reads;
    const void *named = tf_named_space(space);
    if (space->inner) return true;
    for (size_t i = 0u; i < reads->subjects.cap; i++) {
        for (const TfLink *l = reads->subjects.slots[i]; l; l = l->next) {
            const TfSubject *of = (const TfSubject *)l;
            if (!tf_check_subject(of, named)) continue;
            if (of->kind == TF_PROGRAM) {
                if (asked == SPACE_LOOK_DEFINITIONS ||
                    (asked == SPACE_LOOK_MATCHES && space_look_question_defines(question)))
                    return true;
                continue;
            }
            /* What a removal looks for is part of what the code does. */
            if (of->wrote && asked == SPACE_LOOK_MATCHES) return true;
            for (size_t k = 0u; k < of->patterns.cap; k++)
                for (const TfLink *p = of->patterns.slots[k]; p; p = p->next) {
                    const TfPattern *by = (const TfPattern *)p;
                    if (!by->pattern || by->pattern->kind == ATOM_VAR || (asked == SPACE_LOOK_MATCHES &&
                                         tf_check_within(question, by->pattern)))
                        return true;
                }
        }
    }
    fputs("unreported reading: ", stderr);
    if (asked == SPACE_LOOK_MATCHES) space_look_question_print(question, stderr);
    else fputs(asked == SPACE_LOOK_ALL ? "everything" : "definitions", stderr);
    fputs(" of ", stderr);
    tf_check_name(reads, named);
    fputs(" by ", stderr);
    if (walk->resolved) atom_print(walk->resolved, stderr);
    fputs("; reported:", stderr);
    for (size_t i = 0u; i < reads->subjects.cap; i++)
        for (const TfLink *l = reads->subjects.slots[i]; l; l = l->next) {
            const TfSubject *of = (const TfSubject *)l;
            if (!tf_check_subject(of, named)) continue;
            if (of->kind == TF_PROGRAM) {
                fputs(" its definitions", stderr);
                continue;
            }
            if (of->wrote) fputs(" a write", stderr);
            for (size_t k = 0u; k < of->patterns.cap; k++)
                for (const TfLink *p = of->patterns.slots[k]; p; p = p->next) {
                    Atom *pattern = ((const TfPattern *)p)->pattern;
                    fputc(' ', stderr);
                    if (pattern) atom_print(pattern, stderr);
                    else fputs("everything", stderr);
                }
        }
    fputc('\n', stderr);
    return true;
}

static void tf_check_begin(TfLetWalk *walk) {
    if (!tf_checks_reads() || !walk->fire->reads->scope.log || space_look_of_rule()) return;
    walk->check = calloc(1u, sizeof(*walk->check));
    if (!walk->check) return;
    /* A later let of the same match is checked by itself. */
    walk->check->apart = walk->fire->lets != NULL;
    walk->check->checks = true;
    space_look_read(walk->check);
}

static void tf_check_end(TfLetWalk *walk) {
    if (!walk->check) return;
    space_look_rest(walk->check);
    (void)space_look_each_question(walk->check, tf_check_question, walk);
    space_look_end(walk->check);
    free(walk->check);
    walk->check = NULL;
}

/* The let's code runs next. */
static void tf_begin_question(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    if (f->propose || !f->host->read_enter || !f->host->read_leave) return;
    walk->extension = f->extension;
    walk->candidates = f->candidate_len;
    TfReads *reads = f->reads;
    if (!reads) {
        reads = f->reads = &walk->record;
        reads->fire = f;
        reads->registry = f->host->named_registry ? f->host->named_registry() : NULL;
        reads->scope = (CettaEvalReadScope){.observe = tf_observe_reply, .match = tf_observe_match,
            .context = reads, .location = tf_observe_location,
            .state = tf_observe_state, .named = tf_observe_named,
            .written = tf_observe_write, .stepped = tf_observe_step,
            .ended = tf_observe_ended, .program = tf_observe_program,
            .remembered = f->host->memory ? tf_observe_remembered : NULL,
            .looks = walk->looks, .answers = &walk->paths};
        f->host->read_enter(&reads->scope);
    } else {
        walk->enclosing = reads->scope.answers;
        reads->scope.answers = &walk->paths;
        if (reads->scope.log) walk->mark = cetta_read_log_mark(reads->scope.log);
    }
    if (reads->scope.log) walk->begun = reads->scope.log->path;
    walk->waiting = reads->begun;
    reads->begun = walk->begun;
    reads->asking = true;
    tf_check_begin(walk);
}

static void tf_end_question(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    TfReads *reads = f->reads;
    if (!reads) return;
    tf_check_end(walk);
    if (reads->asking) tf_question_did(walk);
    reads->asking = false;
    CettaReadLog *log = reads->scope.log;
    bool named = f->host->reads &&
        (walk->found_again || f->candidate_len > walk->candidates);
    if (reads == &walk->record) {
        f->reads = NULL;
        reads->scope.keeps_paths = named;
        f->host->read_leave(&reads->scope);
        if (reads->scope.incomplete) f->interrupted = true;
    } else {
        reads->scope.answers = walk->enclosing;
        reads->begun = walk->waiting;
        if (log && walk->extension) cetta_read_log_join(log, &walk->mark, true);
        else if (log) cetta_read_log_forget(log, &walk->mark, &reads->scope, named);
    }
    free(walk->paths.items);
}

/* The walk goes on from the let's answer found on the present path.  What it
 * reads and changes there is no question's. */
static TfStatus tf_walk_on(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    TfReads *reads = f->reads;
    CettaReadLog *log = reads ? reads->scope.log : NULL;
    bool asking = reads && reads->asking;
    if (asking) tf_question_did(walk);
    if (reads) reads->asking = false;
    if (log) walk->path = log->path;
    walk->outer = f->lets;
    f->lets = walk;
    /* What the walk reads there it does not read for the let. */
    CETTA_LOOK_COVER_WHERE(walked, walk->check);
    TfStatus status = tf_search(f, walk->at + 1u);
    f->lets = walk->outer;
    if (log) cetta_read_log_go(log, walk->path);
    if (reads) reads->asking = asking;
    return status;
}

/* ── Whether a reading still holds ────────────────────────────────────── */

/* Two elements that disagree show at sight that STORED does not answer
 * PATTERN.  The outer expression of a private list cell is not its logical
 * shape. */
static bool tf_elements_disagree(Atom *p, Atom *q) {
    return p->kind != ATOM_VAR && p->kind != ATOM_EXPR &&
        q->kind != ATOM_VAR && q->kind != ATOM_EXPR && !atom_eq(p, q);
}

static bool tf_disagrees_at_sight(Atom *pattern, Atom *stored) {
    /* A space that answers for the atoms it holds disagrees with none at sight. */
    if (g_match_spaces_custom || atom_is_carrier(stored) || atom_is_carrier(pattern))
        return false;
    if (pattern->kind != ATOM_EXPR || stored->kind != ATOM_EXPR)
        return tf_elements_disagree(pattern, stored);
    if (stored->expr.len != pattern->expr.len) return true;
    for (CettaExprIndex i = 0; i < pattern->expr.len; ++i)
        if (tf_elements_disagree(pattern->expr.elems[i], stored->expr.elems[i])) return true;
    return false;
}

/* Whether the atom STORED, whose variables are its own, certainly does not
 * answer PATTERN as the reads of the firing CONTEXT find it. */
static bool tf_disjoint_fact(void *context, Atom *pattern, Atom *stored) {
    const TfFire *f = context;
    if (!stored) return false;
    if (tf_disagrees_at_sight(pattern, stored)) return true;
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    Arena arena;
    arena_init_detached(&arena);
    CettaMatchCompletion met = CETTA_MATCH_INCOMPLETE;
    CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
    BindingsBuilder values;
    if (bindings_builder_init(&values, NULL)) {
        const bool open = atom_has_vars(stored);
        if (open && !cetta_frame_identity_scope_try(&scope, &epoch)) {
            /* No name is left for its variables. */
        } else if (f->host->dialect != CETTA_TRANSFORM_DIALECT_PETTA ||
                   !petta_semantics_open_cons_built()) {
            Atom *source = open ? tf_variable_source(f, &arena, stored) : stored;
            if (source)
                met = match_atoms_epoch_builder_checked(pattern, source, &values, &arena,
                                                        epoch, UINT64_MAX);
        } else if (!open || (stored = atom_freshen_epoch(&arena, stored, epoch))) {
            met = petta_semantics_match_lowered_head(&arena, pattern, stored, &values)
                ? CETTA_MATCH_MATCHED : CETTA_MATCH_REFUTED;
        }
        bindings_builder_free(&values);
    }
    arena_free(&arena);
    return met == CETTA_MATCH_REFUTED;
}

static int tf_later_steps_first(const void *left, const void *right) {
    const SpaceEntrySteps *a = left, *b = right;
    return a->last < b->last ? 1 : a->last > b->last ? -1 : 0;
}

/* The steps of RUN, if any, the latest first.  A transaction inside the code
 * has a journal of its own, whose steps lie between those of another. */
static const SpaceEntrySteps *tf_run_steps(TfRun *run, size_t *len) {
    *len = run ? run->len : 0u;
    bool sorted = true;
    for (size_t i = run ? run->sorted : 0u; sorted && i + 1u < *len; i++)
        sorted = run->steps[i].last > run->steps[i + 1u].last;
    if (!sorted)
        qsort(run->steps, run->len, sizeof(*run->steps), tf_later_steps_first);
    if (run) run->sorted = run->len ? run->len - 1u : 0u;
    return run ? run->steps : NULL;
}

/* Whether nobody but its path has changed since ENTRY what HELD rests on. */
static bool tf_left_alone(TfFire *f, TfHeld *held, const SpaceEntry *entry) {
    size_t own_len;
    const SpaceEntrySteps *own = tf_run_steps(held->own, &own_len);
    if (!held->chosen)
        return space_entry_pattern_current(entry, held->read->by->pattern, own, own_len,
                                           tf_disjoint_fact, f);
    size_t before = held->before, needed = held->needed;
    if (!space_entry_copies_current(entry, held->chosen->atom, &before, &needed,
                                    own, own_len)) return false;
    held->before = before;
    held->needed = needed;
    return true;
}

/* HELD stands in SPACE as that is now.  The caller holds SPACE since it asked. */
static void tf_held_renew(TfFire *f, TfHeld *held, Space *space) {
    const SpaceEntry *edits = tf_direct_open(f, space);
    if (!edits) return; /* it is looked at from further back again */
    held->token = space_read_token(space);
    held->edits = edits;
}

/* Whether SPACE, which its name leads to since HELD, has nothing that answers HELD's
 * pattern.  Of a space with modules in it that is not said. */
static bool tf_still_finds_nothing(TfFire *f, const TfHeld *held, const Space *space) {
    if (space_has_dependencies(space)) return false;
    for (CettaIndex i = 0u, length = space_length64(space); i < length; ++i) {
        if (!tf_spend(f)) return false;
        Atom *there = space_get_at64(space, i);
        if (!there || !tf_disjoint_fact(f, held->read->by->pattern, there)) return false;
    }
    return true;
}

/* Whether SPACE still shows what was read of it: the order and multiplicity
 * of a whole reading, or what answers a pattern.  Never call the premise
 * here. */
static bool tf_space_read_holds(TfFire *f, TfHeld *held, Space *space) {
    if (held->chosen && !held->needed) return true;
    if (!space) return !held->token.space;
    if (CETTA_COORDINATION_ACTIVE() &&
        !space_guard_admits(space, space_observation_mode(space))) return false;
    Atom *pattern = held->read->by->pattern;
    if (pattern) space_look_ask_matches(space, pattern);
    CETTA_LOOK_COVER_WHERE(asked, pattern != NULL);
    /* Judged at one moment: what others write there meanwhile comes after it. */
    CETTA_SCOPED_SPACE_OBSERVE(moment, space);
    const bool itemized = tf_space_answers_by_rows(space);
    bool holds = held->token.space == space && space_read_token_is_current(held->token);
    /* A location that has a space by now can still be as empty as it was. */
    if (!holds && !held->token.space && !space_length64(space))
        holds = !space_has_dependencies(space);
    if (!holds) {
        if (!itemized || (held->token.space &&
                          space_instance_id(space) != held->token.instance_id)) return false;
        holds = (held->edits && tf_left_alone(f, held, held->edits)) ||
            (!held->chosen && pattern && !held->token.space &&
             tf_still_finds_nothing(f, held, space));
        if (!holds) return false;
        if (held->token.space) tf_held_renew(f, held, space);
    }
    /* Read before the step wrote there, it also rests on what others' code has
     * written to the step's copy. */
    CettaTransformCopy copy = {0};
    if (!f->host->step_copy || !f->host->step_copy(f->host->context, space, &copy) ||
        !copy.changed)
        return true;
    if (!tf_space_answers_by_rows(copy.space) || !tf_left_alone(f, held, copy.changes))
        return false;
    tf_held_renew(f, held, copy.space);
    return true;
}

/* ── What patterns have asked before a let ────────────────────────────── */

/* The conjunct AT asks SPACE next, and the code of a let behind it can change
 * what it finds: the changes are known from here on.  NULL where nobody does,
 * or where they cannot be known. */
static const SpaceEntry *tf_since(TfFire *f, size_t at, Space *space) {
    CETTA_LOOK_COVER(asked_next);   /* by the pattern itself */
    bool let = false;
    for (size_t i = at + 1u; f->plan.has_let && !let && i < f->plan.len; i++)
        let = f->plan.items[i].kind == TF_LET;
    return let && !f->propose && space && !f->host->logic && f->host->read_enter &&
            tf_space_answers_by_rows(space) ? tf_direct_open(f, space) : NULL;
}

/* The same of the atoms that the match has read since the last let.  Of a rule
 * that fires its own atom counts whoever takes it. */
static void tf_reads_since(TfFire *f) {
    if (f->propose || f->host->logic || !f->host->read_enter) return;
    CETTA_LOOK_COVER(asked);        /* by the patterns that met them */
    for (size_t i = f->lets ? f->lets->slot : 0u; i < f->entries.len; i++) {
        TfEntry *e = &f->entries.items[i];
        if (e->access == TF_READ && !e->since && e->space && (i || !f->plan.rule) &&
            tf_space_answers_by_rows(e->space))
            e->since = tf_direct_open(f, e->space);
    }
}

/* What the path of the present match has written where E has read or asked before a
 * let, or NULL. */
static TfRun *tf_own_run(TfReads *reads, const TfEntry *e) {
    if (!e->since && !tf_asks_location(e)) return NULL;
    TfSubject *of = tf_subject(reads, TF_PROBE, e->space, e->space ? NULL : e->space_ref, true);
    TfRun *run = of && of->now[0].walk == reads->walks ? of->now[0].run : NULL;
    return run && run->last ? run : NULL;
}

/* Whether the path itself has taken away the atom that E has read, by RUN, and
 * nobody else before. */
static bool tf_own_removal(TfFire *f, const TfEntry *e, TfRun *run) {
    size_t own_len;
    const SpaceEntrySteps *own = tf_run_steps(run, &own_len);
    CettaTransformCopy copy = {0};
    const bool copied = f->host->step_copy &&
        f->host->step_copy(f->host->context, e->space, &copy) && copy.changed;
    Space *space = copied ? copy.space : e->space;
    const SpaceEntry *entries[2] = {e->since, copied ? copy.changes : NULL};
    AtomId id = CETTA_ATOM_ID_NONE;
    size_t copies = 0u, needed = 1u;
    if (tf_each_copy(f, space, e->atom, 0u, &copies, &id) != TF_CONTINUE) return false;
    if (id == CETTA_ATOM_ID_NONE)
        id = term_universe_lookup_atom_id(space->native.universe, e->atom);
    if (id == CETTA_ATOM_ID_NONE) return false;
    int64_t then = (int64_t)copies - space_entry_added(e->since, id) -
        (copied ? space_entry_added(copy.changes, id) : 0);
    size_t before = then > 0 ? (size_t)then - 1u : 0u;
    for (int i = 0; then > 0 && needed && i < 2 && entries[i]; i++)
        if (!space_entry_copies_current(entries[i], id, &before, &needed, own, own_len))
            return false;
    return then > 0 && !needed;
}

/* The reading of PATTERN that the condition E is where the path has written to
 * its space, or has made it, by RUN. */
static bool tf_condition_read(TfFire *f, const TfEntry *e, Atom *pattern, TfRun *run,
                              TfEntry *read) {
    typedef struct {
        TfPattern by;
        TfSpaceNote note;
        TfHeld held;
    } TfAsked;
    TfAsked *asked = arena_alloc(f->scratch, sizeof(*asked));
    if (!asked) return false;
    const TfSpaceNote *made = e->space ? NULL : (const TfSpaceNote *)run->last;
    SpaceReadToken token = made ? made->token : space_read_token(e->space);
    if (!made) token.revision = e->revision;
    *asked = (TfAsked){
        .by = {.pattern = pattern},
        .note = {.note = {.of = tf_subject(f->reads, TF_PROBE, e->space,
                                           e->space ? NULL : e->space_ref, true),
                          .by = &asked->by, .version = made ? 0u : e->revision},
                 .token = made ? (SpaceReadToken){0} : token,
                 .edits = e->since},
        .held = {.read = &asked->note.note, .end = made ? &made->note : &asked->note.note,
                 .own = run, .token = token, .edits = e->since ? e->since : run->edits}};
    *read = (TfEntry){.access = TF_PROBE, .conjunct = e->conjunct + 1u,
                      .space_ref = made ? e->space_ref : NULL,
                      .space = (Space *)token.space, .held = &asked->held};
    return true;
}

/* The first MET entries of KERNEL are what the patterns of the match have met and
 * asked, each at its place among the lets.  What the match's own lets have changed
 * after that is no change for them, as it is none for what a let's code has read:
 * such a condition becomes a reading of its pattern (tf_read_holds), which others
 * can spoil, and an atom read that the match itself has taken away is no claim any
 * more. */
static bool tf_own_aside(TfFire *f, size_t met, TfEntries *kernel) {
    TfReads *reads = f->reads;
    if (!f->acts || !reads || !f->lets) return true;
    CETTA_LOOK_COVER(asked);
    TfEntries aside = {0};
    bool changed = false;
    /* The boundary before once moves with the retained entries. An
     * earlier read can disappear and a joint condition can expand. */
    size_t chosen = 0u;
    for (size_t i = 0u; i < kernel->len; i++) {
        const TfEntry *e = &kernel->items[i];
        TfRun *run = i < met ? tf_own_run(reads, e) : NULL;
        Atom *pattern = NULL;
        if (run && e->access == TF_READ) {
            if (tf_own_removal(f, e, run)) {
                changed = true;
                continue;
            }
        } else if (run) {
            pattern = e->atom->expr.elems[0];
        }
        const bool joint = pattern && f->plan.items[e->conjunct].joint;
        for (CettaExprIndex part = joint ? 1u : 0u;
             part < (joint ? pattern->expr.len : 1u); part++) {
            if (!tf_room(f->scratch, (void **)&aside.items, &aside.cap, aside.len,
                         sizeof(*aside.items))) return false;
            TfEntry *kept = &aside.items[aside.len++];
            if (i < f->chosen) ++chosen;
            *kept = *e;
            if (pattern && !tf_condition_read(f, e, joint ? pattern->expr.elems[part]
                                                         : pattern, run, kept))
                return false;
        }
        changed = changed || pattern;
    }
    if (changed) {
        *kernel = aside;
        f->chosen = chosen;
    }
    return true;
}

/* The version of what HELD rests on as its path has left it. */
static uint64_t tf_left_by_path(const TfHeld *held) {
    return held->end->by ? held->end->version : held->end->left;
}

static TfStatus tf_read_is_so(TfFire *f, TfEntry *e, bool *hold) {
    TfHeld *held = e->held;
    const TfNote *read = held->read;
    if (!read) {
        *hold = false;
        return TF_CONTINUE;
    }
    const TfSubject *of = read->of;
    const char *what = "space";
    if (of->over) {
        /* What an answer kept before the space ended rests on is gone. */
        *hold = false;
    } else if (e->access == TF_NAMED) {
        what = "named state";
        const Registry *registry = f->host->named_registry();
        *hold = registry == of->thing &&
            tf_same(registry_state_revision(registry, of->name), read->version);
    } else if (e->access == TF_STATE) {
        what = "state";
        StateCellSnapshot now = {0};
        *hold = state_cell_snapshot_acquire((StateCell *)of->thing, &now) &&
            state_cell_image_number(now.image) == read->version;
        state_cell_snapshot_release(&now);
    } else if (e->access == TF_MEMORY) {
        what = "remembered";
        *hold = tf_same(f->host->memory(), tf_left_by_path(held));
    } else if (e->access == TF_PROGRAM) {
        what = "program";
        *hold = (tf_inside_step(f->host) || tf_in_step(f->host, e->space) == e->space) &&
            tf_same(tf_program(f->host, e->space), tf_left_by_path(held)) &&
            tf_authority_current(read->known);
    } else {
        Space *now = e->space;
        /* Inside a step the name stands for the step's copy of the space. */
        *hold = !e->space_ref || (f->host->resolve_space(f->host->context,
            e->space_ref, &now) &&
            (!e->space || tf_named_space(now) == tf_named_space(e->space)));
        if (e->space) now = e->space;
        /* Another answer has found that it holds in the step's copy, which is
         * looked at from there on. */
        Space *found = (Space *)held->token.space;
        if (now && found && found != now && tf_named_space(found) == now) now = found;
        *hold = *hold && tf_space_read_holds(f, held, now);
        if (*hold && held->token.space) e->space = (Space *)held->token.space;
        what = !e->space ? "empty service" : held->chosen ? "one copy service" :
            read->by->pattern ? "pattern service" : "whole service";
    }
    if (transform_trace())
        fprintf(stderr, "[transform] %s read %s\n", what, *hold ? "current" : "stale");
    return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
}

/* A read of a let's code: *HOLD whether it would read the same now.  The
 * question asks that, and no pattern of the transform. */
static TfStatus tf_read_holds(TfFire *f, TfEntry *e, bool *hold) {
    space_look_question(true);
    TfStatus status = tf_read_is_so(f, e, hold);
    space_look_question(false);
    return status;
}

/* The filter recognizes the host's unshadowed comparison and a closed
 * Boolean pattern. Two immediate integers exclude callbacks, arithmetic
 * subexpressions, overflow and variable binding. The classification is
 * useful for the explicit proposal observer. */
static bool tf_integer_test(TfFire *f, const TfConjunct *c) {
    CettaNativeQueryFilter filter;
    if (!f->host->guard_filter || f->host->spend ||
        f->host->dialect != CETTA_TRANSFORM_DIALECT_PETTA ||
        !f->host->guard_filter(f->host->context, f->scratch,
                               c->pattern, c->expression, &filter) ||
        (filter.op != CETTA_NATIVE_FILTER_LESS &&
         filter.op != CETTA_NATIVE_FILTER_NOT_LESS) ||
        filter.left_as != CETTA_NATIVE_INT_VALUE ||
        filter.right_as != CETTA_NATIVE_INT_VALUE)
        return false;
    Atom *sides[] = {filter.left, filter.right};
    for (size_t i = 0u; i < 2u; i++) {
        Atom *value = sides[i];
        if (value && value->kind == ATOM_VAR)
            value = tf_apply(f, value);
        if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT)
            return false;
    }
    return true;
}

/* The question of WALK under the bindings so far, and the variables that its
 * code may still bind.  False: out of memory. */
static bool tf_let_resolve(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    const TfConjunct *c = walk->conjunct;
    walk->resolved = atom_has_vars(c->expression) ? tf_apply(f, c->expression)
                                                  : c->expression;
    if (!walk->resolved || !f->host->evaluate_bound || !atom_has_vars(walk->resolved))
        return walk->resolved != NULL;
    /* A proposal, and the answer it prefers, show the code with all the values
     * its evaluation gave. */
    Atom *open = f->propose || c->choice != TF_LET_UNGUIDED || c->preferred
        ? walk->resolved : tf_open_variables(f, walk->at);
    open = open && open != walk->resolved ? tf_apply(f, open) : open;
    if (!open || !(walk->unbound = tf_variable_tuple(f, open)))
        return false;
    if (walk->unbound->expr.len == 0u) walk->unbound = NULL;
    return true;
}

/* Its answers, and what each gave those variables. */
static bool tf_let_evaluate(TfLetWalk *walk, Atom ***results, Atom ***givens,
                            size_t *len, Atom **error) {
    TfFire *f = walk->fire;
    f->effects = true;
    space_look_question(true);
    bool evaluated = f->host->evaluate_bound
        ? f->host->evaluate_bound(f->host->context, f->scratch, walk->conjunct->expression,
                                  tf_bindings(f), walk->unbound, results,
                                  walk->unbound ? givens : NULL, len, error)
        : f->host->evaluate(f->host->context, f->scratch, walk->resolved, results, len, error);
    space_look_question(false);
    return evaluated;
}

/* The tuple and value use the same substitution. Snapshot both before
 * unifying the result with its pattern, which can further bind the tuple. */
static Atom *tf_let_answer(TfLetWalk *walk, Atom *result) {
    TfFire *f = walk->fire;
    Atom *instance = walk->unbound
        ? tf_apply(f, walk->conjunct->expression) : walk->resolved;
    Atom *value = atom_has_vars(result) ? tf_apply(f, result) : result;
    return value && instance ? atom_expr2(f->scratch, value, instance) : NULL;
}

static bool tf_let_match(TfFire *f, Atom *pattern, Atom *value) {
    /* PeTTa can return private list carriers. HE uses structural matching. */
    return f->host->dialect == CETTA_TRANSFORM_DIALECT_HE
        ? tf_unify(f, pattern, value)
        : petta_semantics_match_lowered_head(f->scratch, pattern, value, &f->builder);
}

/* What the code read can change before this answer's firing commits. Keep
 * the values the question's variables had when it was asked and the answer it
 * was given: (ARGUMENTS VALUE), and for code with variables the firing had
 * not bound, those and what the answer gave them, (ARGUMENTS VALUE VARIABLES
 * GIVEN). The caller keeps the answer before it binds anything. An answer
 * that read nothing stands. */
static bool tf_keep_answer(TfLetWalk *walk, Atom *value, Atom *given) {
    TfFire *f = walk->fire;
    const CettaReadLog *log = f->reads ? f->reads->scope.log : NULL;
    walk->kept = NULL;
    if (!log || log->path == walk->begun || !f->host->ask_again)
        return true;
    if (!walk->arguments) {
        Atom *parameters = tf_variable_tuple(f, walk->conjunct->expression);
        walk->arguments = parameters ? tf_apply(f, parameters) : NULL;
    }
    Atom *parts[4] = {walk->arguments, value, walk->unbound,
                      given ? given : walk->unbound};
    walk->kept = walk->arguments
        ? atom_expr(f->scratch, parts, walk->unbound ? 4u : 2u) : NULL;
    return walk->kept != NULL;
}

/* Run the tail while this answer is current. The proposals of a single
 * answer form a contiguous interval, possibly empty. Even an empty interval
 * counts towards the question's multiplicity and the answer's rank. */
static TfStatus tf_proposed_answer(TfLetWalk *walk, Atom *result, Atom *given,
                                    bool *bound) {
    *bound = false;
    TfFire *f = walk->fire;
    if (f->propose && walk->len == walk->cap) {
        size_t cap = walk->cap ? walk->cap * 2u : 4u;
        if (cap < walk->cap || cap > SIZE_MAX / sizeof(TfLetGroup))
            return TF_ERROR;
        TfLetGroup *groups = cetta_realloc(walk->groups, cap * sizeof(*groups));
        if (!groups)
            return TF_ERROR;
        walk->groups = groups;
        walk->cap = cap;
    }
    if (walk->unbound && given && !tf_let_match(f, walk->unbound, given))
        return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
    Atom *answer = tf_let_answer(walk, result);
    if (!answer) return TF_ERROR;
    walk->groups[walk->len++] = (TfLetGroup){answer, f->proposal_len};
    if (tf_let_match(f, walk->conjunct->pattern, result)) {
        if (!tf_entries_push(&f->entries, (TfEntry){.access = TF_LET})) return TF_ERROR;
        *bound = true;
    }
    return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
}

static TfStatus tf_bind_answer(TfLetWalk *walk, Atom *result, Atom *given,
                               size_t count, size_t *seen, bool *bound) {
    TfFire *f = walk->fire;
    const TfConjunct *c = walk->conjunct;
    *bound = false;
    if (f->propose && !c->preferred)
        return tf_proposed_answer(walk, result, given, bound);
    if (!f->propose && !tf_keep_answer(walk, result, given))
        return TF_ERROR;
    if (walk->unbound && given && !tf_let_match(f, walk->unbound, given))
        return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
    bool record = !f->propose && !f->reads_answers && f->host->decide_firing;
    Atom *answer = NULL;
    if (record || c->choice != TF_LET_UNGUIDED) {
        answer = tf_let_answer(walk, result);
        if (!answer) return TF_ERROR;
    }
    if (c->choice != TF_LET_UNGUIDED &&
        !tf_let_replays(c, answer, !atom_has_vars(walk->resolved), count, seen))
        return TF_CONTINUE;
    *bound = tf_let_match(f, c->pattern, result);
    if (f->interrupted) return TF_INTERRUPTED;
    if (*bound && record && (walk->at > UINT32_MAX ||
        !tf_entries_push(&f->entries, (TfEntry){.access = TF_CALL,
            .conjunct = (uint32_t)walk->at, .atom = answer, .slot = walk->did})))
        return TF_ERROR;
    return TF_CONTINUE;
}

/* A push provider owns the scope of each answer until this visit returns. */
static bool tf_visit_let(void *data, Atom *result, Atom *given) {
    TfLetWalk *walk = data;
    TfFire *f = walk->fire;
    space_look_question(false);
    uint32_t mark = bindings_builder_save(&f->builder);
    if (f->reads) tf_question_did(walk);
    bool bound;
    walk->status = tf_bind_answer(walk, result, given, 0u, NULL, &bound);
    if (walk->status == TF_CONTINUE && bound)
        walk->status = f->propose ? tf_search(f, walk->at + 1u) : tf_walk_on(walk);
    f->entries.len = walk->slot;
    bindings_builder_rollback(&f->builder, mark);
    space_look_question(true);
    return walk->status == TF_CONTINUE;
}

/* ── A question asked again ───────────────────────────────────────────── */

typedef struct {
    TfLetWalk *walk;
    const TfEntry *question;    /* TF_LET, with the answer that was kept */
    Atom *value, *given;
    size_t at;                  /* how many answers there have been */
    bool found, failed;
} TfAskedAgain;

/* The kept answer is one value with the values its evaluation gave the
 * question's variables: compare the two together.  The firing rests on what
 * the way to the same answer reads now. */
static bool tf_same_answer(void *data, Atom *value, Atom *given) {
    TfAskedAgain *again = data;
    TfLetWalk *walk = again->walk;
    TfFire *f = walk->fire;
    const size_t at = again->at++;
    if (!again->given) {
        again->found = atom_alpha_eq(value, again->value);
    } else {
        Atom *kept = atom_expr2(f->scratch, again->value, again->given);
        Atom *now = given ? atom_expr2(f->scratch, value, given) : NULL;
        again->failed = !kept || (given && !now);
        again->found = kept && now && atom_alpha_eq(now, kept);
    }
    if (again->found) {
        CettaReadLog *log = f->reads ? f->reads->scope.log : NULL;
        if (log && at < walk->paths.len) cetta_read_log_go(log, walk->paths.items[at].path);
        if (log) walk->path = log->path;
        walk->found_again = true;
        walk->kept = again->question->atom;
        walk->outer = f->lets;
        f->lets = walk;
        again->failed = !tf_rest_on(f);
        f->lets = walk->outer;
    }
    return !again->failed && !again->found;
}

/* The question at *LET of ENTRIES, which only looked, is asked again, as it
 * was asked then: *HOLD whether the code still gives its answer. No other
 * answer takes its place, and code that would do something now has none: it is
 * stopped before that. What it reads now takes the place of what it had read,
 * the entries from FIRST on, for an enclosing observer too. */
static TfStatus tf_let_again(TfFire *f, TfEntries *entries, size_t first,
                                 size_t *let, bool *hold) {
    const TfEntry question = entries->items[*let];
    const TfConjunct *c = &f->plan.items[question.conjunct];
    Atom *const *kept = question.atom->expr.elems;
    const bool open = question.atom->expr.len == 4u;
    CettaEvalOnlyLooks looks;
    TfLetWalk walk = {.fire = f, .conjunct = c, .at = question.conjunct,
                      .slot = f->entries.len, .looks = &looks};
    TfAskedAgain again = {.walk = &walk, .question = &question, .value = kept[1],
                          .given = open ? kept[3] : NULL};
    Atom *parameters = tf_variable_tuple(f, c->expression);
    Bindings asked;
    bindings_init(&asked);
    bool ready = parameters != NULL;
    for (CettaExprIndex i = 0u; ready && i < parameters->expr.len; i++) {
        Atom *argument = kept[0]->expr.elems[i];
        ready = atom_eq(parameters->expr.elems[i], argument) ||
            bindings_add_var(&asked, parameters->expr.elems[i], argument);
    }
    Atom *error = NULL;
    CettaReadLog *log = f->host->reads;
    const CettaReadPath whole = log ? log->path : 0u;
    const bool apart = log && cetta_read_log_stands(log, question.asked.begun) &&
        cetta_read_log_stands(log, question.asked.found);
    if (apart) cetta_read_log_go(log, question.asked.begun);
    if (ready) {
        tf_begin_question(&walk);
        space_look_question(true);
        ready = f->host->ask_again(f->host->context, f->scratch, c->expression, &asked,
            open ? kept[2] : NULL, tf_same_answer, &again, &error);
        space_look_question(false);
        tf_end_question(&walk);
    }
    bindings_free(&asked);
    if (apart && again.found) {
        cetta_read_log_go(log, walk.path);
        cetta_read_log_graft(log, question.asked.found, whole);
    } else if (apart) {
        cetta_read_log_go(log, whole);
    }
    if (transform_trace())
        fprintf(stderr, "[transform] evaluate let (again): %s\n",
                again.found ? "same answer" : "answer gone");
    *hold = again.found;
    if (!ready || again.failed) {
        f->error = error;
        return f->interrupted ? TF_INTERRUPTED : TF_ERROR;
    }
    const size_t reads = f->entries.len - walk.slot;
    if (again.found) {
        /* Without reads the answer rests on nothing. */
        const size_t after = entries->len - *let - 1u;
        for (size_t i = *let + 1u - first; i < reads; i++)
            if (!tf_entries_push(entries, question)) return TF_ERROR;
        memmove(&entries->items[first + reads], &entries->items[*let + 1u],
                after * sizeof(*entries->items));
        memcpy(&entries->items[first], &f->entries.items[walk.slot],
               reads * sizeof(*entries->items));
        entries->len = first + reads + after;
        *let = first + reads;
    }
    f->entries.len = walk.slot;
    return TF_CONTINUE;
}

/* Whether the program still makes the tests of an `all`, which have refused
 * atoms without a question, as it did. */
static bool tf_tests_stand(TfFire *f) {
    CettaNativeQueryFilter filter;
    if (!f->plan.has_all || tf_knowledge_current(&f->walked)) return true;
    for (size_t i = f->plan.kernel_len; i < f->plan.len; i++) {
        const TfConjunct *c = &f->plan.items[i];
        if (c->tested && !f->host->guard_filter(f->host->context, f->scratch, c->pattern,
                                                c->expression, &filter))
            return false;
    }
    return true;
}

/* Whether all that the questions of ENTRIES read is so now, or, where ASKS,
 * the questions still have their answers: *HOLD.  Code runs then, and no space
 * is held. */
static TfStatus tf_questions_stand(TfFire *f, TfEntries *entries, bool asks, bool *hold) {
    *hold = true;
    for (size_t i = 0u; *hold && i < entries->len;) {
        const size_t first = i;
        while (i < entries->len && tf_is_read(&entries->items[i])) {
            TfStatus status = tf_read_holds(f, &entries->items[i], hold);
            if (status != TF_CONTINUE) return status;
            /* What a pattern has asked is no question that could be asked again. */
            if (!*hold && entries->items[i].conjunct) return TF_CONTINUE;
            if (!*hold) break;
            i++;
        }
        if (*hold) {
            i += i < entries->len;
            continue;
        }
        while (i < entries->len && entries->items[i].access != TF_LET) i++;
        /* One that did something has happened, and is not asked again. */
        if (!asks || i == entries->len || entries->items[i].slot) return TF_CONTINUE;
        TfStatus status = tf_let_again(f, entries, first, &i, hold);
        if (status != TF_CONTINUE) return status;
    }
    return TF_CONTINUE;
}

static TfStatus tf_candidate_stands(TfFire *f, TfCandidate *c, bool asks, bool *hold) {
    *hold = !c->fallen && tf_tests_stand(f);
    TfStatus status = TF_CONTINUE;
    if (!f->conditions_kept || c->error) return status;
    for (size_t part = 0u; status == TF_CONTINUE && *hold && part <= c->firing_len; part++)
        status = tf_questions_stand(f, part ? &c->firings[part - 1u].entries : &c->kernel,
                                    asks, hold);
    return status;
}

/* The questions that the candidates FROM up to UNTIL rest on have the answers
 * now that they had, or a candidate is fallen.  Each is asked on its own path. */
static TfStatus tf_candidates_asked(TfFire *f, size_t from, size_t until) {
    CettaReadLog *log = f->host->reads;
    const CettaReadPath here = log ? log->path : 0u;
    TfStatus status = TF_CONTINUE;
    for (size_t i = from; f->plan.has_let && status == TF_CONTINUE && i < until; i++) {
        TfCandidate *c = &f->candidates[i];
        bool hold = true;
        if (log) cetta_read_log_go(log, c->path);
        status = tf_candidate_stands(f, c, true, &hold);
        c->fallen = !hold;
        if (log && log->path != c->path) c->path = tf_keep_path(f);
    }
    if (log) cetta_read_log_go(log, here);
    return status;
}

static TfStatus tf_label_let(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    size_t n = walk->len;
    if (!n)
        return TF_CONTINUE;
    TfLetClass **classes = NULL;
    if (n > 1u) {
        if (n > SIZE_MAX / sizeof(*classes) ||
            !(classes = arena_alloc(f->scratch, n * sizeof(*classes))))
            return TF_ERROR;
        memset(classes, 0, n * sizeof(*classes));
    }
    const char *tag = atom_has_vars(walk->resolved) ? "tf:open"
        : n > 1u ? "tf:many"
        : walk->integer_test ? "tf:tested" : "tf:single";
    Arena *a = f->answer_arena;
    Atom *mode = atom_symbol(a, "let"), *kind = atom_symbol(a, tag);
    for (size_t i = 0u; i < n; i++) {
        TfLetGroup group = walk->groups[i];
        size_t rank;
        if (!tf_let_rank(f->scratch, classes, n, group.answer, &rank) ||
            rank > INT64_MAX)
            return TF_ERROR;
        size_t end = i + 1u < n ? walk->groups[i + 1u].first : f->proposal_len;
        if (group.first == end)
            continue;
        Atom *pos = atom_int(a, (int64_t)rank);
        Atom *joint = atom_deep_copy(a, group.answer);
        Atom *receipt = pos && joint ? atom_expr2(a, pos, joint) : NULL;
        Atom *parts[] = {mode, kind, receipt};
        Atom *step = mode && kind && receipt ? atom_expr(a, parts, 3u) : NULL;
        if (!step)
            return TF_ERROR;
        for (size_t j = group.first; j < end; j++) {
            TfProposal guide = f->proposals[j];
            if (guide.error)
                continue;
            if (walk->slot >= guide.len || guide.steps[walk->slot])
                return TF_ERROR;
            guide.steps[walk->slot] = step;
        }
    }
    return TF_CONTINUE;
}

static TcRegionDemand tf_region(TfKind kind) {
    return (TcRegionDemand){kind == TF_UNIQUE ? 1u : 0u, kind != TF_COLLECT};
}

/* A bound question is answered once at the current prefix. Rejected
 * questions have no substitutions. Keep the actual observation, when
 * needed, so later code can revalidate it before publication. */
static TfStatus tf_question(TfFire *f, const TfConjunct *c, size_t at, bool *bound) {
    *bound = false;
    if (c->kind == TF_AS) {
        Atom *value = tf_apply(f, c->expression);
        if (!value) return f->effects ? TF_ERROR : TF_FAIL;
        *bound = tf_unify(f, c->pattern, value);
        return f->interrupted ? TF_INTERRUPTED : TF_CONTINUE;
    }
    size_t before = f->entries.len;
    const SpaceEntry *since = tf_since(f, at, c->space);
    uint64_t revision = space_revision(c->space);
    TcRegionDemand demand = tf_region(c->kind);
    TfFound found = {.limit = (size_t)tc_region_limit(demand), .conjunct = c};
    TfStatus status = tf_condition(f, c, &found);
    if (status != TF_CONTINUE) goto done;
    if (tc_region_result(demand, found.len, true) != TC_REGION_ANSWERED) goto done;
    if (c->kind != TF_COLLECT && f->conditions_asked_again) {
        Atom *request = tf_apply(f, c->pattern);
        Atom *rows = atom_expr(f->scratch, found.items, (CettaExprLen)found.len);
        if (!request || !rows || !tf_keep_condition(f, at, c,
                atom_expr2(f->scratch, request, rows), revision, since)) goto failed;
    }
    if (c->kind == TF_ABSENT) {
        *bound = true;
    } else if (c->kind == TF_UNIQUE) {
        Atom *met = tf_found_met(&found, 0u);
        if (!tf_unify(f, c->pattern, found.items[0])) goto done;
        if (c->joint) {
            for (CettaExprLen i = 1u; i < met->expr.len; ++i)
                if (!tf_entries_push(&f->entries, (TfEntry){
                        .access = c->access, .space_ref = c->space_ref, .space = c->space,
                        .atom = met->expr.elems[i]})) goto failed;
        } else if (!tf_entries_push(&f->entries, (TfEntry){
                       .access = c->access, .space_ref = c->space_ref,
                       .space = c->space, .atom = met})) goto failed;
        *bound = true;
    } else if (c->kind == TF_COLLECT) {
        bool joint_take = c->joint && c->access == TF_TAKE;
        if (joint_take) {
            status = tf_distinct_tuples(f, c, &found);
            if (status != TF_CONTINUE) goto done;
        }
        if ((CettaExprLen)found.len != found.len) goto failed;
        Atom *collection = atom_expr(f->scratch, found.items, (CettaExprLen)found.len);
        if (!collection) goto failed;
        if (f->conditions_asked_again) {
            Atom *asked[] = {tf_apply(f, c->pattern), collection};
            if (!asked[0] || !tf_keep_condition(f, at, c,
                    atom_expr(f->scratch, asked, 2u), revision, since)) goto failed;
        }
        if (!tf_unify(f, c->collection, collection)) goto done;
        /* A proposal takes nothing. Taking a joint region consumes all
         * copies of each participant, in first-appearance order. */
        if (!f->propose && c->access == TF_TAKE) {
            if (joint_take) status = tf_participant_copies(f, c, &found);
            else for (size_t i = 0u; i < found.len; ++i)
                if (!tf_entries_push(&f->entries, (TfEntry){
                        .access = TF_TAKE, .space_ref = c->space_ref, .space = c->space,
                        .atom = tf_found_met(&found, i)})) goto failed;
        }
        *bound = status == TF_CONTINUE;
    } else goto failed;
    if (*bound && f->conditions_asked_again)
        f->entries.items[before].members = f->entries.len - before - 1u;
done:
    tf_found_free(&found);
    return f->interrupted && status == TF_CONTINUE ? TF_INTERRUPTED : status;
failed:
    tf_found_free(&found);
    return f->effects ? TF_ERROR : TF_FAIL;
}

/* Answering a function location opens the evaluator once for this
 * prefix. A pull provider returns ordered answer/call pairs. A push
 * provider visits the suffix while each answer and its effects are live.
 * Neither can be retried after an error. */
typedef struct {
    TfLetWalk row;
    Atom **results, **givens;
    Atom *preferred;
    size_t len, next, index, available, seen;
    bool keep, he, second, reused;
} TfCall;

static void tf_call_release(TfCall *call) {
    if (!call->reused) tf_end_question(&call->row);
    free(call->row.groups);
    free(call->results);
    free(call->givens);
}

static TfStatus tf_call_open(TfFire *f, size_t at, const TfConjunct *c,
                             TfCall *call, bool *opened) {
    tf_reads_since(f);
    bool met;
    TfStatus status = tf_claims_met(f, &met);
    if (status != TF_CONTINUE || !met) return status;
    *call = (TfCall){.row = {.fire = f, .conjunct = c, .at = at, .slot = f->entries.len},
                     .he = f->host->dialect == CETTA_TRANSFORM_DIALECT_HE,
                     .keep = f->propose && !c->preferred};
    TfLetWalk *walk = &call->row;
    if (!tf_let_resolve(walk))
        return f->effects ? TF_ERROR : TF_FAIL;
    if (call->keep && !walk->unbound)
        walk->integer_test = tf_integer_test(f, c);
    if (c->choice == TF_LET_INTEGER_TEST && !walk->unbound &&
        atom_eq(walk->resolved, c->answer->expr.elems[1]->expr.elems[1]) &&
        tf_integer_test(f, c)) {
        if (transform_trace()) fprintf(stderr, "[transform] reused integer test\n");
        call->reused = true;
        call->len = 1u;
        *opened = true;
        return TF_CONTINUE;
    }
    tf_begin_question(walk);
    Atom *error = NULL;
    if (transform_trace())
        fprintf(stderr, "[transform] evaluate let (%s)\n", f->propose ? "propose" : "fire");
    if (c->choice == TF_LET_UNGUIDED && !c->preferred && f->host->visit_bound) {
        f->effects = true;
        f->visited = true;
        space_look_question(true);
        bool ok = f->host->visit_bound(f->host->context, f->scratch,
            c->expression, tf_bindings(f), walk->unbound, tf_visit_let, walk, &error);
        space_look_question(false);
        status = walk->status;
        if (status == TF_CONTINUE) {
            if (!ok) {
                f->error = error;
                status = TF_ERROR;
            } else if (call->keep) status = tf_label_let(walk);
        }
        tf_call_release(call);
        return status;
    }
    if (!tf_let_evaluate(walk, &call->results, &call->givens, &call->len, &error)) {
        tf_call_release(call);
        f->error = error;
        return TF_ERROR;
    }
    if (f->reads) {
        tf_question_did(walk);
        f->reads->asking = false;
        f->reads->scope.answers = NULL;
    }
    if (!call->he) call->available = call->len;
    else for (size_t i = 0u; i < call->len; ++i)
        call->available += !atom_is_error(call->results[i]);
    if (c->choice == TF_LET_UNGUIDED && c->preferred) {
        call->preferred = tf_apply(f, c->preferred);
        if (!call->preferred) {
            tf_call_release(call);
            return TF_ERROR;
        }
    }
    *opened = true;
    return TF_CONTINUE;
}

static TfStatus tf_call_next(TfFire *f, TfCall *call, bool *present) {
    *present = false;
    for (;;) {
        if (call->next == call->len) {
            if (!call->preferred || call->second) return TF_CONTINUE;
            call->second = true;
            call->next = 0;
            continue;
        }
        size_t i = call->next++;
        if (!call->reused) {
            Atom *result = call->results[i];
            if (call->preferred && atom_alpha_eq(call->preferred, result) == call->second)
                continue;
            if (call->he && atom_is_error(result)) {
                if (!call->available) {
                    if (f->separate_branches && call->row.at < f->plan.propose_len) {
                        Atom *fault = atom_deep_copy(f->answer_arena, result);
                        if (!fault || !tf_reserve_candidate(f) || f->branch == SIZE_MAX)
                            return TF_ERROR;
                        f->candidates[f->candidate_len++] = (TfCandidate){
                            .branch = ++f->branch, .error = fault, .path = tf_keep_path(f)};
                    } else {
                        TfStatus status = tf_semantic_error(f, result);
                        if (status != TF_CONTINUE) return status;
                    }
                }
                continue;
            }
        }
        call->index = i;
        *present = true;
        return TF_CONTINUE;
    }
}

static TfStatus tf_call_solve(TfFire *f, TfCall *call, bool *bound) {
    TfLetWalk *walk = &call->row;
    const TfConjunct *c = walk->conjunct;
    if (call->reused) {
        *bound = true;
        if (!f->propose && !f->reads_answers && f->host->decide_firing &&
            (walk->at > UINT32_MAX || !tf_entries_push(&f->entries, (TfEntry){
                .access = TF_CALL, .conjunct = (uint32_t)walk->at,
                .atom = c->answer->expr.elems[1]})))
            return TF_ERROR;
        return TF_CONTINUE;
    }
    const size_t i = call->index;
    if (i < walk->paths.len) {
        cetta_read_log_go(f->reads->scope.log, walk->paths.items[i].path);
        if (walk->did != walk->paths.items[i].did) f->reads->rested_let = NULL;
        walk->did = walk->paths.items[i].did;
    }
    Atom *given = walk->unbound && call->givens ? call->givens[i] : NULL;
    TfStatus status = tf_bind_answer(walk, call->results[i], given,
                                     call->available, &call->seen, bound);
    if (status != TF_CONTINUE || !*bound) return status;
    if (c->choice != TF_LET_UNGUIDED) call->next = call->len;
    if (f->reads) {
        /* The suffix borrows this answer's read path for its whole search. */
        *bound = false;
        return tf_walk_on(walk);
    }
    return TF_CONTINUE;
}

typedef struct {
    TfConjunct clause;
    TfWalkPlace place;
    union {
        struct {
            TfRead read;
            union { TfPretest pretest; TfParts parts; };
            SpaceMatchScanOccurrence occurrence;
        };
        TfCall call;
    };
    size_t entries, witnesses;
    uint32_t bindings;
    bool stored, filtered, pending, attempted, exhausted;
} TfPort;

/* Neither a staging boundary nor a call with observable alternatives can
 * publish while the search is still constructing its candidates. */
static bool tf_checks_after_search(const TfFire *f) {
    return f->deferred || (f->plan.has_let && !f->first_valid);
}

/* A first answer may skip the tail of a computed search only if
 * every future call is total and pure. A fixed scalar in the first
 * matched row says nothing about the remaining rows. Establish the
 * domain for the entire posting, with the current evaluator's licence. */
static bool tf_total_tail(TfFire *f, const TfConjunct *source) {
    const TfPlan *plan = &f->plan;
    if (f->deferred || f->plan.rule || f->host->reads || f->separate_branches ||
        !f->host->total_i32 || f->host->logic || f->host->environment ||
        f->host->spend || f->host->decide_firing || f->propose || f->reads_answers ||
        !plan->has_bound || plan->has_all || plan->propose_len || plan->has_parts ||
        plan->len < 2 || source->joint || source->exact || !source->space ||
        !space_head_index_admits(source->pattern) || CETTA_COORDINATION_ACTIVE())
        return false;
    uint32_t needed = 0;
    for (size_t i = 1; i < plan->len; ++i) {
        const TfConjunct *c = &plan->items[i];
        Atom *args[2];
        if (c->kind != TF_LET || c->choice != TF_LET_UNGUIDED || c->preferred ||
            !f->host->total_i32(f->host->context, f->scratch, c->expression, args))
            return false;
        for (size_t j = 0; j < 2; ++j) {
            TfPretestValue v;
            if (!tf_pretest_value(f, source->pattern, args[j], &v)) return false;
            if (v.known) {
                if (v.value < INT32_MIN || v.value > INT32_MAX) return false;
            } else {
                if (!v.element || v.element >= 32) return false;
                needed |= 1u << v.element;
            }
        }
    }
    Atom *p = source->pattern;
    return !needed || (space_head_i32_columns(source->space, atom_head_symbol_id(p),
                                               p->expr.len) & needed) == needed;
}

static TfStatus tf_open_port(TfFire *f, size_t at, TfPort *p, bool *opened) {
    *opened = false;
    if (!tf_spend(f)) return TF_INTERRUPTED;
    TfStatus disposition;
    if (!tf_refine(f, NULL, true, &disposition)) return disposition;
    p->clause = f->plan.items[at];
    TfConjunct *c = &p->clause;
    if (c->space_ref) {
        if (atom_has_vars(c->space_ref)) c->space_ref = tf_apply(f, c->space_ref);
        if (!c->space_ref) return f->effects ? TF_ERROR : TF_FAIL;
        c->space = NULL;
        bool resolved = f->host->resolve_space(f->host->context, c->space_ref, &c->space);
        /* A match depends on the atoms selected. The enclosing search
         * also observes the question even when it has no answer. */
        if (f->host->observe_query && resolved && !c->exact) {
            Atom *probe = c->joint || c->part || f->host->logic ? NULL : c->pattern;
            if (probe && atom_has_vars(probe)) probe = tf_apply(f, probe);
            f->host->observe_query(c->space, c->space_ref, probe);
            if (p->place.log && (c->kind == TF_READ || c->kind == TF_TAKE))
                cetta_read_log_go(p->place.log, p->place.path);
        }
        if (!resolved && f->host->dialect == CETTA_TRANSFORM_DIALECT_HE) {
            Atom *parts[] = {atom_symbol(f->scratch, "match"), c->space_ref,
                             c->pattern, f->template_atom};
            return tf_semantic_error(f, atom_error(f->scratch,
                atom_expr(f->scratch, parts, 4u),
                atom_symbol(f->scratch, "match expects a space as the first argument")));
        }
    }
    p->stored = !c->own && (c->kind == TF_READ || c->kind == TF_TAKE);
    p->exhausted = false;
    p->attempted = false;
    p->pending = true;
    if (p->stored) {
        if (c->part) {
            TfStatus status = tf_parts_open(f, c, &p->read, &p->parts);
            *opened = status == TF_CONTINUE;
            return status;
        }
        if (f->bag) {
            bool handled;
            TfStatus status = tf_native_legs(f, at, &handled);
            if (handled) return status;
        }
        if (!at && f->plan.has_let)
            f->first_valid = tf_total_tail(f, c);
        p->filtered = tf_pretest_build(f, at, &p->pretest);
        for (size_t i = 1u; p->filtered && f->extension && i <= p->pretest.len; ++i)
            f->plan.items[at + i].tested = true;
        const CettaTransformRoute *route = f->host->logic ? f->host->logic->route : NULL;
        TfWindow pin;
        if (route && route->replay) pin = (TfWindow){route->slots[at] - 1, 1};
        TfStatus status = tf_read_open(f, &p->read, c->space, c->pattern, tf_scan_order(f->host, c),
                                       route && route->replay ? &pin : NULL);
        if (status != TF_CONTINUE) return status;
    } else if (c->kind == TF_LET) {
        return tf_call_open(f, at, c, &p->call, opened);
    } else if (c->kind == TF_EDIT) {
        return f->effects ? TF_ERROR : TF_FAIL;
    }
    *opened = true;
    return TF_CONTINUE;
}

static TfStatus tf_solve_port(TfFire *f, size_t at, TfPort *p, bool *answer) {
    const TfConjunct *c = &p->clause;
    p->entries = f->entries.len;
    p->witnesses = f->witness_len;
    p->attempted = true;
    if (!p->stored) {
        p->bindings = bindings_builder_save(&f->builder);
        if (c->own) {
            *answer = tf_row_held(c->space, c->row);
            if (*answer && !tf_entries_push(&f->entries, (TfEntry){
                    .access = c->access, .space_ref = c->space_ref,
                    .space = c->space, .atom = c->pattern}))
                return f->effects ? TF_ERROR : TF_FAIL;
            return TF_CONTINUE;
        }
        if (c->kind == TF_LET) return tf_call_solve(f, &p->call, answer);
        return tf_question(f, c, at, answer);
    }
    TfStatus status = c->part
        ? tf_parts_solve(f, c, &p->read, &p->parts, p->occurrence, answer)
        : tf_read_solve(f, &p->read, p->occurrence, c->pattern, c->exact,
                        c->guide, p->filtered ? &p->pretest : NULL, answer);
    if (status != TF_CONTINUE || !*answer) return status;
    /* Entry already enumerated occurrences. Restoring one guided row
     * must not multiply its continuations by the number of copies. */
    if (c->exact && (f->separate_branches || f->plan.memory))
        p->exhausted = true;
    return tf_record_match(f, c, answer);
}

static TfStatus tf_restore_port(TfFire *f, size_t at, TfPort *p, TfStatus status) {
    if (!p->attempted) return status;
    if (p->stored) {
        status = tf_record_route(f, status, at, p->entries);
        if (p->clause.part) f->part_path = p->parts.outer_path;
        tf_read_restore(f, &p->read);
    } else {
        bindings_builder_rollback(&f->builder, p->bindings);
    }
    f->entries.len = p->entries;
    f->witness_len = p->witnesses;
    p->attempted = false;
    return status;
}

static TfStatus tf_check_ports(TfFire *f, size_t at) {
    if (!tf_spend(f)) return TF_INTERRUPTED;
    TfStatus status;
    if (!tf_refine(f, at == f->plan.len ? f->template_atom : NULL, true, &status))
        return status;
    if (f->propose) return tf_propose(f);
    if (f->plan.has_all && !f->extension) return tf_extend(f, at);
    return tf_finish(f);
}

static TfStatus tf_close_port(TfPort *p, TfStatus status) {
    if (p->stored) {
        if (p->clause.part) {
            free(p->parts.positions);
            free(p->parts.frames);
        }
        tf_read_close(&p->read);
    } else if (p->clause.kind == TF_LET) {
        if (status == TF_CONTINUE && p->call.keep)
            status = tf_label_let(&p->call.row);
        tf_call_release(&p->call);
    }
    tf_walk_leave(&p->place);
    return status;
}

/* Interpret a sequence of ports over the atom store. The same cursor as
 * tc_find_firing chooses which port, row and substitution to ask next.
 * A phase ends at a proposal, a kernel candidate, or one row of an all
 * extension. An empty extension is still a kernel candidate. */
static TfStatus tf_search(TfFire *f, size_t start) {
    size_t end = tf_phase_end(f);
    if (end < start || end - start > SIZE_MAX / sizeof(TfPort))
        return f->effects ? TF_ERROR : TF_FAIL;
    TcFindCursor cursor = tc_find_start(end - start);
    TfPort local[2];
    TfPort *ports = cursor.count <= 2u ? local : cetta_malloc(cursor.count * sizeof(*ports));
    if (!ports) return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = TF_CONTINUE;
    f->placed = true;
    while (status == TF_CONTINUE && cursor.action != TC_FIND_EXHAUSTED &&
           cursor.action != TC_FIND_SELECTED) {
        size_t at = start + cursor.at;
        bool yes = false;
        if (!f->propose && !f->extension && at == f->plan.propose_len &&
            (cursor.action == TC_FIND_OPEN || cursor.action == TC_FIND_CHECK)) {
            if (f->branch == SIZE_MAX) { status = TF_ERROR; break; }
            ++f->branch;
            f->chosen = f->entries.len;
        }
        if (cursor.action == TC_FIND_CHECK) {
            status = tf_check_ports(f, at);
            if (status == TF_STOP || status == TF_CONTINUE)
                tc_find_reply(&cursor, status == TF_STOP);
            continue;
        }
        TfPort *p = &ports[cursor.at];
        switch (cursor.action) {
        case TC_FIND_OPEN:
            p->place = tf_walk_place(f);
            status = tf_open_port(f, at, p, &yes);
            if (!yes) tf_walk_leave(&p->place);
            break;
        case TC_FIND_FETCH:
            if (p->exhausted) break;
            if (p->stored) status = tf_read_next(f, &p->read, &p->occurrence, &yes);
            else if (p->clause.kind == TF_LET) status = tf_call_next(f, &p->call, &yes);
            else { yes = p->pending; p->pending = false; }
            break;
        case TC_FIND_SOLVE:
            status = tf_solve_port(f, at, p, &yes);
            break;
        case TC_FIND_RESTORE:
            status = tf_restore_port(f, at, p, status);
            yes = !p->exhausted && p->stored && p->clause.part && p->parts.started;
            break;
        case TC_FIND_CLOSE:
            status = tf_close_port(p, status);
            tc_find_reply(&cursor, false);
            continue;
        default: status = TF_ERROR; break;
        }
        if (status == TF_CONTINUE) tc_find_reply(&cursor, yes);
    }
    for (size_t n = tc_find_opened(&cursor); n; --n) {
        TfPort *p = &ports[n-1];
        status = tf_restore_port(f, start + n-1, p, status);
        status = tf_close_port(p, status);
    }
    if (ports != local) free(ports);
    return status;
}

/* ── Validation and the commit ─────────────────────────────────────────── */

static bool tf_exact_occurrences(const TfFire *f) {
    return f->host->logic && f->host->logic->exact_occurrences;
}

typedef struct {
    const TfEntries *kernel;
    const TfFiring *firings;
    size_t firing_len;
    Atom *extension_basis;
} TfFootprint;

static size_t tf_footprint_len(const TfFootprint *fp) {
    size_t len = fp->kernel->len;
    for (size_t r = 0u; r < fp->firing_len; r++)
        len += fp->firings[r].entries.len;
    return len;
}

static bool tf_note_selected(const TfFire *f, const TfFootprint *fp) {
    const CettaTransformLogic *logic = f->host->logic;
    if (!logic || !logic->selected_occurrence) return true;
    for (size_t part = 0; part <= fp->firing_len; ++part) {
        const TfEntries *entries = part ? &fp->firings[part - 1u].entries : fp->kernel;
        for (size_t i = 0; i < entries->len; ++i) {
            const TfEntry *entry = &entries->items[i];
            if ((entry->access == TF_READ || entry->access == TF_TAKE ||
                 entry->access == TF_EDIT) &&
                !logic->selected_occurrence(f->host->context, entry->atom, part ? part - 1u : SIZE_MAX))
                return false;
        }
    }
    return true;
}

/* The footprint grouped by equal entries, in the order each first occurs:
 * tf:count is a group's size, and tf:apply-takes visits the take groups in
 * this order. */
typedef struct {
    const TfEntry *entry; /* the first occurrence */
    size_t part;          /* zero for the kernel, else the extension row + 1 */
    uint64_t hash;
    size_t count;
    size_t reads;         /* take and edit groups: read entries of the same atom */
    bool kept;            /* an all reads the atom: every copy that is stored */
    size_t edits;         /* edit groups: the occurrences their parts are in;
                           * take groups: those of the same atom */
    size_t stored;
    void *prepared;       /* first take only: retained live selection */
} TfGroup;

typedef struct TfGroups {
    TfGroup *groups;
    size_t len;
    size_t *slots;        /* open addressing over group indices, +1 */
    size_t mask;
    bool exact;
} TfGroups;

typedef struct TfReadyReceipt {
    TfGroups groups;
    CettaTransformWitness *witnesses;
    size_t count;
    SpaceReadToken views[];
} TfReadyReceipt;

/* The hash a group of equal entries shares.  Up to renaming, entries are
 * grouped by the dialect's equality (tf_entry_eq), so they are hashed by its
 * key (term_equality.h), which HE's and PeTTa's equality share: numbers by
 * value, so 1 and 1.0 meet in HE, and every variable alike. */
static uint64_t tf_entry_hash(TfKind access, const TfEntry *e, bool exact) {
    if (exact)
        return (space_instance_id(e->space) * UINT64_C(31) + atom_hash(e->atom)) * 2u + (uint64_t)access;
    return (cetta_term_key_of_atom(e->space_ref) * 31u +
            cetta_term_key_of_atom(e->atom)) * 2u + (uint64_t)access;
}

static TfGroup *tf_group_find(TfGroups *g, TfKind access, const TfEntry *e,
                              uint64_t hash, size_t **slot_out) {
    size_t at = (size_t)hash & g->mask;
    for (;;) {
        size_t index = g->slots[at];
        if (index == 0u) {
            *slot_out = &g->slots[at];
            return NULL;
        }
        TfGroup *group = &g->groups[index - 1u];
        if (group->hash == hash && tf_entry_eq(group->entry, access, e, g->exact))
            return group;
        at = (at + 1u) & g->mask;
    }
}

/* Whether two paths, lists of positions, are apart: neither begins the
 * other (term_parts.h, cetta_part_paths_apart). */
static bool tf_paths_apart(const Atom *left, const Atom *right) {
    CettaExprLen common = left->expr.len < right->expr.len ? left->expr.len
                                                           : right->expr.len;
    for (CettaExprLen i = 0u; i < common; i++)
        if (!atom_eq(left->expr.elems[i], right->expr.elems[i]))
            return true;
    return false;
}

/* The occurrence each of the N parts PATHS name, taken from equal atoms, is
 * in: the first whose parts so far are all apart from it, or a new one, in
 * order (transform_core.h, parts).  OCCURRENCE_OF[i] receives it; the
 * answer is how many. */
static size_t tf_part_occurrences(Atom *const *paths, size_t n,
                                  size_t *occurrence_of) {
    size_t occurrences = 0u;
    for (size_t i = 0u; i < n; i++) {
        size_t joined = occurrences;
        for (size_t o = 0u; o < occurrences && joined == occurrences; o++) {
            bool apart = true;
            for (size_t j = 0u; apart && j < i; j++)
                if (occurrence_of[j] == o)
                    apart = tf_paths_apart(paths[i], paths[j]);
            if (apart)
                joined = o;
        }
        occurrence_of[i] = joined;
        if (joined == occurrences)
            occurrences++;
    }
    return occurrences;
}

/* How many occurrences of ENTRY's atom the footprint's takes of its parts
 * edit (tf_part_occurrences): 0 when memory ran out. */
static size_t tf_edit_occurrences(const TfFootprint *fp, const TfEntry *entry,
                                  bool exact) {
    size_t n = 0u;
    for (size_t part = 0u; part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; i < entries->len; i++)
            n += entries->items[i].access == TF_EDIT &&
                 tf_entry_eq(entry, TF_EDIT, &entries->items[i], exact) ? 1u : 0u;
    }
    Atom **paths = cetta_malloc((n ? n : 1u) * sizeof(*paths));
    size_t *occurrence_of = cetta_malloc((n ? n : 1u) * sizeof(*occurrence_of));
    size_t k = 0u, occurrences = 0u;
    if (paths && occurrence_of) {
        for (size_t part = 0u; part <= fp->firing_len; part++) {
            const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
            for (size_t i = 0u; i < entries->len; i++)
                if (entries->items[i].access == TF_EDIT &&
                    tf_entry_eq(entry, TF_EDIT, &entries->items[i], exact))
                    paths[k++] = entries->items[i].path;
        }
        occurrences = tf_part_occurrences(paths, k, occurrence_of);
    }
    free(paths);
    free(occurrence_of);
    return occurrences;
}

static bool tf_groups_build(const TfFootprint *fp, TfGroups *g, bool exact) {
    size_t len = tf_footprint_len(fp);
    size_t cap = 16u;
    while (cap < 2u * len + 2u)
        cap <<= 1u;
    *g = (TfGroups){.exact = exact};
    g->groups = cetta_malloc(sizeof(TfGroup) * (len ? len : 1u));
    g->slots = calloc(cap, sizeof(size_t));
    g->mask = cap - 1u;
    if (!g->groups || !g->slots)
        return false;
    const TfEntries *parts_kernel = fp->kernel;
    for (size_t part = 0u; part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? parts_kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; i < entries->len; i++) {
            const TfEntry *e = &entries->items[i];
            if (tf_condition_kind(e->access))
                continue; /* asked again by tf_conditions_hold */
            uint64_t hash = tf_entry_hash(e->access, e, exact);
            size_t *slot = NULL;
            TfGroup *group = tf_group_find(g, e->access, e, hash, &slot);
            bool kept = part > 0u && e->access == TF_READ;
            if (group) {
                group->count++;
                group->kept = group->kept || kept;
                continue;
            }
            g->groups[g->len] = (TfGroup){
                .entry = e, .part = part, .hash = hash, .count = 1u, .kept = kept,
            };
            *slot = ++g->len;
        }
    }
    for (size_t i = 0u; i < g->len; i++) {
        TfGroup *take = &g->groups[i];
        if (take->entry->access != TF_TAKE && take->entry->access != TF_EDIT)
            continue;
        size_t *slot = NULL;
        TfGroup *read = tf_group_find(g, TF_READ, take->entry,
                                      tf_entry_hash(TF_READ, take->entry, exact), &slot);
        take->reads = read ? read->count : 0u;
        take->kept = read && read->kept;
    }
    /* An atom whose parts the firing takes: each occurrence they are in is
     * one take of it. */
    for (size_t i = 0u; i < g->len; i++) {
        TfGroup *edit = &g->groups[i];
        if (edit->entry->access != TF_EDIT)
            continue;
        edit->edits = tf_edit_occurrences(fp, edit->entry, exact);
        if (!edit->edits)
            return false;
        size_t *slot = NULL;
        TfGroup *take = tf_group_find(g, TF_TAKE, edit->entry,
                                      tf_entry_hash(TF_TAKE, edit->entry, exact), &slot);
        if (take)
            take->edits = edit->edits;
    }
    return true;
}

static void tf_groups_free(TfFire *f, TfGroups *g) {
    if (f->host->discard_take) {
        for (size_t i = 0u; i < g->len; i++) {
            if (g->groups[i].prepared) {
                f->host->discard_take(f->host->context, g->groups[i].prepared);
                g->groups[i].prepared = NULL;
            }
        }
    }
    free(g->groups);
    free(g->slots);
}

static void tf_ready_free(TfFire *f) {
    if (!f->ready) return;
    tf_groups_free(f, &f->ready->groups);
    free(f->ready->witnesses);
    free(f->ready);
    f->ready = NULL;
}

/* Every atom the firing's walk read in SPACE is still stored: no atom has
 * left the space since the walk began, its prefix epoch being older than
 * the walk.  A view over a base space answers no: its reads are counted. */
static bool tf_reads_kept(const TfFire *f, const Space *space) {
    return space && !space->overlay_base &&
           space_prefix_epoch(space) < f->read_clock;
}

/* The group that takes the atom ENTRY claims, whole or else parts of it. */
static TfGroup *tf_take_of(TfGroups *g, const TfEntry *entry) {
    size_t *slot = NULL;
    TfGroup *take = tf_group_find(g, TF_TAKE, entry,
                                  tf_entry_hash(TF_TAKE, entry, g->exact), &slot);
    return take ? take : tf_group_find(g, TF_EDIT, entry,
                                       tf_entry_hash(TF_EDIT, entry, g->exact), &slot);
}

/* The copies of its atom that TAKE's firing needs: those it takes, whole or
 * parts of them, and one more when it also reads the atom. */
static size_t tf_copies_needed(const TfGroup *take) {
    return (take->entry->access == TF_TAKE ? take->count : 0u) + take->edits +
           (take->reads > 0u ? 1u : 0u);
}

/* Release the cursors before publication. A receipt survives that
 * release only at the revisions at which its occurrences were read. */
static bool tf_ready_current(const TfReadyReceipt *ready) {
    if (!ready->witnesses)
        for (size_t i = 0; i < ready->groups.len; ++i)
            if (!space_read_token_unmoved(ready->views[i],
                                                     ready->groups.groups[i].entry->space))
                return false;
    for (size_t i = 0u; i < ready->count; i++)
        if (!space_read_token_unmoved(ready->witnesses[i].view,
                                                  ready->witnesses[i].space)) return false;
    return true;
}

static bool tf_footprint_takes(const TfFootprint *fp) {
    for (size_t part = 0u; part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; i < entries->len; i++)
            if (entries->items[i].access == TF_TAKE ||
                entries->items[i].access == TF_EDIT) return true;
    }
    return false;
}

typedef bool (*TfCopyVisit)(TfFire *f, const SpaceMatchScan *scan,
                            SpaceMatchScanOccurrence occurrence, Atom *copy,
                            void *data);

/* Each stored atom of `space` that is `atom`: the same atom or, for an atom
 * with variables, the same but for their names, as a footprint groups its
 * entries (tf_entry_eq).  A stored atom that `atom` only unifies with is
 * another atom.  No more are visited once VISIT answers false. */
static TfStatus tf_visit_copies(TfFire *f, Space *space, Atom *atom,
                                TfCopyVisit visit, void *data) {
    if (!space)
        return TF_CONTINUE; /* an empty location */
    /* The atom as stored: its variables are its own, whatever the firing's
     * bindings made of them.  The scan offers the stored atoms the atom may
     * meet, and a stored atom is a copy when it is the atom. */
    SpaceMatchScan scan;
    if (space_match_scan_open(&scan, space, f->scratch, atom,
                              SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
        SPACE_MATCH_CURSOR_READY)
        return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = TF_CONTINUE;
    for (;;) {
        if (!tf_spend(f)) { status = TF_INTERRUPTED; break; }
        SpaceMatchScanOccurrence occurrence;
        SpaceMatchScanStep step = tf_scan_next(&scan, &occurrence);
        if (step == SPACE_MATCH_SCAN_END)
            break;
        if (step != SPACE_MATCH_SCAN_OCCURRENCE) {
            status = f->effects ? TF_ERROR : TF_FAIL;
            break;
        }
        ArenaMark mark = arena_mark(f->scratch);
        Atom *candidate = tf_scan_view(&scan, occurrence, f->scratch, true);
        bool done = candidate && (tf_exact_occurrences(f) ?
                atom_eq(candidate, atom) : atom_alpha_eq(candidate, atom)) &&
            !visit(f, &scan, occurrence, candidate, data);
        arena_reset(f->scratch, mark);
        if (done)
            break;
    }
    space_match_scan_release(&scan);
    return status;
}

typedef struct {
    size_t limit, *count;
    AtomId *id;
} TfCopyCount;

static bool tf_count_copy(TfFire *f, const SpaceMatchScan *scan,
                          SpaceMatchScanOccurrence occurrence, Atom *copy,
                          void *data) {
    (void)f, (void)scan, (void)copy;
    TfCopyCount *copies = data;
    if (copies->id) {
        if (*copies->count && occurrence.id != *copies->id)
            return true;
        *copies->id = occurrence.id;
    }
    return ++(*copies->count) != copies->limit;
}

/* Those counted: LIMIT at most, where it is not 0.  ID, when not NULL, becomes
 * the record of the first, and only the copies with that record count. */
static TfStatus tf_each_copy(TfFire *f, Space *space, Atom *atom,
                             size_t limit, size_t *count, AtomId *id) {
    return tf_visit_copies(f, space, atom, tf_count_copy,
                           &(TfCopyCount){limit, count, id});
}

/* The unit consumed by a take is an occurrence of its matched atom up
 * to renaming (tf_entry_eq). Rows that merely unify with that atom do
 * not supply additional copies. Stop at LIMIT where only that many are
 * needed. */
static bool tf_stored(TfFire *f, const TfEntry *entry, size_t limit,
                      size_t *out) {
    *out = 0u;
    return tf_each_copy(f, entry->space, entry->atom, limit, out, NULL) ==
           TF_CONTINUE;
}

/* Whether group I of a firing is the rule that fires, and only that. */
static bool tf_group_own(const TfFire *f, const TfGroups *g, size_t i) {
    const TfGroup *group = &g->groups[i];
    return i == 0u && f->plan.rule &&
           group->count + group->reads + group->edits == 1u;
}

/* How many copies of group I's atom are stored, NEEDED at most. */
static bool tf_group_stored(TfFire *f, TfGroups *g, size_t i, size_t needed) {
    TfGroup *group = &g->groups[i];
    if (!tf_group_own(f, g, i))
        return tf_stored(f, group->entry, needed, &group->stored);
    group->stored = tf_row_held(group->entry->space, f->plan.rule->row) ? 1u : 0u;
    return true;
}

/* tf:valid: each taken atom is stored with the multiplicity the firing takes,
 * plus one more copy when the firing also reads it, and each atom it only
 * reads is stored: the step reads and takes only stored occurrences
 * (ConstraintMultisetRewriting.OccurrenceStep, Valid.occurrences).  An all
 * reads every copy there is, so beside it none is taken, however many are
 * stored (OccurrenceCommits.CopiesTakenAndKept, beside_every_copy_iff).  The walk
 * found each read stored, and an atom leaves a space only with a new prefix
 * epoch: while the clock of prefix epochs stands where it stood when the walk
 * began, or the space a read was made in holds an older epoch, the read is
 * still stored and is not counted again. */
static TfStatus tf_valid(TfFire *f, TfGroups *g, bool *valid) {
    *valid = true;
    bool first_take = true;
    bool reads_kept = space_prefix_epoch_clock() == f->read_clock;
    for (size_t i = 0u; i < g->len && *valid; i++) {
        TfGroup *group = &g->groups[i];
        if (group->kept && group->entry->access != TF_READ) {
            *valid = false;
            break;
        }
        if (group->entry->access == TF_EDIT) {
            /* An atom also taken whole is validated with its takes. */
            size_t *slot = NULL;
            if (tf_group_find(g, TF_TAKE, group->entry,
                              tf_entry_hash(TF_TAKE, group->entry, g->exact), &slot))
                continue;
            size_t needed = tf_copies_needed(group);
            if (!tf_group_stored(f, g, i, needed))
                return f->effects ? TF_ERROR : TF_FAIL;
            *valid = group->stored >= needed;
            continue;
        }
        if (group->entry->access != TF_TAKE) {
            if (group->entry->access == TF_READ && !reads_kept &&
                !tf_reads_kept(f, group->entry->space) &&
                !tf_take_of(g, group->entry)) { /* a take counts its copy */
                if (!tf_group_stored(f, g, i, 1u))
                    return f->effects ? TF_ERROR : TF_FAIL;
                *valid = group->stored != 0u;
            }
            continue;
        }
        TfGroup *take = group;
        bool own = tf_group_own(f, g, i);
        if (first_take && !own && f->host->prepare_take && f->host->commit_take &&
            f->host->discard_take) {
            if (take->prepared) {
                f->host->discard_take(f->host->context, take->prepared);
                take->prepared = NULL;
            }
            bool prepared = f->host->prepare_take(
                f->host->context, take->entry->space_ref, take->entry->atom,
                take->count, &take->prepared, &take->stored);
            if (!prepared)
                cetta_runtime_stats_inc(
                    CETTA_RUNTIME_COUNTER_TRANSFORM_TAKE_PREPARATION_DECLINED);
        }
        first_take = first_take && own;
        size_t needed = tf_copies_needed(take);
        if (!take->prepared && !tf_group_stored(f, g, i, needed))
            return f->effects ? TF_ERROR : TF_FAIL;
        *valid = take->stored >= needed;
    }
    return TF_CONTINUE;
}

/* Whether two entries claim one atom and more than one copy of it. */
static bool tf_claims_clash(const TfEntry *a, const TfEntry *b, bool exact) {
    return !tf_condition_kind(a->access) && !tf_condition_kind(b->access) &&
           (a->access != TF_READ || b->access != TF_READ) &&
           tf_entry_eq(a, a->access, b, exact);
}

/* Whether the spaces hold, now that the match has met them, the copies it
 * claims of the atoms it met since the last let: an atom is met where a copy
 * is left for the claim.  Two claims of one atom can need more than the copy
 * they met, and a let answered on another branch can have removed that one.
 * Asked before code runs, which could add the copy that is missing, and when
 * the match is complete; the commit asks again (tf_valid).  An extension's
 * claims are its whole candidate's. */
static TfStatus tf_claims_met(TfFire *f, bool *met) {
    enum { TF_FEW_CLAIMS = 8 };
    const TfEntry *claims = f->entries.items;
    const size_t len = f->entries.len;
    const size_t from = f->lets ? f->lets->slot : 0u;
    const bool exact = tf_exact_occurrences(f);
    const bool left = space_prefix_epoch_clock() != f->read_clock;
    *met = true;
    bool ask = from < len && len > TF_FEW_CLAIMS;
    for (size_t i = from; !ask && i < len; i++) {
        ask = left && !tf_condition_kind(claims[i].access) &&
              !tf_reads_kept(f, claims[i].space);
        for (size_t j = 0u; !ask && j < i; j++)
            ask = tf_claims_clash(&claims[i], &claims[j], exact);
    }
    if (!ask)
        return TF_CONTINUE;
    const TfFootprint match = {.kernel = &f->entries};
    TfGroups g = {0};
    bool counted = tf_groups_build(&match, &g, exact);
    for (size_t i = from; counted && *met && i < len; i++) {
        /* Of the rule that fires, its first claim, the row itself is held. */
        if (tf_condition_kind(claims[i].access) || (i == 0u && f->plan.rule))
            continue;
        TfGroup *take = tf_take_of(&g, &claims[i]);
        if (take ? take->stored != 0u : !left || tf_reads_kept(f, claims[i].space))
            continue;
        size_t needed = take ? tf_copies_needed(take) : 1u, stored = 0u;
        counted = tf_stored(f, take ? take->entry : &claims[i], needed, &stored);
        if (take)
            take->stored = stored;
        *met = stored >= needed;
    }
    tf_groups_free(f, &g);
    if (!counted)
        return f->interrupted ? TF_INTERRUPTED : f->effects ? TF_ERROR : TF_FAIL;
    if (!*met && f->extension)
        f->unmet = true;
    return TF_CONTINUE;
}

/* Condition entry E asked again of its SPACE now: *HOLD whether it answers
 * as it did when the walk asked it. */
static TfStatus tf_condition_again(TfFire *f, const TfEntry *e, Space *space,
                                   bool *hold) {
    TfConjunct asked = f->plan.items[e->conjunct];
    asked.space = space;
    asked.exact = false;
    asked.pattern = e->atom->expr.elems[0];
    Atom *expected = e->atom->expr.elems[1];
    TcRegionDemand demand = tf_region(e->access);
    TfFound found = {.limit = (size_t)tc_region_limit(demand), .conjunct = &asked};
    uint32_t mark = bindings_builder_save(&f->builder);
    TfStatus status = tf_condition(f, &asked, &found);
    if (status == TF_CONTINUE && e->access == TF_COLLECT && asked.joint &&
        asked.access == TF_TAKE)
        status = tf_distinct_tuples(f, &asked, &found);
    if (status == TF_CONTINUE) {
        if (e->access != TF_COLLECT) {
            *hold = tc_region_result(demand, found.len, true) == TC_REGION_ANSWERED;
        } else if ((CettaExprLen)found.len != found.len) {
            *hold = false;
        } else {
            Atom *now = atom_expr(f->scratch, found.items,
                                  (CettaExprLen)found.len);
            if (now)
                *hold = atom_alpha_eq(now, expected);
            else
                status = f->effects ? TF_ERROR : TF_FAIL;
        }
    }
    bindings_builder_rollback(&f->builder, mark);
    tf_found_free(&found);
    return status;
}

/* tf:conditions-hold: each condition the walk asked answers at the commit as
 * it answered the walk (an absence is still absent, a unique still has one
 * match, a collection still collects the same atoms), as the step asks
 * every condition of the state it happens at.  A condition is asked again
 * only where its space has changed since the walk asked it: a space at the
 * same revision answers the same, and a name that had none may have one now.
 * A view over a base space is asked again.  What a let's code read has to be so
 * still: where it was not, the let has been asked again before this
 * (tf_candidates_asked), when no space was held.
 * The walk keeps conditions where evaluation or admission can intervene. */
static TfStatus tf_conditions_hold(TfFire *f, const TfFootprint *fp,
                                   bool *hold) {
    *hold = true;
    if (!f->conditions_kept)
        return TF_CONTINUE;
    for (size_t part = 0u; *hold && part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; *hold && i < entries->len; i++) {
            TfEntry *e = &entries->items[i];
            if (tf_is_read(e)) {
                TfStatus status = tf_read_holds(f, e, hold);
                if (status != TF_CONTINUE)
                    return status;
                continue;
            }
            if (!tf_condition_kind(e->access) || e->access == TF_LET || e->access == TF_CALL)
                continue;
            Space *space = e->space;
            if (!space &&
                !f->host->resolve_space(f->host->context, e->space_ref, &space))
                return TF_ERROR;
            if (!space || (space == e->space && !space->overlay_base &&
                           space_revision(space) == e->revision))
                continue;
            TfStatus status = tf_condition_again(f, e, space, hold);
            if (status != TF_CONTINUE)
                return status;
        }
    }
    return TF_CONTINUE;
}

/* ── A rule that stays, and a firing that takes nothing (rule_memory.h) ─── */

typedef struct {
    RuleRead *read;
    Space *space;           /* a step's own copy of it may be what is read */
    AtomId rule;            /* if it is the rule itself that is counted */
} TfCopies;

static bool tf_note_copy(TfFire *f, const SpaceMatchScan *scan,
                         SpaceMatchScanOccurrence occurrence, Atom *copy,
                         void *data) {
    (void)f;
    TfCopies *copies = data;
    TermUniverse *universe = copies->space->native.universe;
    AtomId id = space_match_scan_universe(scan) == universe
        ? occurrence.id : CETTA_ATOM_ID_NONE;
    /* A rule that is equal but for the names of its variables has a memory of its
     * own. */
    if (copies->rule != CETTA_ATOM_ID_NONE &&
        (id != CETTA_ATOM_ID_NONE
             ? id != copies->rule
             : !term_universe_atom_id_eq(universe, copies->rule, copy)))
        return true;
    if (copies->rule != CETTA_ATOM_ID_NONE)
        id = copies->rule;
    else if (id == CETTA_ATOM_ID_NONE)
        id = space_copies_id(copies->space, copy, true);
    rule_memory_copy(copies->read, copies->space, id);
    return true;
}

/* What the candidate C has found out about all the atoms of a kind, and which
 * parts it has read, in the order of its sources; NULL if nothing. */
static Atom *tf_candidate_values(TfFire *f, const TfCandidate *c) {
    /* A `once` chooses for all that follows it: which it was is no matter. */
    bool all = f->plan.has_all && f->plan.kernel_len == f->plan.propose_len;
    size_t len = 0u, cap = c->chosen + (all ? c->firing_len + 1u : 0u);
    Atom **values = arena_alloc(f->scratch, (cap + 1u) * sizeof(*values));
    for (size_t i = 0u; i < c->chosen; i++) {
        const TfEntry *entry = &c->kernel.items[i];
        if (entry->access == TF_COLLECT)
            values[len++] = entry->atom;
        else if (entry->access == TF_READ && entry->path)
            values[len++] = entry->path;
    }
    for (size_t r = 0u; all && r < c->firing_len; r++) {
        const TfEntries *entries = &c->firings[r].entries;
        Atom **met = arena_alloc(f->scratch, (2u * entries->len + 1u) * sizeof(*met));
        CettaExprLen met_len = 0u;
        for (size_t i = 0u; i < entries->len; i++) {
            if (entries->items[i].access != TF_READ)
                continue;
            met[met_len++] = entries->items[i].atom;
            if (entries->items[i].path)
                met[met_len++] = entries->items[i].path;
        }
        values[len++] = atom_expr(f->scratch, met, met_len);
    }
    if (all)
        values[len++] = atom_unit(f->scratch);
    return len ? term_universe_alpha_canonicalize_atom(
        f->scratch, atom_expr(f->scratch, values, (CettaExprLen)len)) : NULL;
}

/* Whether the rule has yet to fire on what C has read, or C takes something.
 * C's first entry is the rule itself. */
static TfStatus tf_candidate_new(TfFire *f, const TfCandidate *c, bool *is_new) {
    TfFootprint fp = {&c->kernel, c->firings, c->firing_len, c->extension_basis};
    RuleMemory *memory = f->plan.memory;
    *is_new = true;
    rule_memory_drop(memory);
    if (tf_footprint_takes(&fp))
        return TF_CONTINUE;
    TfStatus status = tf_conditions_hold(f, &fp, is_new);
    if (status != TF_CONTINUE || !*is_new)
        return status;
    uint32_t reads = 0u;
    for (size_t i = 0u; status == TF_CONTINUE && i < c->chosen; i++) {
        const TfEntry *entry = &c->kernel.items[i];
        if (entry->access != TF_READ)
            continue;
        TfCopies copies = {.space = entry->space,
            .rule = reads == 0u ? memory->rule : CETTA_ATOM_ID_NONE};
        while (copies.space->stands_for)
            copies.space = copies.space->stands_for;
        copies.read = rule_memory_read(memory, reads++, entry->space, entry->atom);
        if (copies.read)
            status = tf_visit_copies(f, entry->space, entry->atom, tf_note_copy, &copies);
    }
    if (status == TF_CONTINUE)
        *is_new = rule_memory_new(memory, reads, tf_candidate_values(f, c));
    return status;
}

/* What a firing's undo could not undo, as the firing's error names it: one
 * (SPACE ATOM COPIES) for each atom, COPIES the copies of ATOM not put back
 * into SPACE, or not removed from it.  ENTRIES holds up to CAPACITY of them,
 * allocated when the first is noted. */
typedef struct {
    Atom **entries;
    size_t len, capacity;
} TfUndone;

static void tf_undone_note(TfFire *f, TfUndone *undone, size_t capacity,
                           Atom *space_ref, Atom *atom, size_t copies) {
    Arena *a = f->answer_arena;
    if (!undone->entries) {
        undone->entries = arena_alloc(a, sizeof(*undone->entries) * capacity);
        undone->capacity = undone->entries ? capacity : 0u;
    }
    Atom *entry = undone->len < undone->capacity
        ? atom_expr3(a, space_ref, atom, atom_int(a, (int64_t)copies)) : NULL;
    if (entry)
        undone->entries[undone->len++] = entry;
}

/* (NAME ENTRY ...) of what UNDONE noted, (NAME) of nothing. */
static Atom *tf_undone_list(TfFire *f, const char *name, const TfUndone *undone) {
    Arena *a = f->answer_arena;
    Atom **elems = arena_alloc(a, sizeof(*elems) * (undone->len + 1u));
    if (!elems)
        return NULL;
    elems[0] = atom_symbol(a, name);
    for (size_t i = 0u; i < undone->len; i++)
        elems[i + 1u] = undone->entries[i];
    return elems[0] ? atom_expr(a, elems, (CettaExprLen)(undone->len + 1u)) : NULL;
}

/* The error of a firing that did not commit and whose undo was incomplete:
 * (Error TEMPLATE (TransformUndoIncomplete CAUSE (lost ENTRY ...) (left
 * ENTRY ...))).  CAUSE is the error the firing met, lost the copies it took
 * that its space did not take back, left the atoms it made that the
 * destination did not give up; each ENTRY is (SPACE ATOM COPIES).  The store
 * is then neither the one the firing found nor the one it would have left,
 * and the error says exactly by which atoms. */
static Atom *tf_undo_incomplete(TfFire *f, Atom *cause, const TfUndone *lost,
                                const TfUndone *left) {
    Arena *a = f->answer_arena;
    TfUndone none = {0};
    Atom *name = atom_symbol(a, "TransformUndoIncomplete");
    Atom *lost_list = tf_undone_list(f, "lost", lost ? lost : &none);
    Atom *left_list = tf_undone_list(f, "left", left ? left : &none);
    if (!cause)
        cause = atom_symbol(a, "TransformRealizationFailed");
    Atom *reason = name && cause && lost_list && left_list
        ? atom_expr(a, (Atom *[]){name, cause, lost_list, left_list}, 4u) : NULL;
    /* Without memory for the lists the name alone still says it. */
    if (!reason)
        reason = name;
    return reason ? atom_error(a, f->template_atom, reason) : NULL;
}

bool cetta_transform_error_undo_incomplete(const Atom *error) {
    if (!error || !atom_is_error((Atom *)error) || error->expr.len != 3u)
        return false;
    const Atom *reason = error->expr.elems[2];
    if (reason->kind == ATOM_EXPR && reason->expr.len != 0u)
        reason = reason->expr.elems[0];
    return atom_is_symbol((Atom *)reason, "TransformUndoIncomplete");
}

/* Use the host's add-atom to put copies back in removal order. Restore
 * every group before LAST, then DONE copies of LAST. Record any copy
 * the host refuses in LOST. */
static void tf_restore_taken(TfFire *f, const TfGroups *g, Atom **taken,
                             size_t last, size_t done, TfUndone *lost) {
    size_t copies = 0u, restored = 0u;
    for (size_t i = 0u; i <= last; i++) {
        const TfGroup *take = &g->groups[i];
        if (take->entry->access != TF_TAKE || tf_group_own(f, g, i))
            continue;
        size_t n = i < last ? take->count : done, back = 0u;
        for (size_t k = 0u; k < n; k++)
            if (!f->host->add_atom(f->host->context, take->entry->space_ref, taken[i]))
                back++;
        copies += n;
        restored += back;
        if (back < n)
            tf_undone_note(f, lost, last + 1u, take->entry->space_ref,
                           taken[i], n - back);
    }
    if (transform_trace())
        fprintf(stderr, "[transform] commit refused: %zu of %zu taken copies restored\n",
                restored, copies);
}

/* The atoms instance INSTANCE makes in a firing's destination: tf:split's
 * parts where SPLIT (a comma template), the instance itself otherwise. */
static size_t tf_make_count(Atom *instance, bool split) {
    return split ? (size_t)instance->expr.len - 1u : 1u;
}

static Atom *tf_make_part(Atom *instance, bool split, size_t k) {
    return split ? instance->expr.elems[k + 1u] : instance;
}

/* ── Takes of parts ─────────────────────────────────────────────────────
 * A firing's takes of parts (TF_EDIT entries) edit the occurrences they are
 * in, each where it stands (transform_core.h, parts): the atoms the firing
 * makes fill them, one each, in footprint order; the parts taken from
 * equal atoms are grouped into occurrences (tf_part_occurrences), and each
 * occurrence's version is built and admitted, as a take of the atom and a
 * make of the version, before the firing writes anything. */
typedef struct {
    Space *space;          /* as the conjunct names it */
    Atom *space_ref;
    Atom *atom;            /* the occurrence's atom */
    Atom *version;         /* its new version */
    Atom **paths;          /* the parts taken, and what fills each */
    Atom **made;
    size_t count;
    /* The write: the occurrence's position, what it held and holds, what
     * the write did with the version where the space moved the occurrence
     * (space_edit_occurrence), and the atom it displaced. */
    SpaceReplaceResult result;
    CettaIndex position;
    AtomId held, written;
    SpaceMake make;
    Atom *displaced;
} TfEdit;

typedef struct {
    TfEdit *items;
    size_t len;
} TfEdits;

static TfStatus tf_edit_refused(TfFire *f, const char *why) {
    Arena *a = f->answer_arena;
    Atom *reason[2] = {atom_symbol(a, "PartEditRefused"), atom_symbol(a, why)};
    Atom *expr = reason[0] && reason[1] ? atom_expr(a, reason, 2u) : NULL;
    f->error = expr ? atom_error(a, f->template_atom, expr) : NULL;
    return TF_ERROR;
}

/* PATH, a list of positions, as the ports term_parts.h reads, in A. */
static bool tf_part_ports(Arena *a, const Atom *path, CettaPartPath *out) {
    CettaExprLen len = path->expr.len;
    CettaExprIndex *ports = len ? arena_alloc(a, sizeof(*ports) * len) : NULL;
    if (len && !ports)
        return false;
    for (CettaExprLen i = 0u; i < len; i++) {
        const Atom *position = path->expr.elems[i];
        if (position->kind != ATOM_GROUNDED || position->ground.gkind != GV_INT ||
            position->ground.ival < 1)
            return false;
        ports[i] = (CettaExprIndex)(position->ground.ival - 1);
    }
    *out = (CettaPartPath){ports, (size_t)len};
    return true;
}

/* EDIT's batch in its space's universe U: each part's ports and the id of
 * what fills it. */
static bool tf_edit_batch(Arena *a, TermUniverse *u, const TfEdit *edit,
                          CettaPartEdit **batch_out) {
    CettaPartEdit *batch = arena_alloc(a, sizeof(*batch) * edit->count);
    if (!batch)
        return false;
    for (size_t k = 0u; k < edit->count; k++) {
        batch[k].replacement = term_universe_store_atom_id(u, NULL, edit->made[k]);
        if (batch[k].replacement == CETTA_ATOM_ID_NONE ||
            !tf_part_ports(a, edit->paths[k], &batch[k].path))
            return false;
    }
    *batch_out = batch;
    return true;
}

/* The occurrence of TARGET that is, by position, the first of its own (not
 * read from a module it imports) to hold ATOM after SKIP others, and that
 * none of the EDITS before E wrote where it stands: its position and the id
 * it holds.  False where there is none. */
static bool tf_edit_occurrence(TfFire *f, Space *target, Atom *atom,
                               size_t skip, const TfEdits *edits, size_t e,
                               Space *space, CettaIndex *position_out,
                               AtomId *held_out) {
    SpaceMatchScan scan;
    if (!target || !target->native.universe ||
        space_match_scan_open(&scan, target, f->scratch, atom,
                              SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
            SPACE_MATCH_CURSOR_READY)
        return false;
    CettaIndex own = space_imported_length(target);
    bool found = false;
    SpaceMatchScanOccurrence occurrence;
    while (!found &&
           space_match_scan_next_occurrence(&scan, &occurrence) == SPACE_MATCH_SCAN_OCCURRENCE) {
        if (occurrence.index < own)
            continue;
        Atom *stored = space_match_scan_occurrence_stored(&scan, occurrence);
        if (!stored || !(tf_exact_occurrences(f) ? atom_eq(stored, atom)
                                                 : atom_alpha_eq(stored, atom)))
            continue;
        bool written = false;
        for (size_t d = 0u; !written && edits && d < e; d++)
            written = edits->items[d].space == space &&
                edits->items[d].result != SPACE_REPLACE_MOVED &&
                edits->items[d].position == occurrence.index;
        if (written || skip-- > 0u)
            continue;
        *position_out = occurrence.index;
        *held_out = occurrence.id != CETTA_ATOM_ID_NONE ? occurrence.id
            : space_get_atom_id_at64(target, occurrence.index);
        found = true;
    }
    space_match_scan_release(&scan);
    return found;
}

/* Only concurrent publication needs to assemble a guard set. Capture
 * every dependency before validation, including a region with no rows
 * and a destination which is not an input. Acquire the guards in key
 * order after the last callback, validate the versions under the guards
 * and hold them across both consumption and publication. */
typedef struct {
    const Space **spaces;
    CettaGuardMode *modes;
    SpaceReadToken *views;
    size_t count;
    bool unnoted;
    Space *destination;
} TfPublication;

/* Admission may wait on another writer. Only release the guards this firing
 * acquired itself, and restore them on every return, even after a refusal.
 * A name hold remains in force across the callback. */
typedef struct {
    TfSection *step;
    bool world;
} TfAdmission;

static TfAdmission tf_admission_begin(TfFire *f, const TfPublication *cut) {
    TfSection *step = f->selection;
    if (!cut || !step || !step->section.spaces ||
        !cetta_guard_section_alone(&step->section))
        return (TfAdmission){0};
    TfAdmission saved = {step, step->section.world};
    cetta_guard_section_end(&step->section);
    return saved;
}

static void tf_admission_end(TfAdmission *pause) {
    TfSection *step = pause->step;
    if (!step) return;
    CETTA_LOOK_COVER(taking);
    if (pause->world) cetta_world_section_enter(&step->section);
    space_guard_section_enter_spaces(&step->section, step->guards.spaces,
                                    step->guards.modes, step->guards.len);
    pause->step = NULL;
}

static bool tf_admission_current(TfFire *f, const TfFootprint *fp,
                                 const TfPublication *cut) {
    /* A callback can change the name without changing the old space. */
    if (!f->host->hold_names) {
        if (f->destination &&
            !tf_name_stands(f->host, f->destination->space_ref, cut->destination))
            return false;
        for (size_t p = 0u; p <= fp->firing_len; ++p) {
            const TfEntries *part = p ? &fp->firings[p-1].entries : fp->kernel;
            for (size_t i = 0u; i < part->len; ++i) {
                const TfEntry *e = &part->items[i];
                if (!tf_is_read(e) && e->access != TF_LET && e->access != TF_CALL &&
                    e->space_ref && !tf_name_stands(f->host, e->space_ref, e->space))
                    return false;
            }
        }
    }
    for (size_t i = 0; i < cut->count; ++i)
        if (!space_read_token_unmoved(cut->views[i], cut->spaces[i]))
            return false;
    return true;
}

static TfStatus tf_admission_changed(TfFire *f) {
    f->error = atom_error(f->answer_arena, f->template_atom,
                          atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
    return TF_ERROR;
}

/* The firing's edits, their versions built and every write they make
 * admitted, with TAKEN, the copies of its take groups G, as the takes the
 * makes are foreseen after.  FIRED holds its instances. */
static TfStatus tf_edits_prepare(TfFire *f, const TfFootprint *fp,
                                 const TfGroups *g, Atom **taken, Atom *fired,
                                 TfEdits *out, const TfPublication *cut) {
    *out = (TfEdits){NULL, 0u};
    Arena *a = f->answer_arena;
    size_t n = 0u;
    for (size_t part = 0u; part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; i < entries->len; i++)
            n += entries->items[i].access == TF_EDIT ? 1u : 0u;
    }
    if (n == 0u)
        return TF_CONTINUE;
    /* The atoms the firing makes fill the parts it takes, and go nowhere
     * else. */
    if (f->destination) {
        f->error = atom_error(a, f->template_atom,
                              atom_symbol(a, "PartTakeIntoDestination"));
        return TF_ERROR;
    }
    bool split = tf_is_comma(f->template_atom);
    size_t made_count = 0u;
    for (CettaExprLen r = 0u; r < fired->expr.len; r++) {
        Atom *instance = fired->expr.elems[r];
        if (split && (instance->kind != ATOM_EXPR || instance->expr.len == 0u))
            return TF_ERROR;
        made_count += tf_make_count(instance, split);
    }
    if (made_count != n) {
        Atom *counts[3] = {atom_symbol(a, "PartTakesMakes"),
                           atom_int(a, (int64_t)n), atom_int(a, (int64_t)made_count)};
        Atom *reason = counts[0] && counts[1] && counts[2] ? atom_expr(a, counts, 3u) : NULL;
        f->error = reason ? atom_error(a, f->template_atom, reason) : NULL;
        return TF_ERROR;
    }
    const TfEntry **parts = arena_alloc(a, sizeof(*parts) * n);
    Atom **made = arena_alloc(a, sizeof(*made) * n);
    size_t *edit_of = arena_alloc(a, sizeof(*edit_of) * n);
    TfEdit *edits = arena_alloc(a, sizeof(*edits) * n);
    if (!parts || !made || !edit_of || !edits)
        return f->effects ? TF_ERROR : TF_FAIL;
    size_t k = 0u;
    for (size_t part = 0u; part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; i < entries->len; i++)
            if (entries->items[i].access == TF_EDIT)
                parts[k++] = &entries->items[i];
    }
    k = 0u;
    for (CettaExprLen r = 0u; r < fired->expr.len; r++)
        for (size_t m = 0u; m < tf_make_count(fired->expr.elems[r], split); m++)
            made[k++] = tf_make_part(fired->expr.elems[r], split, m);
    /* Each part joins the first edit of its atom, in its space, whose parts
     * are all apart from it. */
    bool exact = tf_exact_occurrences(f);
    size_t len = 0u;
    for (size_t i = 0u; i < n; i++) {
        size_t joined = len;
        for (size_t e = 0u; e < len && joined == len; e++) {
            bool same = edits[e].space == parts[i]->space &&
                (exact ? atom_eq(edits[e].atom, parts[i]->atom)
                       : atom_alpha_eq(edits[e].space_ref, parts[i]->space_ref) &&
                         atom_alpha_eq(edits[e].atom, parts[i]->atom));
            bool apart = same;
            for (size_t j = 0u; apart && j < edits[e].count; j++)
                apart = tf_paths_apart(edits[e].paths[j], parts[i]->path);
            if (apart)
                joined = e;
        }
        if (joined == len) {
            edits[len] = (TfEdit){.space = parts[i]->space,
                .space_ref = parts[i]->space_ref, .atom = parts[i]->atom,
                .paths = arena_alloc(a, sizeof(Atom *) * n),
                .made = arena_alloc(a, sizeof(Atom *) * n)};
            if (!edits[len].paths || !edits[len].made)
                return f->effects ? TF_ERROR : TF_FAIL;
            len++;
        }
        edit_of[i] = joined;
        TfEdit *edit = &edits[joined];
        edit->paths[edit->count] = parts[i]->path;
        edit->made[edit->count++] = made[i];
    }
    /* Each version, built in its space's universe as its write builds it. */
    for (size_t e = 0u; e < len; e++) {
        TfEdit *edit = &edits[e];
        Space *target = space_mutation_target(edit->space);
        TermUniverse *u = target ? target->native.universe : NULL;
        if (!u)
            return tf_edit_refused(f, "absent");
        term_universe_collection_inhibit_enter(u);
        AtomId atom = term_universe_store_atom_id(u, NULL, edit->atom);
        CettaPartEdit *batch = NULL;
        AtomId version = CETTA_ATOM_ID_NONE;
        CettaPartStatus status = atom == CETTA_ATOM_ID_NONE ||
                !tf_edit_batch(a, u, edit, &batch)
            ? CETTA_PART_STORAGE
            : cetta_part_edit_batch(u, atom, batch, edit->count, &version);
        edit->version = status == CETTA_PART_OK
            ? term_universe_copy_atom(u, a, version) : NULL;
        term_universe_collection_inhibit_leave(u);
        if (status != CETTA_PART_OK)
            return tf_edit_refused(f, cetta_part_status_name(status));
        if (!edit->version)
            return tf_edit_refused(f, "storage");
    }
    TfAdmission pause __attribute__((cleanup(tf_admission_end))) = {0};
    if (cut && f->selection) {
        for (size_t e = 0u; e < len; ++e) {
            edits[e].atom = atom_deep_copy(a, edits[e].atom);
            if (!edits[e].atom) return TF_ERROR;
        }
        pause = tf_admission_begin(f, cut);
    }
    /* Every write admitted before the first: the take of each occurrence's
     * atom and the make of its version, then the versions made into each
     * space together, after the firing's takes.  What each write then does
     * with its version its write reports (tf_edits_write): the edits of one
     * space are written in turn, so a version can meet an atom an edit
     * before it has not yet replaced. */
    for (size_t e = 0u; e < len; e++) {
        Atom *refusal = f->host->admit_take
            ? f->host->admit_take(f->host->context, edits[e].space_ref, edits[e].atom) : NULL;
        if (!refusal && f->host->admit_add)
            refusal = f->host->admit_add(f->host->context, edits[e].space_ref,
                                         edits[e].version);
        if (refusal) {
            f->error = refusal;
            return TF_ERROR;
        }
    }
    for (size_t e = 0u; f->host->admit_makes && e < len; e++) {
        bool first = true;
        for (size_t d = 0u; first && d < e; d++)
            first = edits[d].space != edits[e].space;
        if (!first)
            continue;
        Atom **versions = arena_alloc(a, sizeof(*versions) * len);
        CettaTransformMake *effects = arena_alloc(a, sizeof(*effects) * len);
        CettaTransformTake *takes = arena_alloc(a, sizeof(*takes) * (g->len + len + 1u));
        if (!versions || !effects || !takes)
            return f->effects ? TF_ERROR : TF_FAIL;
        size_t count = 0u, take_count = 0u;
        for (size_t i = 0u; i < g->len; i++)
            if (g->groups[i].entry->access == TF_TAKE)
                takes[take_count++] = (CettaTransformTake){
                    g->groups[i].entry->space, taken[i], g->groups[i].count};
        for (size_t d = e; d < len; d++) {
            if (edits[d].space != edits[e].space)
                continue;
            takes[take_count++] = (CettaTransformTake){edits[d].space, edits[d].atom, 1u};
            effects[count] = (CettaTransformMake){CETTA_TRANSFORM_MAKE_ADDS, NULL};
            versions[count++] = edits[d].version;
        }
        Atom *refusal = f->host->admit_makes(f->host->context, edits[e].space_ref,
                                             versions, count, takes, take_count,
                                             effects);
        if (refusal) {
            f->error = refusal;
            return TF_ERROR;
        }
    }
    tf_admission_end(&pause);
    if (cut && f->selection && !tf_admission_current(f, fp, cut))
        return tf_admission_changed(f);
    /* And each has an occurrence of its own space to be written in: an
     * occurrence read from a module the space imports is not its own. */
    for (size_t e = 0u; e < len; e++) {
        size_t before = 0u;
        for (size_t d = 0u; d < e; d++)
            before += edits[d].space == edits[e].space &&
                atom_alpha_eq(edits[d].atom, edits[e].atom) ? 1u : 0u;
        CettaIndex position = 0u;
        AtomId held = CETTA_ATOM_ID_NONE;
        if (!tf_edit_occurrence(f, space_mutation_target(edits[e].space),
                                edits[e].atom, before, NULL, 0u, edits[e].space,
                                &position, &held))
            return tf_edit_refused(f, "absent");
    }
    *out = (TfEdits){edits, len};
    return TF_CONTINUE;
}

/* The DONE edits made undone, newest first, by what each write did: an
 * occurrence edited where it stands holds its atom again there, however
 * the space then stores it (a set that holds the atom again keeps that
 * copy, and the occurrence only leaves).  Otherwise, the occurrence moved
 * by its write or no longer found where it stood, the version leaves,
 * unless the write added nothing; the atom it displaced (a map's replace)
 * comes back in its place, which takes the version's; and the occurrence's
 * atom comes back.  What a space refuses is noted, as the firing's other
 * undoes note it (tf_undo_incomplete); ROOM is the room both lists need,
 * those undoes included. */
static void tf_edits_undo(TfFire *f, TfEdits *edits, size_t done,
                          size_t room, TfUndone *lost, TfUndone *left) {
    const CettaTransformHost *host = f->host;
    for (size_t e = done; e-- > 0u;) {
        TfEdit *edit = &edits->items[e];
        if (edit->result == SPACE_REPLACE_UNCHANGED)
            continue;
        if (edit->result == SPACE_REPLACE_IN_PLACE) {
            SpaceReplaceResult restored = space_replace_occurrence(
                space_mutation_target(edit->space), edit->position,
                edit->written, edit->held);
            if (restored == SPACE_REPLACE_IN_PLACE ||
                restored == SPACE_REPLACE_MOVED ||
                restored == SPACE_REPLACE_UNCHANGED)
                continue;
        }
        bool moved = edit->result == SPACE_REPLACE_MOVED;
        if (moved && edit->make.effect == SPACE_MAKE_DISPLACES) {
            if (host->add_atom(host->context, edit->space_ref, edit->displaced)) {
                tf_undone_note(f, lost, room, edit->space_ref, edit->displaced, 1u);
                tf_undone_note(f, left, room, edit->space_ref, edit->version, 1u);
            }
        } else if (!moved || edit->make.effect != SPACE_MAKE_HOLDS) {
            Atom *error = host->dialect == CETTA_TRANSFORM_DIALECT_HE || !host->take_atom
                ? host->remove_atom(host->context, edit->space_ref, edit->version)
                : host->take_atom(host->context, edit->space_ref, edit->version, 1u);
            if (error)
                tf_undone_note(f, left, room, edit->space_ref, edit->version, 1u);
        }
        if (host->add_atom(host->context, edit->space_ref, edit->atom))
            tf_undone_note(f, lost, room, edit->space_ref, edit->atom, 1u);
    }
}

/* The edits written, after the firing's takes: each occurrence is the
 * first, by position, that holds its atom and that no edit before it wrote,
 * and is edited where it stands (space_edit_occurrence).  One the space
 * refuses undoes the edits before it and puts back what the takes took, G
 * and TAKEN; the firing then answers the refusal. */
static TfStatus tf_edits_write(TfFire *f, const TfGroups *g, Atom **taken,
                               TfEdits *edits) {
    for (size_t e = 0u; e < edits->len; e++) {
        TfEdit *edit = &edits->items[e];
        Space *target = space_mutation_target(edit->space);
        TermUniverse *u = target ? target->native.universe : NULL;
        const char *why = "absent";
        bool found = u && tf_edit_occurrence(f, target, edit->atom, 0u, edits, e,
                                             edit->space, &edit->position,
                                             &edit->held);
        edit->result = SPACE_REPLACE_ERROR;
        if (found) {
            term_universe_collection_inhibit_enter(u);
            CettaPartEdit *batch = NULL;
            CettaPartStatus part = CETTA_PART_STORAGE;
            if (tf_edit_batch(f->scratch, u, edit, &batch))
                edit->result = space_edit_occurrence(target, edit->position,
                    edit->held, batch, edit->count, &part, &edit->written,
                    &edit->make);
            /* The atom the version displaced, read before anything can
             * collect it; without room for it, the undo removes the
             * version, as where the write added it. */
            edit->displaced = NULL;
            if (edit->result == SPACE_REPLACE_MOVED &&
                edit->make.effect == SPACE_MAKE_DISPLACES &&
                !(edit->displaced = term_universe_copy_atom(
                      u, f->scratch, edit->make.displaced)))
                edit->make = (SpaceMake){SPACE_MAKE_ADDS, CETTA_ATOM_ID_NONE};
            term_universe_collection_inhibit_leave(u);
            why = part != CETTA_PART_OK ? cetta_part_status_name(part)
                : edit->result == SPACE_REPLACE_ABSENT ? "absent"
                : edit->result == SPACE_REPLACE_STALE ? "stale" : "refused";
        }

        if (edit->result == SPACE_REPLACE_IN_PLACE ||
            edit->result == SPACE_REPLACE_MOVED ||
            edit->result == SPACE_REPLACE_UNCHANGED)
            continue;
        /* Refused: everything the commit did is undone. */
        TfUndone lost = {0}, left = {0};
        tf_edits_undo(f, edits, e, 2u * edits->len + g->len, &lost, &left);
        size_t last = g->len ? g->len - 1u : 0u;
        if (g->len)
            tf_restore_taken(f, g, taken, last,
                             g->groups[last].entry->access == TF_TAKE
                                 ? g->groups[last].count : 0u, &lost);
        TfStatus status = tf_edit_refused(f, why);
        if (lost.len || left.len)
            f->error = tf_undo_incomplete(f, f->error, &lost, &left);
        return status;
    }
    return TF_CONTINUE;
}

/* Tell an enclosing observer what the firing about to be made rests on beside
 * what is on its path already: of each stored atom it met as many copies as it
 * needs, its own takes among them.  Others may remove the copies beyond those.
 * What an extension met is all on the path (tf_search). */
static void tf_report_firing(TfFire *f, const TfFootprint *fp, TfGroups *g) {
    CettaReadLog *log = f->host->reads;
    if (!log || !f->host->observe_query) return;
    for (size_t i = 0u; i < fp->kernel->len; ++i) {
        const TfEntry *e = &fp->kernel->items[i];
        if (!e->space || tf_condition_kind(e->access)) continue;
        const TfGroup *take = g->len ? tf_take_of(g, e) : NULL;
        if (take && take->entry != e) continue; /* told with the first */
        size_t needed = take ? tf_copies_needed(take) : 1u, stored = 0u;
        /* A copy it reads has to stay when it has taken its own.  How many
         * more there are is of no use past some. */
        bool stays = !take || take->reads > 0u;
        AtomId id = CETTA_ATOM_ID_NONE;
        bool counted = tf_each_copy(f, e->space, e->atom, stays ? needed + 64u : 1u,
                                    &stored, &id) == TF_CONTINUE &&
            id != CETTA_ATOM_ID_NONE && stored >= (stays ? needed : 1u);
        CettaReadPath asked = log->path;
        f->host->observe_query(e->space, NULL, f->host->logic ? NULL : e->atom);
        if (counted)
            cetta_read_log_choose_copies(log, asked, id,
                stays ? (uint32_t)(stored - needed) : 0u, (uint32_t)needed);
    }
}

static bool tf_prepare_publication(TfFire *f, const TfFootprint *fp, TfPublication *cut) {
    size_t capacity = tf_footprint_len(fp);
    /* A step can also guard an indirect write target, the program or
     * an earlier observation. Save those reads across admission too. */
    TfHold *held = f->selection && f->selection->section.spaces
        ? &f->selection->guards : NULL;
    if (held && held->len > SIZE_MAX - capacity) return false;
    if (held) capacity += held->len;
    if (!f->publication || capacity >= SIZE_MAX / sizeof(*cut->views)) return false;
    ++capacity;
    cut->spaces = arena_alloc(f->scratch, capacity * sizeof(*cut->spaces));
    cut->modes = arena_alloc(f->scratch, capacity * sizeof(*cut->modes));
    cut->views = arena_alloc(f->scratch, capacity * sizeof(*cut->views));
    if (!cut->spaces || !cut->modes || !cut->views) return false;
    if (f->destination) {
        Space *target = NULL;
        if (!f->host->resolve_space(f->host->context, f->destination->space_ref, &target)) return false;
        cut->destination = target;
        if (target) {
            cut->spaces[cut->count] = target;
            cut->modes[cut->count++] = CETTA_GUARD_WRITE;
        }
    }
    for (size_t p = 0; p <= fp->firing_len; ++p) {
        const TfEntries *part = p ? &fp->firings[p-1].entries : fp->kernel;
        for (size_t i = 0; i < part->len; ++i) {
            const TfEntry *e = &part->items[i];
            if (!e->space) {
                if (e->access != TF_LET && e->access != TF_CALL)
                    cut->unnoted = true;
                continue;
            }
            cut->spaces[cut->count] = e->space;
            cut->modes[cut->count++] = e->access == TF_TAKE || e->access == TF_EDIT
                ? CETTA_GUARD_WRITE : space_observation_mode(e->space);
        }
    }
    for (size_t i = 0; held && i < held->len; ++i) {
        cut->spaces[cut->count] = held->spaces[i];
        cut->modes[cut->count++] = held->modes[i];
    }
    for (size_t i = 0; i < cut->count; ++i)
        cut->views[i] = space_read_token(cut->spaces[i]);
    return true;
}

/* tf:apply-takes: each distinct taken atom, in footprint order.  The PeTTa
 * library takes the copies the firing takes, stored atoms that are the taken
 * atom, and no atom it only unifies with (the host's take_atom, or the first
 * take's selection that tf_valid prepared); the HE library removes the copies
 * it takes, one by one.
 *
 * The takes commit together or not at all, as the step's commit does
 * (MeTTaCalculus.OccurrenceCommits.Commits, fire):
 *  - Every take group, with every read, was validated against the current
 *    store with nothing run since (tf_valid just before, or a retained
 *    decision tf_ready_current finds current), and every allocation the
 *    publication needs is made before the first removal.
 *  - A prepared selection is complete before any removal and only publishes
 *    here; one that found too few copies failed validation and was discarded
 *    with its groups, so nothing left the store.
 *  - Before the first removal, the host checks all additions and takes.
 *    Its admit_take can already refuse a sealed head, a static atom or a
 *    name the space cannot spell. The store then holds the same
 *    occurrences in the same positions, so a later read or `once` chooses as
 *    it chose before the refused firing.
 *  - Validation, admission and the removals read one version of the store:
 *    the revision of each space the firing reads or takes from is noted as
 *    the commit begins and checked at the first removal, so an admission
 *    cannot change the store between the two unnoticed.
 *  - A removal the host refuses or fails after its admission (an allocation,
 *    a store that cannot be made ready, a host without an admission) adds
 *    back the copies the commit took before it, in the order they left, and
 *    the firing answers the error: the store holds the same atoms, the
 *    restored copies after the atoms that stayed.  Their positions are not
 *    restored.
 *  - The host may allow removal and forbid reinsertion. A write may
 *    also fail while restoring a copy. The firing reports losses as
 *    (Error TEMPLATE
 *    (TransformUndoIncomplete CAUSE (lost (SPACE ATOM COPIES) ...) (left
 *    ...))), CAUSE the error it met, and each lost atom named with its
 *    space and its copies (tf_undo_incomplete).
 *  - An enclosing observer is told what it rests on before it removes
 *    anything (tf_report_firing). */
static TfStatus tf_commit(TfFire *f, const TfFootprint *fp, TfGroups *g,
                          bool publications_owned, const TfPublication *prepared) {
    /* Multiplicity groups omit conditions and can be empty for a
     * read-only premise. Publication depends on every visited space. */
    bool grouped = g->len != 0u && !f->conditions_kept;
    size_t capacity = prepared ? 0u : grouped ? g->len :
        (f->conditions_kept || f->destination ||
         (f->host->logic && f->host->logic->selected_occurrence) ||
         (f->host->spend && !f->host->spend_poll_only))
            ? tf_footprint_len(fp) : 0u;
    if (capacity >= SIZE_MAX / sizeof(SpaceReadToken))
        return f->effects ? TF_ERROR : TF_FAIL;
    if (!prepared && f->destination) ++capacity;
    SpaceReadToken noted_inline[8];
    SpaceReadToken *noted = capacity <= sizeof(noted_inline) / sizeof(noted_inline[0])
        ? noted_inline
        : arena_alloc(f->answer_arena, sizeof(*noted) * capacity);
    if (!noted)
        return f->effects ? TF_ERROR : TF_FAIL;
    size_t used = 0u;
    /* A state's image and an empty location have no token to note. */
    bool unnoted = prepared && prepared->unnoted;
    if (!prepared && grouped) {
        for (size_t i = 0u; i < g->len; i++)
            if (g->groups[i].entry->space)
                noted[used++] = space_read_token(g->groups[i].entry->space);
    } else if (capacity) {
        for (size_t part = 0u; part <= fp->firing_len; part++) {
            const TfEntries *entries = part == 0u ? fp->kernel
                : &fp->firings[part - 1u].entries;
            for (size_t i = 0u; i < entries->len; i++) {
                if (entries->items[i].space)
                    noted[used++] = space_read_token(entries->items[i].space);
                else if (entries->items[i].access != TF_LET && entries->items[i].access != TF_CALL)
                    unnoted = true;
            }
        }
    }
    /* A callback can change the destination even on a single thread.
     * Its admission might have observed a held or displaced atom there.
     * A name with no space yet still uses the ordinary write contract. */
    if (!prepared && f->destination) {
        Space *target = NULL;
        if (f->host->resolve_space(f->host->context, f->destination->space_ref, &target) && target)
            noted[used++] = space_read_token(target);
    }
    if (!tf_spend(f))
        return TF_INTERRUPTED;
    Atom *basis = fp->extension_basis;
    if (!basis && f->plan.has_all && f->host->extension_basis_out) {
        basis = bindings_capture_value(f->answer_arena, bindings_builder_bindings(&f->builder));
        if (!basis) return TF_ERROR;
    }
    f->committing = true;
    tf_report_firing(f, fp, g);
    Atom **instances = arena_alloc(f->answer_arena,
                                   sizeof(Atom *) * (fp->firing_len ? fp->firing_len : 1u));
    if (!instances)
        return f->effects ? TF_ERROR : TF_FAIL;
    /* Copy the publication roots together before any removal can release
     * their sources. One episode retains sharing between instances and takes;
     * retained publications already belong to the answer arena. */
    Atom **taken = g->len ? arena_alloc(f->answer_arena, sizeof(Atom *) * g->len) : NULL;
    if (g->len && !taken)
        return f->effects ? TF_ERROR : TF_FAIL;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(f->answer_arena);
    if (!copy)
        return f->effects ? TF_ERROR : TF_FAIL;
    bool copied = true;
    for (size_t r = 0u; copied && r < fp->firing_len; r++) {
        Atom *instance = publications_owned ? fp->firings[r].instance
            : atom_deep_copy_session_copy(copy, fp->firings[r].instance);
        /* PeTTa collects each extension separately. Keep repeated variables
         * aliased inside the instance, but freshen them apart across matches. */
        if (instance && f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA &&
            atom_has_vars(instance))
            instance = rename_vars_except(f->answer_arena, instance, atom_unit(f->answer_arena));
        instances[r] = instance;
        copied = instance != NULL;
    }
    for (size_t i = 0u; copied && i < g->len; i++) {
        if (g->groups[i].entry->access != TF_TAKE)
            continue;
        taken[i] = atom_deep_copy_session_copy(copy, g->groups[i].entry->atom);
        copied = taken[i] != NULL;
    }
    atom_deep_copy_session_free(copy);
    if (!copied)
        return f->effects ? TF_ERROR : TF_FAIL;
    Atom *fired = atom_expr(f->answer_arena, instances, (CettaExprLen)fp->firing_len);
    if (!fired) return f->effects ? TF_ERROR : TF_FAIL;
    Atom *tag = fired ? atom_symbol(f->answer_arena, "tf:fired") : NULL;
    Atom *parts[2] = {tag, fired};
    Atom *answer = tag ? atom_expr(f->answer_arena, parts, 2u) : NULL;
    if (!answer)
        return TF_ERROR;
    /* The takes of parts: the occurrences they are in, their versions built
     * and every write they make admitted before anything is written. */
    TfEdits edits = {NULL, 0u};
    TfStatus edits_prepared = f->plan.has_parts
        ? tf_edits_prepare(f, fp, g, taken, fired, &edits, prepared) : TF_CONTINUE;
    if (edits_prepared != TF_CONTINUE)
        return edits_prepared;
    TfAdmission pause __attribute__((cleanup(tf_admission_end))) = {0};
    if (f->selection && prepared && ((f->destination && (f->host->admit_add || f->host->admit_makes)) ||
                     (g->len && f->host->admit_take)))
        pause = tf_admission_begin(f, prepared);
    /* An into firing needs its final count even if the host stops after the
     * very first answer. Prepare it with the other publication roots before
     * taking or making any atoms: tf:split, the atoms it makes (a comma
     * template's parts, by the template's own syntax), and their count. */
    if (f->destination) {
        uint64_t count = fired->expr.len;
        if (f->destination->split) {
            count = 0u;
            for (CettaExprLen r = 0u; r < fired->expr.len; r++) {
                Atom *instance = fired->expr.elems[r];
                if (instance->kind != ATOM_EXPR || instance->expr.len == 0u ||
                    instance->expr.len - 1u > (uint64_t)INT64_MAX - count)
                    return TF_ERROR;
                count += instance->expr.len - 1u;
            }
        }
        if (count > (uint64_t)INT64_MAX)
            return TF_ERROR;
        f->destination->count = atom_int(f->answer_arena, (int64_t)count);
        if (!f->destination->count)
            return f->effects ? TF_ERROR : TF_FAIL;
        /* The makes commit with the takes: each is admitted before anything
         * is taken, so a make the destination refuses (a sealed head, a name
         * an import gave) leaves the store as it was, and the firing answers
         * that refusal as add-atom answers it. */
        bool split = f->destination->split;
        for (CettaExprLen r = 0u; f->host->admit_add && r < fired->expr.len; r++) {
            Atom *instance = fired->expr.elems[r];
            for (size_t k = 0u; k < tf_make_count(instance, split); k++) {
                Atom *refusal = f->host->admit_add(
                    f->host->context, f->destination->space_ref,
                    tf_make_part(instance, split, k));
                if (refusal) {
                    f->error = refusal;
                    return TF_ERROR;
                }
            }
        }
        /* And together, for what the destination will hold as each is made:
         * a map refuses a key another atom then holds, the atoms the firing
         * takes from it gone and the atoms it makes before come. */
        if (f->host->admit_makes) {
            size_t made_count = 0u, take_count = 0u;
            for (CettaExprLen r = 0u; r < fired->expr.len; r++)
                made_count += tf_make_count(fired->expr.elems[r], split);
            Atom **made = arena_alloc(f->answer_arena,
                                      sizeof(*made) * (made_count ? made_count : 1u));
            CettaTransformTake *takes = arena_alloc(
                f->answer_arena, sizeof(*takes) * (g->len ? g->len : 1u));
            CettaTransformMake *effects = arena_alloc(
                f->answer_arena, sizeof(*effects) * (made_count ? made_count : 1u));
            if (!made || !takes || !effects)
                return f->effects ? TF_ERROR : TF_FAIL;
            for (size_t i = 0u; i < made_count; i++)
                effects[i] = (CettaTransformMake){CETTA_TRANSFORM_MAKE_ADDS, NULL};
            made_count = 0u;
            for (CettaExprLen r = 0u; r < fired->expr.len; r++) {
                Atom *instance = fired->expr.elems[r];
                for (size_t k = 0u; k < tf_make_count(instance, split); k++)
                    made[made_count++] = tf_make_part(instance, split, k);
            }
            for (size_t i = 0u; i < g->len; i++)
                if (g->groups[i].entry->access == TF_TAKE)
                    takes[take_count++] = (CettaTransformTake){
                        g->groups[i].entry->space, taken[i], g->groups[i].count};
            Atom *refusal = f->host->admit_makes(
                f->host->context, f->destination->space_ref, made, made_count,
                takes, take_count, effects);
            if (refusal) {
                f->error = refusal;
                return TF_ERROR;
            }
            f->destination->effects = effects;
            f->destination->effect_count = made_count;
        }
    }
    /* Check every take before the first removal. A refusal leaves the
     * store unchanged and returns the same error as remove-atom. */
    for (size_t i = 0u; f->host->admit_take && i < g->len; i++) {
        const TfGroup *take = &g->groups[i];
        if (take->entry->access != TF_TAKE)
            continue;
        Atom *refusal = f->host->admit_take(
            f->host->context, take->entry->space_ref, taken[i]);
        if (refusal) {
            f->error = refusal;
            return TF_ERROR;
        }
    }
    tf_admission_end(&pause);
    if (f->selection && prepared && f->host->logic && f->host->logic->selected_occurrence &&
        !tf_admission_current(f, fp, prepared)) return tf_admission_changed(f);
    if (!tf_note_selected(f, fp)) return TF_ERROR;
    /* Nothing since the validation may have written a space the firing
     * reads or takes from: an admission that did (code run to find a space,
     * say) leaves a store the firing was not validated on, and the firing
     * answers that instead of removing from it. */
    if (prepared && prepared->count) {
        CETTA_LOOK_COVER(publishing);  /* the reads were reported at selection */
        space_guard_section_enter_spaces(f->publication, prepared->spaces,
                                         prepared->modes, prepared->count);
        if (!f->selection) {
            noted = prepared->views;
            used = prepared->count;
        }
    }
    if (f->selection && prepared && !tf_admission_current(f, fp, prepared))
        return tf_admission_changed(f);
    for (size_t i = 0u; i < used; i++) {
        if (!space_read_token_unmoved(noted[i], noted[i].space)) {
            f->error = atom_error(
                f->answer_arena, f->template_atom,
                atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
            return TF_ERROR;
        }
    }
    f->effects = true;
    /* Admission and metering can call back into the host. A change of
     * knowledge or access policy here cancels this attempt before writes. */
    bool valid = true;
    if (f->conditions_kept && unnoted) {
        TfStatus status = tf_conditions_hold(f, fp, &valid);
        if (status != TF_CONTINUE) return status;
    }
    if (!valid || !tf_knowledge_current(&f->knowledge)) {
        f->error = atom_error(f->answer_arena, f->template_atom,
            atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
        return TF_ERROR;
    }
    /* The firing is valid and admitted; what follows writes. */
    bool writes = edits.len || f->destination;
    for (size_t i = 0u; !writes && i < g->len; i++)
        writes = g->groups[i].entry->access == TF_TAKE;
    if (writes && f->host->may_write && !f->host->may_write())
        return TF_INTERRUPTED;
    if (f->reader) {
        cetta_transform_candidate_cursor_close(*f->reader);
        *f->reader = NULL;
    }
    bool selected = false;
    if (g->len && !edits.len && !f->destination && f->host->logic &&
        f->host->logic->take_selected) {
        size_t count = 0;
        for (size_t i = 0; i < g->len; ++i)
            if (g->groups[i].entry->access == TF_TAKE) count += g->groups[i].count;
        if (count > SIZE_MAX / sizeof(CettaTransformSelection)) return TF_ERROR;
        CettaTransformSelection *batch = count ?
            arena_alloc(f->answer_arena, count * sizeof *batch) : NULL;
        if (count && !batch) return TF_ERROR;
        size_t n = 0;
        for (size_t part = 0; count && part <= fp->firing_len; ++part) {
            const TfEntries *entries = part ? &fp->firings[part - 1].entries : fp->kernel;
            for (size_t j = 0; j < entries->len; ++j) {
                const TfEntry *e = &entries->items[j];
                if (e->access == TF_TAKE && e->slot) {
                    if (n == count) return TF_ERROR;
                    batch[n++] = (CettaTransformSelection){e->space, e->slot - 1u, e->atom};
                }
            }
        }
        /* Aggregate selectors can denote copies without identifying slots.
         * Use the ordinary multiplicity law for such a footprint. */
        if (n == count && n) {
            Atom *failure = f->host->logic->take_selected(f->host->context, batch, n);
            if (failure) { f->error = failure; return TF_ERROR; }
            selected = true;
        }
    }
    for (size_t i = 0u; !selected && i < g->len; i++) {
        TfGroup *take = &g->groups[i];
        if (take->entry->access != TF_TAKE || tf_group_own(f, g, i))
            continue;
        Atom *space_ref = take->entry->space_ref;
        Atom *error = NULL;
        size_t done = 0u; /* copies of this group removed one by one */
        bool refused = false;
        if (f->host->dialect == CETTA_TRANSFORM_DIALECT_HE) {
            /* The matcher supplied these occurrences. Even if the
             * pattern opened a variable, consume the chosen copy,
             * retaining the exact count needed for rollback. */
            while (done < take->count) {
                error = f->host->take_atom
                    ? f->host->take_atom(f->host->context, space_ref, taken[i], 1u)
                    : f->host->remove_atom(f->host->context, space_ref, taken[i]);
                if (error) break;
                done++;
            }
        } else if (take->prepared) {
            void *prepared = take->prepared;
            take->prepared = NULL; /* commit consumes it, including on error */
            error = f->host->commit_take(f->host->context, prepared);
        } else if (f->host->take_atom) {
            error = f->host->take_atom(f->host->context, space_ref,
                                       taken[i], take->count);
        } else {
            refused = true; /* a host whose programs take supplies take_atom */
        }
        if (error || refused) {
            TfUndone lost = {0};
            tf_restore_taken(f, g, taken, i, done, &lost);
            if (lost.len)
                f->error = tf_undo_incomplete(f, error, &lost, NULL);
            else if (error)
                f->error = error;
            return TF_ERROR;
        }
    }
    /* Then each occurrence whose parts the firing takes, edited where it
     * stands. */
    TfStatus edited = edits.len ? tf_edits_write(f, g, taken, &edits) : TF_CONTINUE;
    if (edited != TF_CONTINUE)
        return edited;
    /* The rule that fires leaves last, so one whose takes are refused has not
     * left its place. */
    if (g->len && g->groups[0].entry->access == TF_TAKE && tf_group_own(f, g, 0u))
        space_take_row(g->groups[0].entry->space, f->plan.rule->row);
    /* What was taken, should a make still fail after the takes (tf_unmake). */
    if (f->destination && g->len) {
        TfDestination *d = f->destination;
        size_t groups = 0u;
        for (size_t i = 0u; i < g->len; i++)
            groups += g->groups[i].entry->access == TF_TAKE ? 1u : 0u;
        d->taken = groups <= TF_TAKEN_INLINE ? d->taken_inline
            : arena_alloc(f->answer_arena, groups * sizeof(*d->taken));
        for (size_t i = 0u; d->taken && i < g->len; i++)
            if (g->groups[i].entry->access == TF_TAKE)
                d->taken[d->taken_len++] = (TfTaken){
                    g->groups[i].entry->space_ref, taken[i], g->groups[i].count};
    }
    f->answer = answer;
    f->extension_basis = basis;
    return TF_STOP;
}

/* A make the host refuses after admitting it, once the takes are done (an
 * allocation, a compiled plan; a refusal the destination decides is found
 * by the admission, before anything is taken): the firing commits nothing.
 * The MADE atoms it made leave the destination again, newest first, each
 * one copy that is that atom, save that a make that added nothing (the
 * destination held its atom already) is passed over and one that displaced
 * an atom puts that atom back in its place (a map's replace, which adding
 * it again restores); the copies it took are added back in the order they
 * left: the store holds the atoms it held, the restored copies after the
 * atoms that stayed.  A step the host refuses in turn cannot be forced: a
 * made atom the destination does not give up is noted in LEFT, a copy or a
 * displaced atom its space does not take back in LOST, and the firing's
 * error then names them (tf_undo_incomplete). */
static void tf_unmake(TfFire *f, Atom *fired, size_t made, TfUndone *lost,
                      TfUndone *left) {
    const CettaTransformHost *host = f->host;
    Atom *destination = f->destination->space_ref;
    bool split = f->destination->split;
    size_t unmade = 0u, restored = 0u, copies = 0u, at = 0u;
    for (CettaExprLen r = 0u; r < fired->expr.len; r++)
        at += tf_make_count(fired->expr.elems[r], split);
    for (CettaExprLen r = fired->expr.len; r-- > 0u;) {
        Atom *instance = fired->expr.elems[r];
        for (size_t k = tf_make_count(instance, split); k-- > 0u;) {
            if (--at >= made)
                continue;
            Atom *atom = tf_make_part(instance, split, k);
            const CettaTransformMake *effect = at < f->destination->effect_count
                ? &f->destination->effects[at] : NULL;
            if (effect && effect->effect == CETTA_TRANSFORM_MAKE_HOLDS) {
                unmade++;
                continue;
            }
            if (effect && effect->effect == CETTA_TRANSFORM_MAKE_DISPLACES) {
                if (host->add_atom(host->context, destination, effect->displaced)) {
                    tf_undone_note(f, left, made, destination, atom, 1u);
                    tf_undone_note(f, lost, made + f->destination->taken_len,
                                   destination, effect->displaced, 1u);
                } else {
                    unmade++;
                }
                continue;
            }
            Atom *error = host->dialect == CETTA_TRANSFORM_DIALECT_HE || !host->take_atom
                ? host->remove_atom(host->context, destination, atom)
                : host->take_atom(host->context, destination, atom, 1u);
            if (error)
                tf_undone_note(f, left, made, destination, atom, 1u);
            else
                unmade++;
        }
    }
    const TfDestination *d = f->destination;
    for (size_t i = 0u; i < d->taken_len; i++) {
        size_t back = 0u;
        for (size_t k = 0u; k < d->taken[i].copies; k++)
            back += host->add_atom(host->context, d->taken[i].space_ref,
                                   d->taken[i].atom) ? 0u : 1u;
        copies += d->taken[i].copies;
        restored += back;
        if (back < d->taken[i].copies)
            tf_undone_note(f, lost, made + d->taken_len, d->taken[i].space_ref,
                           d->taken[i].atom, d->taken[i].copies - back);
    }
    if (transform_trace())
        fprintf(stderr, "[transform] make refused: %zu of %zu made atoms removed, "
                "%zu of %zu taken copies restored\n", unmade, made, restored, copies);
}

/* A decision backend can charge work but cannot publish its candidate. */
static bool tf_protocol_spend(void *context, uint64_t units) {
    TfFire *f = context;
    if (f->interrupted)
        return false;
    if (!f->committing && f->host->spend &&
        !f->host->spend(f->host->context, units)) {
        f->interrupted = true;
        return false;
    }
    return true;
}

static bool tf_protocol_current(const CettaTransformPort *ports, size_t count) {
    for (size_t i = 0u; i < count; i++)
        if (!(ports[i].answered && !ports[i].space) &&
            !space_read_token_unmoved(ports[i].view, ports[i].space))
            return false;
    return true;
}

/* Every successful selection, regardless of the carrier that found
 * it, crosses the same live read cut. All fallible admission, copying
 * and rollback remain in the host transaction. */
static TfStatus tf_publish_selection(TfFire *f, const TfFootprint *fp, TfGroups *groups,
                                     const CettaTransformPort *ports, size_t count) {
    TfStatus status = TF_CONTINUE;
    bool valid = false;
    TfPublication observed = {0};
    TfPublication *prepared = CETTA_COORDINATION_ACTIVE() ? &observed : NULL;
    if (prepared && !tf_prepare_publication(f, fp, prepared)) return TF_ERROR;
    bool current = tf_protocol_current(ports, count);
    if (current)
        status = tf_conditions_hold(f, fp, &valid);
    if (current && status == TF_CONTINUE && valid)
        status = tf_valid(f, groups, &valid);
    /* A failed check has no publication to lock. Preserve an earlier
     * error or interruption even if its callback also changed a view. */
    if (current && (status != TF_CONTINUE || !valid)) return status;
    if (!current || !tf_protocol_current(ports, count)) {
        f->error = atom_error(f->answer_arena, f->template_atom,
            atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
        return TF_ERROR;
    }
    status = tf_commit(f, fp, groups, false, prepared);
    if (status == TF_STOP)
        cetta_runtime_stats_inc(ports ? CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING
                                     : CETTA_RUNTIME_COUNTER_TRANSFORM_HOST_FIRING);
    return status;
}

/* A single search over positive ports. A proposal with a nonempty
 * guide has already made choices and is a different observation.
 * The search routine sees only the rule and live Space views, never
 * a proposed selection. In particular it must choose distinct takes. */
static bool tf_find_selection(TfFire *f, bool guided, TfStatus *out) {
    size_t count = f->plan.len;
    if (f->deferred || f->plan.rule || f->host->reads || f->host->observe_query ||
        !count || !cetta_transform_tcalc_terms() || !f->host->find_firing || f->host->logic ||
        f->host->spend || f->plan.has_all || f->plan.has_let ||
        (guided && f->plan.propose_len) || cetta_shared_transition_scope_active() ||
        CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC) ||
        (f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA &&
         petta_semantics_open_cons_built()))
        return false;
    for (size_t i = 0; i < count; ++i) {
        const TfConjunct *c = &f->plan.items[i];
        if ((c->kind != TF_READ && c->kind != TF_TAKE) ||
            c->part || c->joint || c->exact || c->guide || !c->space || space_match_scan_may_wait(c->space) ||
            (c->space_ref && atom_has_vars(c->space_ref)) ||
            (i && c->kind == TF_TAKE && f->plan.items[i - 1].kind == TF_READ))
            return false;
    }
    if (count > UINT32_MAX || count > SIZE_MAX / sizeof(CettaTransformPort) ||
        count > SIZE_MAX / sizeof(CettaTransformWitness)) return false;
    CettaTransformPort small[8];
    CettaTransformWitness seen[8];
    CettaTransformPort *ports = count <= 8 ? small : arena_alloc(f->scratch, count * sizeof(*ports));
    CettaTransformWitness *selected = count <= 8 ? seen : arena_alloc(f->scratch, count * sizeof(*selected));
    if (!ports || !selected) {
        *out = TF_FAIL;
        return true;
    }
    for (size_t i = 0; i < count; ++i) {
        const TfConjunct *c = &f->plan.items[i];
        Atom *pattern = atom_has_vars(c->pattern) ? tf_apply(f, c->pattern) : c->pattern;
        if (!pattern) { *out = TF_FAIL; return true; }
        ports[i] = (CettaTransformPort){
            .space = c->space, .space_ref = c->space_ref, .view = space_read_token(c->space),
            .pattern = pattern, .take = c->kind == TF_TAKE
        };
    }
    Atom *publication = tf_apply(f, f->template_atom);
    if (!publication) { *out = TF_FAIL; return true; }
    CettaTransformFiring rule = {.dialect = f->host->dialect, .ports = ports,
        .port_count = count, .publication = publication};
    Atom *value = NULL;
    CettaTransformOutcome result = f->host->find_firing(f->scratch, &rule, selected, &value);
    if (result == CETTA_TRANSFORM_DECLINED) return false;
    f->searched = true;
    f->admission = TF_CALCULUS;
    if (result != CETTA_TRANSFORM_FIRED) {
        if (result == CETTA_TRANSFORM_ERROR) f->error = value;
        *out = result == CETTA_TRANSFORM_NONE ? TF_CONTINUE
             : result == CETTA_TRANSFORM_INTERRUPTED ? TF_INTERRUPTED : TF_ERROR;
        return true;
    }
    *out = TF_ERROR;
    if (!value) return true;
    for (size_t i = 0; i < count; ++i) {
        if (!selected[i].number || selected[i].space != ports[i].space ||
            !selected[i].opened) return true;
        if (!tf_entries_push(&f->entries, (TfEntry){
                .access = ports[i].take ? TF_TAKE : TF_READ,
                .space_ref = ports[i].space_ref, .space = ports[i].space,
                .atom = selected[i].opened}))
            return true;
    }
    TfFiring firing = {.instance = value};
    TfFootprint fp = {.kernel = &f->entries, .firings = &firing, .firing_len = 1u};
    TfGroups groups = {0};
    if (tf_groups_build(&fp, &groups, tf_exact_occurrences(f)))
        *out = tf_publish_selection(f, &fp, &groups, ports, count);
    tf_groups_free(f, &groups);
    return true;
}

/* A part is a read of its enclosing occurrence plus equations at
 * the selected address. Selection already checked each public port
 * against the term universe. Walk the captured syntax again so a
 * detached decision has to solve the equations without a borrowed
 * substitution. Overlapping edits are grouped only at the joint cut. */
static Atom *tf_project_part(const TfEntry *entry) {
    Atom *part = entry->atom;
    const Atom *path = entry->path;
    if (!path || path->kind != ATOM_EXPR) return NULL;
    for (CettaExprLen i = 0; i < path->expr.len; ++i) {
        const Atom *pos = path->expr.elems[i];
        if (!part || part->kind != ATOM_EXPR || atom_is_carrier(part) ||
            !pos || pos->kind != ATOM_GROUNDED || pos->ground.gkind != GV_INT ||
            pos->ground.ival < 1 || (uint64_t)pos->ground.ival >= part->expr.len)
            return NULL;
        part = part->expr.elems[pos->ground.ival];
    }
    return part && !atom_has_vars(part) ? part : NULL;
}

/* A call whose equality reads a cell or invokes an evaluator retains
 * its selected answer. Only a value observation may become a check. */
static bool tf_value_guard(TfFire *f, const TfConjunct *c, const TfEntry *entry,
                           CettaTransformCheck *check) {
    CettaTransformCheck applied;
    return !entry->slot && f->host->equation_check && f->host->equation_value &&
        f->host->equation_check(f->host->context, c->pattern, c->expression, check) &&
        f->host->equation_check(f->host->context, c->pattern, entry->atom->expr.elems[1], &applied) &&
        f->host->equation_value(f->host->context, applied.equation.left, applied.left_held) &&
        f->host->equation_value(f->host->context, applied.equation.right, applied.right_held);
}

/* The service log follows the ports in each part of the footprint.
 * Those observations stay with the host for revalidation at publication. */
static bool tf_protocol_tail(const TfEntries *entries, size_t seen) {
    for (; seen < entries->len; ++seen) {
        const TfEntry *e = &entries->items[seen];
        if (!tf_is_read(e) && e->access != TF_LET) return false;
    }
    return true;
}

static bool tf_protocol_row(TfFire *f, const TfFootprint *fp, const TfFiring *row,
                            TfGroups *groups, TfStatus *status, bool preparing, bool publish_read) {
    const TfEntries *entries = fp->kernel;
    const size_t clauses = row ? f->plan.len : f->plan.kernel_len;
    size_t assignments = row ? row->assignments : 0u;
    size_t capacity = f->plan.len ? f->plan.len : 1u;
    if (f->plan.has_parts) {
        if (capacity > SIZE_MAX / 2u) return false;
        capacity *= 2u;  /* one equation for the value and one for the address */
    }
    if (assignments > SIZE_MAX - capacity) return false;
    capacity += assignments;
    if (capacity > UINT32_MAX || capacity > SIZE_MAX / sizeof(CettaTransformPort) ||
        capacity > SIZE_MAX / sizeof(CettaTransformEquation) ||
        capacity > SIZE_MAX / sizeof(CettaTransformCheck)) return false;
    CettaTransformPort small_ports[8];
    CettaTransformEquation small_equations[8];
    CettaTransformCheck small_checks[8];
    bool allocated = capacity > 8u;
    CettaTransformPort *ports = allocated ? cetta_malloc(capacity * sizeof(*ports)) : small_ports;
    CettaTransformEquation *equations = allocated ? cetta_malloc(capacity * sizeof(*equations)) : small_equations;
    CettaTransformCheck *checks = allocated ? cetta_malloc(capacity * sizeof(*checks)) : small_checks;
    if (!ports || !equations || !checks) {
        if (allocated) { free(ports); free(equations); free(checks); }
        *status = f->effects ? TF_ERROR : TF_FAIL;
        return true;
    }
    size_t used = 0u, told = 0u, checked = 0u, seen = 0u;
    bool matching_tells = true;
    bool eligible = true;
    for (size_t i = 0u; eligible && i < clauses; i++) {
        if (f->plan.has_all && i == f->plan.kernel_len) {
            if (!row || !tf_protocol_tail(entries, seen)) { eligible = false; break; }
            entries = &row->entries;
            seen = 0;
        }
        const TfConjunct *c = &f->plan.items[i];
        if (c->kind == TF_READ || c->kind == TF_TAKE) {
            if (c->joint || seen >= entries->len) { eligible = false; break; }
            const TfEntry *entry = &entries->items[seen++];
            if (c->part) {
                bool edit = c->kind == TF_TAKE;
                Atom *value = tf_project_part(entry);
                if (!value || preparing || entry->access != (edit ? TF_EDIT : TF_READ)) {
                    eligible = false;
                    break;
                }
                ports[used++] = (CettaTransformPort){.space = entry->space,
                    .view = space_read_token(entry->space), .space_ref = entry->space_ref,
                    .pattern = entry->atom, .receipt = entry->atom, .writes = edit, .exact = true};
                equations[told++] = (CettaTransformEquation){c->pattern, value};
                if (c->expression) {
                    Atom *address = atom_expr2(f->scratch, entry->atom, entry->path);
                    if (!address || atom_has_vars(entry->atom)) { eligible = false; break; }
                    equations[told++] = (CettaTransformEquation){c->expression, address};
                }
                matching_tells = false;
                continue;
            }
            if (entry->access != c->kind) { eligible = false; break; }
            ports[used++] = (CettaTransformPort){.space = entry->space,
                .view = space_read_token(entry->space), .space_ref = entry->space_ref,
                .pattern = c->pattern, .receipt = entry->atom, .take = c->kind == TF_TAKE,
                .exact = c->exact || (f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA &&
                                       atom_has_vars(entry->atom)),
                .witness = preparing && entry->receipt &&
                    entry->receipt <= f->witness_len ? &f->witnesses[entry->receipt - 1u] : NULL};
            if (preparing && !ports[used - 1u].witness) { eligible = false; break; }
            /* The lent frame already solves these matching equations. Its
             * current witnesses are checked before the firing protocol;
             * only genuine additional tells belong to the tell phase. A
             * reopened proposal retains its explicit branch equations. */
            if (!preparing)
                equations[told++] = (CettaTransformEquation){c->pattern, entry->atom};
        } else if (c->kind == TF_AS) {
            matching_tells = false;
            equations[told++] = (CettaTransformEquation){c->pattern, c->expression};
        } else if (c->kind == TF_LET && seen < entries->len) {
            const TfEntry *entry = &entries->items[seen++];
            if (entry->access != TF_CALL || entry->conjunct != i) { eligible = false; break; }
            if (tf_value_guard(f, c, entry, &checks[checked])) {
                ++checked;
                continue;
            }
            Atom *ask = atom_expr2(f->scratch, c->pattern, c->expression);
            if (!ask) { eligible = false; break; }
            ports[used++] = (CettaTransformPort){
                .answered = CETTA_TRANSFORM_CALL, .pattern = ask, .receipt = entry->atom};
            /* Variables shared with an open answer also occur in the
             * firing's own scope. The row read opens its private copy. */
            equations[told++] = (CettaTransformEquation){ask, entry->atom};
        } else if (tf_condition_kind(c->kind) && seen < entries->len) {
            const TfEntry *entry = &entries->items[seen++];
            if (entry->access != c->kind || entry->conjunct != i ||
                entry->members > entries->len - seen) { eligible = false; break; }
            /* A region binds its own unknowns. Only its result is a
             * read port of the surrounding firing. Its participants
             * still contribute to the joint occurrence check at commit. */
            Atom *result = entry->atom->expr.elems[1];
            Atom *ask = c->kind == TF_COLLECT ? c->collection
                      : c->kind == TF_UNIQUE ? atom_expr(f->scratch, (Atom *[]){c->pattern}, 1u)
                      : atom_expr(f->scratch, NULL, 0u);
            if (!ask) { eligible = false; break; }
            ports[used++] = (CettaTransformPort){
                .answered = c->kind == TF_COLLECT ? CETTA_TRANSFORM_COLLECTION :
                    c->kind == TF_UNIQUE ? CETTA_TRANSFORM_SINGLETON : CETTA_TRANSFORM_ABSENCE,
                .space = entry->space, .view = space_read_token(entry->space),
                .writes = c->access == TF_TAKE, .pattern = ask, .receipt = result};
            equations[told++] = (CettaTransformEquation){ask, result};
            seen += entry->members;
        } else {
            eligible = false;
        }
    }
    eligible = eligible && tf_protocol_tail(entries, seen);
    if (eligible && assignments) {
        memcpy(equations + told, row->environment, assignments * sizeof(*equations));
        told += assignments;
        matching_tells = false;
    }
    if (eligible && checked) {
        BindingsBuilder projected;
        bool initialized = bindings_builder_init(&projected, NULL);
        eligible = initialized && f->host->equation_value;
        for (size_t i = 0u; eligible && i < told; i++)
            eligible = match_atoms_builder(equations[i].left, equations[i].right,
                                           &projected, f->scratch);
        for (size_t i = 0u; eligible && i < checked; i++) {
            checks[i].equation.left = bindings_apply((Bindings *)bindings_builder_bindings(&projected),
                                                     f->scratch, checks[i].equation.left);
            checks[i].equation.right = bindings_apply((Bindings *)bindings_builder_bindings(&projected),
                                                      f->scratch, checks[i].equation.right);
            eligible = checks[i].equation.left && checks[i].equation.right &&
                f->host->equation_value(f->host->context, checks[i].equation.left, checks[i].left_held) &&
                f->host->equation_value(f->host->context, checks[i].equation.right, checks[i].right_held);
        }
        if (initialized)
            bindings_builder_free(&projected);
    }
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    if (eligible) {
        Atom *expected = row ? row->instance : NULL;
        CettaTransformFiring firing = {.dialect = f->host->dialect,
            .checks_before_tells = checked != 0u && matching_tells,
            .ports = ports, .port_count = used,
            .equations = equations, .equation_count = told, .checks = checks,
            .check_count = checked, .publication = f->template_atom,
            .expected = row ? &expected : NULL, .expected_count = row ? 1u : 0u, .context = f,
            .spend = tf_protocol_spend};
        if (preparing)
            firing.principal = bindings_builder_bindings(&f->builder);
        if (transform_trace())
            fprintf(stderr, "[transform] compare selection (%s)\n", preparing ? "borrowed" : "recorded");
        outcome = f->host->decide_firing(f->host->context, f->scratch, &firing, &f->error);
        if (outcome == CETTA_TRANSFORM_FIRED && firing.checks_before_tells)
            f->used_early_checks = true;
        /* Checked execution (transform.tcalc): a footprint the protocol
         * answers no firing for is validated by the host as well. */
        if (outcome == CETTA_TRANSFORM_NONE && CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC)) {
            bool host_valid = false;
            TfStatus host_status = tf_conditions_hold(f, fp, &host_valid);
            if (host_status == TF_CONTINUE && host_valid) {
                /* A collecting read has no commit and normally has
                 * no groups. Reconstruct the reference footprint for
                 * a checked refusal, including reads and part owners. */
                if (f->reads_answers && !tf_groups_build(fp, groups, tf_exact_occurrences(f)))
                    host_status = TF_FAIL;
                else
                    host_status = tf_valid(f, groups, &host_valid);
            }
            if (host_status == TF_CONTINUE && host_valid) {
                cetta_check_disagree(CETTA_CHECK_TRANSFORM_TCALC, CETTA_CHECK_POINT_TRANSFORM_TCALC_ADMISSION);
                f->error = atom_error(f->answer_arena, f->template_atom,
                    atom_symbol(f->answer_arena, "TransformProtocolHostAdmissionMismatch"));
                outcome = CETTA_TRANSFORM_ERROR;
            } else if (host_status == TF_CONTINUE) {
                cetta_check_agree(CETTA_CHECK_TRANSFORM_TCALC, CETTA_CHECK_POINT_TRANSFORM_TCALC_ADMISSION);
            } else {
                cetta_check_uncovered(CETTA_CHECK_TRANSFORM_TCALC, CETTA_CHECK_POINT_TRANSFORM_TCALC_ADMISSION,
                                      CETTA_CHECK_CAUSE_RESOURCE);
                outcome = host_status == TF_INTERRUPTED ? CETTA_TRANSFORM_INTERRUPTED : CETTA_TRANSFORM_ERROR;
            }
        }
    }
    *status = outcome == CETTA_TRANSFORM_FIRED ? TF_STOP
        : outcome == CETTA_TRANSFORM_NONE ? TF_CONTINUE
        : outcome == CETTA_TRANSFORM_INTERRUPTED ? TF_INTERRUPTED : TF_ERROR;
    if (outcome == CETTA_TRANSFORM_FIRED && f->reads_answers) {
        if (!tf_protocol_current(ports, used)) {
            f->error = atom_error(f->answer_arena, f->template_atom,
                atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
            *status = TF_ERROR;
        }
    } else if (outcome == CETTA_TRANSFORM_FIRED && !f->plan.has_all && (!preparing || publish_read))
        *status = tf_publish_selection(f, fp, groups, ports, used);
    if (allocated) { free(ports); free(equations); free(checks); }
    if (outcome == CETTA_TRANSFORM_DECLINED)
        return false;
    f->admission = TF_CALCULUS;
    return true;
}

/* A collection lends each solution to the same decision machinery
 * before it leaves its scope. A read has no effects to publish. */
static TfStatus tf_read_answer(TfFire *f, const TfFiring *row, bool *accepted) {
    TfFootprint fp = {.kernel = &f->entries, .firings = row, .firing_len = 1u};
    TfGroups empty = {0};
    TfStatus status = TF_CONTINUE;
    bool decided = (f->borrow_match && tf_protocol_row(f, &fp, row, &empty, &status, true, false)) ||
        tf_protocol_row(f, &fp, row, &empty, &status, false, false);
    tf_groups_free(f, &empty);
    if (!decided) return TF_FAIL;
    *accepted = status == TF_STOP;
    return *accepted ? TF_CONTINUE : status;
}

/* The kernel of an all-selection is consumed once. Each extension
 * has its own substitution, even if it is another use of the same
 * occurrence. Check every publication separately against its premises.
 * Only their joint footprint may spend the resources and commit. */
static bool tf_protocol_try(TfFire *f, const TfFootprint *fp, TfGroups *groups,
                            TfStatus *status, bool preparing, bool publish_read) {
    if (!f->host->decide_firing || (f->host->spend && !f->host->spend_poll_only))
        return false;
    if (!f->plan.has_all)
        return fp->firing_len == 1u && tf_protocol_row(f, fp, &fp->firings[0],
            groups, status, preparing, publish_read);
    if (preparing) return false;

    /* Take one view per visited space before the first validation. A
     * blocked resource check, stale read or failed extension aborts
     * the entire selection. Even an empty extension checks its kernel. */
    CettaTransformPort small[8], *cut = small;
    size_t held = 0, cap = sizeof(small) / sizeof(*small);
    bool decided = false;
    for (size_t j = 0; j <= fp->firing_len; ++j) {
        const TfEntries *part = j ? &fp->firings[j-1].entries : fp->kernel;
        for (size_t i = 0; i < part->len; ++i) {
            const TfEntry *e = &part->items[i];
            if (!e->space) continue;
            size_t k = 0;
            while (k < held && cut[k].space != e->space) ++k;
            if (k == held) {
                if (held == cap) {
                    if (cap > SIZE_MAX / 2 / sizeof(*cut)) goto done;
                    CettaTransformPort *more = cetta_malloc(2 * cap * sizeof(*cut));
                    if (!more) goto done;
                    memcpy(more, cut, held * sizeof(*cut));
                    if (cut != small) free(cut);
                    cut = more;
                    cap *= 2;
                }
                cut[held++] = (CettaTransformPort){
                    .space = e->space, .view = space_read_token(e->space)};
            }
            if (e->access == TF_TAKE || e->access == TF_EDIT) cut[k].take = true;
        }
    }
    for (size_t i = 0; i < (fp->firing_len ? fp->firing_len : 1u); ++i) {
        const TfFiring *row = fp->firing_len ? &fp->firings[i] : NULL;
        decided = tf_protocol_row(f, fp, row, groups, status, false, false);
        if (!decided || *status != TF_STOP) goto done;
    }
    *status = tf_publish_selection(f, fp, groups, cut, held);
done:
    if (cut != small) free(cut);
    if (!decided) f->admission = TF_UNASKED;
    return decided;
}

static TfStatus tf_try_commit(TfFire *f, const TfFootprint *fp) {
    /* Groups serve a take's multiplicity check, and the check that each atom
     * a firing reads is still stored, which an atom gone from some space
     * since the walk began calls for.  A read-only firing with no atom gone
     * has neither obligation and publishes with none. */
    bool groups_needed = tf_footprint_takes(fp) ||
        space_prefix_epoch_clock() != f->read_clock;
    TfGroups g = {0};
    if (groups_needed && !tf_groups_build(fp, &g, tf_exact_occurrences(f))) {
        tf_groups_free(f, &g);
        return f->effects ? TF_ERROR : TF_FAIL;
    }
    f->admission = TF_UNASKED;
    TfStatus status = TF_CONTINUE;
    if (!f->host->decide_firing || !tf_protocol_try(f, fp, &g, &status, false, false)) {
        f->admission = TF_HOST;
        if (f->host->decide_firing)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FALLBACK);
        status = tf_publish_selection(f, fp, &g, NULL, 0);
    }
    tf_groups_free(f, &g);
    return status;
}

static bool tf_entries_copy(AtomDeepCopySession *copy, const TfEntries *src, TfEntries *dst) {
    *dst = (TfEntries){NULL, 0u, 0u};
    for (size_t i = 0u; i < src->len; i++) {
        TfEntry e = src->items[i];
        if (!tf_condition_kind(e.access))
            e.receipt = 0u; /* its synchronous witness ends when the walk unwinds */
        if (tf_is_read(&e)) {
            /* The scratch arena owns this pinned token for the whole turn. */
            if (!tf_entries_push(dst, e)) return false;
            continue;
        }
        e.atom = atom_deep_copy_session_copy(copy, e.atom);
        if (e.path)
            e.path = atom_deep_copy_session_copy(copy, e.path);
        if (!e.atom || (src->items[i].path && !e.path) || !tf_entries_push(dst, e))
            return false;
    }
    return true;
}

/* Keep a candidate past its proposal, its syntax copied out of the atoms the
 * proposal reads. */
static bool tf_reserve_candidate(TfFire *f) {
    if (f->candidate_len == f->candidate_cap) {
        size_t cap = f->candidate_cap ? f->candidate_cap * 2u : 8u;
        if (cap < f->candidate_cap || cap > SIZE_MAX / sizeof(TfCandidate)) return false;
        TfCandidate *items = cetta_realloc(f->candidates, cap * sizeof(*items));
        if (!items)
            return false;
        f->candidates = items;
        f->candidate_cap = cap;
    }
    return true;
}

static TfStatus tf_keep_candidate(TfFire *f, TfEntries *kernel, TfFiring *firings,
                                  size_t firing_len) {
    if (!tf_reserve_candidate(f)) return TF_ERROR;
    TfCandidate kept = {.branch = f->branch, .chosen = f->chosen,
                        .path = tf_keep_path(f)};
    if (f->plan.has_all && f->host->extension_basis_out) {
        kept.extension_basis = bindings_capture_value(f->answer_arena, bindings_builder_bindings(&f->builder));
        if (!kept.extension_basis) return TF_ERROR;
    }
    Arena *copy_arena = f->ready ? f->answer_arena : f->scratch;
    AtomDeepCopySession *copy = atom_deep_copy_session_new(copy_arena);
    if (!copy)
        return TF_ERROR;
    bool copied = tf_entries_copy(copy, kernel, &kept.kernel);
    if (copied) {
        kept.firings = calloc(firing_len ? firing_len : 1u, sizeof(TfFiring));
        copied = kept.firings != NULL;
    }
    for (size_t r = 0u; copied && r < firing_len; r++) {
        kept.firing_len = r + 1u;
        if (firings[r].assignments) {
            CettaTransformEquation *tells = arena_alloc(copy_arena,
                firings[r].assignments * sizeof(*tells));
            if (!tells) { copied = false; break; }
            for (size_t j = 0; j < firings[r].assignments; ++j) {
                tells[j].left = atom_deep_copy_session_copy(copy, firings[r].environment[j].left);
                tells[j].right = atom_deep_copy_session_copy(copy, firings[r].environment[j].right);
                if (!tells[j].left || !tells[j].right) { copied = false; break; }
            }
            if (!copied) break;
            kept.firings[r].environment = tells;
            kept.firings[r].assignments = firings[r].assignments;
        }
        kept.firings[r].instance = atom_deep_copy_session_copy(copy, firings[r].instance);
        copied = kept.firings[r].instance &&
            tf_entries_copy(copy, &firings[r].entries, &kept.firings[r].entries);
    }
    atom_deep_copy_session_free(copy);
    if (!copied) {
        free(kept.kernel.items);
        tf_firings_free(kept.firings, kept.firing_len);
        free(kept.firings);
        return TF_ERROR;
    }
    f->candidates[f->candidate_len++] = kept;
    return TF_CONTINUE;
}

/* An admitted group points into the kernel or an individual extension.
 * Copy the final publications together and keep the already prepared
 * takes across release of the source readers. */
static TfStatus tf_hold_selection(TfFire *f, TfEntries *kernel, TfFiring *firings,
                                  size_t len, TfGroups *groups, TfReadyReceipt *ready) {
    f->ready = ready;
    TfStatus status = tf_keep_candidate(f, kernel, firings, len);
    if (status != TF_CONTINUE) {
        f->ready = NULL;
        return status;
    }
    TfCandidate *kept = &f->candidates[f->candidate_len - 1u];
    for (size_t i = 0u; i < groups->len; i++) {
        TfGroup *group = &groups->groups[i];
        size_t part = group->part;
        TfEntries *src = part ? &firings[part - 1].entries : kernel;
        TfEntries *dst = part ? &kept->firings[part - 1].entries : &kept->kernel;
        group->entry = dst->items + (group->entry - src->items);
    }
    ready->groups = *groups;
    return TF_STOP;
}

static TfStatus tf_candidate(TfFire *f, TfEntries *kernel, TfFiring *firings,
                             size_t firing_len) {
    TfFootprint fp = {.kernel = kernel, .firings = firings, .firing_len = firing_len};
    if (firing_len > 1u && f->host->logic && f->host->logic->compatible_publications) {
        Atom *small[8];
        if (!tf_note_selected(f, &fp) || firing_len > SIZE_MAX / sizeof(Atom *)) return TF_ERROR;
        Atom **publications = firing_len <= 8u ? small : cetta_malloc(firing_len * sizeof *publications);
        if (!publications) return TF_ERROR;
        for (size_t i = 0; i < firing_len; ++i) publications[i] = firings[i].instance;
        int compatible = f->host->logic->compatible_publications(f->host->context, publications, firing_len);
        if (publications != small) free(publications);
        if (compatible <= 0) return compatible < 0 ? TF_ERROR : TF_CONTINUE;
    }
    /* Code, or another branch, may have run between proposals: keep the
     * candidate and validate every one after the proposal, as the library
     * does. */
    if (tf_checks_after_search(f))
        return tf_keep_candidate(f, kernel, firings, firing_len);
    /* The first candidate that validates stops the proposal; it commits
     * once the proposal has unwound, as the library commits after its
     * search, so no removal meets a reader the proposal still holds. */
    bool takes = tf_footprint_takes(&fp);
    TfGroups g = {0};
    bool exclusive = !f->host->decide_firing && !f->host->spend && !f->host->logic &&
                     !CETTA_COORDINATION_ACTIVE();
    if (exclusive && !takes) {
        /* No callback or write intervened. Publishing a read is just
         * returning the solution and its substitution to the consumer. */
        f->admission = TF_HOST;
        f->used_match_receipt = true;
        TfStatus status = tf_commit(f, &fp, &g, false, NULL);
        if (status == TF_STOP) cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_HOST_FIRING);
        return status;
    }
    if (takes && !tf_groups_build(&fp, &g, tf_exact_occurrences(f))) {
        tf_groups_free(f, &g);
        return f->effects ? TF_ERROR : TF_FAIL;
    }
    bool valid = false;
    /* Open-atom selection also prepares the host's exact removal, which the
     * commit reuses. Preserve that preparation rather than merely avoiding
     * its admission recount. */
    bool host_validated = !f->borrow_match || CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC);
    if (!host_validated)
        for (size_t i = 0u; i < g.len; i++)
            if (g.groups[i].entry->access == TF_TAKE && atom_has_vars(g.groups[i].entry->atom)) {
                host_validated = true;
                break;
            }
    if (exclusive) {
        /* The first take can prepare a concrete removal. Keep that
         * choice, the multiplicity proof and the read revisions. */
        if (g.len > (SIZE_MAX - sizeof(TfReadyReceipt)) / sizeof(SpaceReadToken)) {
            tf_groups_free(f, &g);
            return TF_FAIL;
        }
        TfReadyReceipt *ready = cetta_malloc(sizeof(*ready) + g.len * sizeof(*ready->views));
        if (!ready) { tf_groups_free(f, &g); return TF_FAIL; }
        *ready = (TfReadyReceipt){0};
        for (size_t i = 0; i < g.len; ++i)
            ready->views[i] = space_read_token(g.groups[i].entry->space);
        TfStatus prepared = tf_valid(f, &g, &valid);
        /* A host can observe other spaces while preparing a take. Test
         * a changed guard before discarding the other candidates. */
        if (prepared == TF_CONTINUE && valid && f->conditions_kept)
            prepared = tf_conditions_hold(f, &fp, &valid);
        if (prepared == TF_CONTINUE && valid) {
            prepared = tf_hold_selection(f, kernel, firings, firing_len, &g, ready);
            if (prepared == TF_STOP) return prepared;
        }
        free(ready);
        tf_groups_free(f, &g);
        return prepared;
    }
    TfStatus status = host_validated ? tf_valid(f, &g, &valid) : TF_CONTINUE;
    /* A read-only decision may form its owned publication while the matched
     * frame is still lent. No removal, destination write or template
     * evaluation happens until after the readers unwind. There is no need
     * to serialize this candidate and reopen the same frame to publish it. */
    if (status == TF_CONTINUE && (!host_validated || valid) && f->borrow_match && !takes &&
        firing_len == 1u && firings[0].entries.len == 0u) {
        TfStatus decided = TF_CONTINUE;
        if (tf_protocol_try(f, &fp, &g, &decided, true, true)) {
            if (decided == TF_STOP)
                f->used_match_receipt = true;
            tf_groups_free(f, &g);
            return decided;
        }
    }
    /* The protocol validates the exact current occurrence selection. Its
     * distinct takes and disjoint reads establish resource enabling without
     * recounting equal payloads. Checked runs retain that independent host
     * recount; a declined protocol attempt must still take the ordinary
     * validation path below. */
    if (status == TF_CONTINUE && (!host_validated || valid) && f->borrow_match && firing_len == 1u &&
        firings[0].entries.len == 0u && !f->ready) {
        bool witnessed = true;
        for (size_t i = 0u; witnessed && i < kernel->len; i++)
            witnessed = kernel->items[i].receipt && kernel->items[i].receipt <= f->witness_len;
        if (witnessed) {
            TfReadyReceipt *ready = cetta_malloc(sizeof(*ready));
            CettaTransformWitness *witnesses = kernel->len
                ? cetta_malloc(kernel->len * sizeof(*witnesses)) : NULL;
            if (!ready || (kernel->len && !witnesses)) {
                free(ready); free(witnesses); tf_groups_free(f, &g); return TF_FAIL;
            }
            for (size_t i = 0u; i < kernel->len; i++) {
                witnesses[i] = f->witnesses[kernel->items[i].receipt - 1u];
                witnesses[i].opened = NULL; /* only the view outlives the synchronous loan */
            }
            /* Stage complete publications in their final owner before the
             * readers unwind, also for takes. Commit then keeps this copy
             * rather than copying the same result through two arenas. */
            *ready = (TfReadyReceipt){.witnesses = witnesses, .count = kernel->len};
            TfStatus decided = TF_CONTINUE;
            if (tf_ready_current(ready) && tf_protocol_try(f, &fp, &g, &decided, true, false)) {
                /* Only an admitted witness closes the choice. When a
                 * read shares a taken occurrence, the next candidate
                 * can select a different row or copy. */
                if (decided == TF_STOP) {
                    status = tf_hold_selection(f, kernel, firings, 1u, &g, ready);
                    if (status == TF_STOP)
                        return TF_STOP;
                } else {
                    status = decided;
                }
                free(witnesses); free(ready); tf_groups_free(f, &g);
                return status;
            }
            free(witnesses); free(ready);
        }
    }
    if (!host_validated)
        status = tf_valid(f, &g, &valid);
    tf_groups_free(f, &g);
    if (status != TF_CONTINUE || !valid)
        return status;
    status = tf_keep_candidate(f, kernel, firings, firing_len);
    return status == TF_CONTINUE ? TF_STOP : status;
}

/* ── The firing ────────────────────────────────────────────────────────── */

static void tf_print_firing(Atom *space, Atom *sources, Atom *template_atom, Atom *target) {
    fprintf(stderr, "(%s ", target ? "tf:fire-into" : "tf:fire");
    atom_print(space, stderr);
    fputc(' ', stderr);
    atom_print(sources, stderr);
    fputc(' ', stderr);
    atom_print(template_atom, stderr);
    if (target) {
        fputc(' ', stderr);
        atom_print(target, stderr);
    }
    fputc(')', stderr);
}

/* The spaces of the entries of the candidates FROM up to UNTIL as they stand for
 * them now, inside a step or a transaction: a question may have written to one
 * after an entry was read there, and a part is taken by writing its space
 * (TF_EDIT).  A condition asked before such a write is asked again.  False where
 * a space cannot be written. */
static bool tf_candidates_in_step(TfFire *f, size_t from, size_t until,
                                  bool written) {
    const CettaTransformHost *host = f->host;
    bool found = true;
    for (size_t i = from; host->step_space && i < until; i++) {
        TfCandidate *candidate = &f->candidates[i];
        for (size_t r = 0u; r <= candidate->firing_len; r++) {
            TfEntries *entries = r ? &candidate->firings[r - 1u].entries
                                   : &candidate->kernel;
            for (size_t k = 0u; k < entries->len; k++) {
                TfEntry *entry = &entries->items[k];
                if (!entry->space || tf_is_read(entry) ||
                    (written && entry->access != TF_EDIT))
                    continue;
                Space *now = host->step_space(host->context, entry->space, written);
                found = found && now;
                if (now != entry->space && tf_condition_kind(entry->access))
                    entry->revision = UINT64_MAX;
                entry->space = now ? now : entry->space;
            }
        }
    }
    return found;
}

static void tf_candidates_free(TfCandidate *candidates, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        free(candidates[i].kernel.items);
        tf_firings_free(candidates[i].firings, candidates[i].firing_len);
        free(candidates[i].firings);
    }
    free(candidates);
}

static void tf_direct_close(TfDirectRead *read) {
    while (read) {
        TfDirectRead *next = read->next;
        space_entry_close(&read->entry);
        read = next;
    }
}

static void tf_pending_clear(TfPending *pending) {
    tf_direct_close(pending->direct);
    tf_candidates_free(pending->items, pending->len);
    free(pending->plan.items);
    *pending = (TfPending){0};
}

/* ── Answers that wait while their step is committed ───────────────────── */

/* The copies of a step end when it is committed, and the spaces hold what they
 * held.  What an answer that waits has read inside the step, or before the step
 * wrote where it read, it has read of the spaces from then on.  So each such
 * read is asked whether it holds, while the copies can still tell; and once all
 * is done, before anybody else can change it, the answers' entries name the
 * spaces, and their reads count from there. */
struct TfWaiting {
    TfFire fire;           /* as far as reading goes */
    TfPending *pending;
    uint64_t memory, changes; /* before the step publishes its writes */
    uint64_t published;       /* after publication, if only this thread advanced it */
    bool complete;         /* false: out of memory */
};

typedef bool (*TfEntryVisit)(void *context, TfEntry *e);

/* Whether VISIT says so of all that the LEN ANSWERS rest on. */
static bool tf_answers_each(const TfCandidate *answers, size_t len,
                            TfEntryVisit visit, void *context) {
    bool all = true;
    for (size_t i = 0u; all && i < len; i++)
        for (size_t r = 0u; all && r <= answers[i].firing_len; r++) {
            const TfEntries *entries = r ? &answers[i].firings[r - 1u].entries
                                         : &answers[i].kernel;
            for (size_t k = 0u; all && k < entries->len; k++)
                all = visit(context, &entries->items[k]);
        }
    return all;
}

static bool tf_waiting_each(TfWaiting *w, TfEntryVisit visit) {
    const TfPending *pending = w->pending;
    return tf_answers_each(pending->items + pending->next, pending->len - pending->next,
                           visit, w);
}

/* E, a reading that holds, counts from now on, and of what the program names
 * outside the step: of THING, which has VERSION now. */
static bool tf_read_from_now(TfFire *f, TfEntry *e, const void *thing, uint64_t version) {
    typedef struct {
        TfSubject of;
        TfPattern by;
        TfNote note;
        TfHeld held;
    } TfNow;
    const TfNote *read = e->held->read;
    if (thing && e->access != TF_NAMED && !space_retain_in_arena(thing, f->scratch))
        return false;
    TfNow *now = arena_alloc(f->scratch, sizeof(*now));
    if (!now) return false;
    *now = (TfNow){.of = {.kind = read->of->kind, .thing = thing, .name = read->of->name},
                   .by = {.pattern = read->by->pattern},
                   .note = {.of = &now->of, .by = &now->by, .version = version,
                            .known = read->known},
                   .held = *e->held};
    now->held.read = now->held.end = &now->note;
    now->held.own = NULL;
    e->held = &now->held;
    return true;
}

/* The thread has left its step, or the step is done: a named state that E read
 * is one of the table that F's host, outside, has. */
static bool tf_named_outside(void *fire, TfEntry *e) {
    TfFire *f = fire;
    if (e->access != TF_NAMED || !e->held->read) return true;
    const Registry *names = f->host->named_registry();
    const TfSubject *of = e->held->read->of;
    return of->thing == names ||
        tf_read_from_now(f, e, names, registry_state_revision(names, of->name));
}

/* Inside the step: what E read there, or before the step wrote there, is asked
 * while the copies can tell. */
static bool tf_waiting_asked(void *context, TfEntry *e) {
    TfWaiting *w = context;
    TfFire *f = &w->fire;
    if (!tf_is_read(e) || !e->held->read || e->access == TF_STATE || e->access == TF_MEMORY)
        return true;
    CettaTransformCopy copy = {0};
    const bool copied = e->space && !e->space->stands_for &&
        f->host->step_copy(f->host->context, e->space, &copy);
    if (e->space && !e->space->stands_for && !copied) return true;
    bool hold = false;
    if (tf_read_holds(f, e, &hold) != TF_CONTINUE) return false;
    if (hold) {
        /* What the program says is then what the step leaves it. */
        if (copied && e->access == TF_PROGRAM) e->space = copy.space;
        return true;
    }
    e->held = arena_alloc(f->scratch, sizeof(*e->held));
    if (!e->held) return false;
    *e->held = (TfHeld){0};
    return true;
}

/* The step is done, and E names what its copies stood for. */
static bool tf_waiting_lands_one(void *context, TfEntry *e) {
    TfWaiting *w = context;
    TfFire *f = &w->fire;
    if (e->access == TF_NAMED) return tf_named_outside(f, e);
    if (e->access == TF_MEMORY) {
        /* Another path may already have invalidated this answer in the
         * private copy. Carry only the readings still current at commit. */
        return !e->held->read || w->published == w->memory ||
            !tf_same(tf_left_by_path(e->held), w->memory) ||
            tf_read_from_now(f, e, NULL, w->published);
    }
    const bool read = tf_is_read(e);
    if (e->space && e->space->stands_for) {
        Space *space = tf_named_space(e->space);
        if (!space_retain_in_arena(space, f->scratch)) return false;
        if (read && e->held->read) {
            if (!tf_read_from_now(f, e, space, e->access == TF_PROGRAM
                                                   ? tf_program(f->host, space)
                                                   : space_revision(space)))
                return false;
            if (e->access == TF_PROBE) {
                e->held->token.space = NULL;
                tf_held_renew(f, e->held, space);
                if (!e->held->token.space) e->held->read = NULL;
            }
        }
        e->space = space;
        if (!read) e->revision = UINT64_MAX;  /* a condition is asked again */
    }
    return true;
}

static bool tf_waiting_lands(void *context) {
    TfWaiting *w = context;
    TfPending *pending = w->pending;
    CETTA_LOOK_COVER(asked_before);
    /* Publishing the private copy counts its edits again. The same
     * thread made those edits. A table reset or another writer between
     * the two readings must still be visible to the waiting answers. */
    w->published = w->memory;
    if (w->fire.host->memory && space_theory_changes != w->changes) {
        uint64_t after = w->fire.host->memory();
        uint64_t own = space_theory_changes - w->changes;
        if (after >= own && tf_same(after - own, w->memory))
            w->published = after;
    }
    w->fire.direct = pending->direct;
    w->complete = w->complete && tf_waiting_each(w, tf_waiting_lands_one);
    pending->direct = w->fire.direct;
    /* The copies end; what else is held for the answers can go once nothing is. */
    for (TfDirectRead *read = pending->direct; read; read = read->next)
        if (read->entry.space && read->entry.space->stands_for)
            space_entry_close(&read->entry);
    if (!w->complete)
        return false;
    for (size_t i = 0u; i < pending->plan.len; i++) {
        TfConjunct *c = &pending->plan.items[i];
        c->space = c->space && c->space->stands_for ? tf_named_space(c->space) : c->space;
    }
    /* What left a copy and came back never left its space. */
    pending->read_clock = 0u;
    pending->walked = tf_knowledge(w->fire.host->program);
    return true;
}

static CettaTransformStepFate tf_waiting_commit(TfLook *look, Atom *source, Arena *a,
                                                TfPending *pending, Atom **error) {
    const CettaTransformSteps *steps = look->host->steps;
    TfWaiting w = {.fire = {.host = look->host, .scratch = a, .committing = true,
                            .plan = pending->plan, .walked = pending->walked,
                            .known = pending->known, .direct = pending->direct},
                   .pending = pending};
    w.complete = steps->enter(look->step) && tf_waiting_each(&w, tf_waiting_asked);
    pending->direct = w.fire.direct;
    /* The tests of an `all` that the program no longer makes as it did. */
    if (w.complete && !tf_tests_stand(&w.fire))
        for (size_t i = pending->next; i < pending->len; i++)
            pending->items[i].fallen = true;
    w.memory = look->host->memory ? look->host->memory() : 0u;
    w.changes = space_theory_changes;
    CettaTransformStepFate fate =
        steps->commit(look->step, source, a, error, tf_waiting_lands, &w);
    if (fate != CETTA_TRANSFORM_STEP_STANDS || !w.complete)
        tf_pending_clear(pending);
    return fate;
}

/* One look at a firing's plan, and the firing if what it read still stands.
 * *LOST: another branch changed some of it, and nothing was fired.  Where the
 * questions acted, LOOK is still read, and all of this is private until its
 * step is committed. */
static CettaTransformOutcome tf_fire_attempt(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *target,
    const CettaTransformHost *host, const TfPlan *prepared, Atom *selected,
    CettaTransformCandidateCursor **reader, TfPending *pending,
    TfSection *run_step, TfLook *look, const CettaReadMark *asked_at, bool *lost,
    Atom **answer_out) {
    *answer_out = NULL;
    *lost = false;
    if (host && host->extension_basis_out) *host->extension_basis_out = NULL;
    if (!space || !sources || !template_atom || !host || !host->resolve_space ||
        !host->remove_atom || !host->add_atom || !host->evaluate)
        return CETTA_TRANSFORM_DECLINED;
    Arena scratch;
    arena_init_detached(&scratch);
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    CettaGuardSection publication __attribute__((cleanup(cetta_guard_section_close))) = {0};
    TfDestination destination = {.space_ref = target,
        .split = target && tf_is_comma(template_atom)};
    TfFire f = {
        .host = host,
        .scratch = &scratch,
        .answer_arena = a,
        .template_atom = template_atom,
        .scope = &scope,
        .destination = target ? &destination : NULL,
        .publication = &publication,
        .reader = reader,
    };
    TfPlanner planner = {host, space};
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    __attribute__((cleanup(tf_step_close))) TfSection own_step = {0};
    TfSection *step = run_step ? run_step : &own_step;
    bool shared = cetta_shared_transition_scope_active();
    bool resuming = pending && pending->items;
    if (pending) f.scratch = a;
    bool planned = resuming || (selected
        ? tf_plan_select(&planner, &f.plan, prepared, selected, f.scratch)
        : tf_plan_use(&planner, &f.plan, sources, prepared));
    bool held = shared && !resuming && planned && tf_plan_holds(&f.plan, false);
    if (shared && !host->admit_in_step &&
        (host->admit_take || host->admit_add || host->admit_makes))
        f.selection = held ? step : &own_step;
    bool looks = false;
    if (held) {
        /* A run that holds them since its look has waited then. */
        TfHoldFate took = tf_plan_hold(step, &planner, &f.plan, false, target,
                                   step->section.held ? NULL : template_atom, &scratch);
        planned = took == TF_HELD;
        if (took == TF_HOLD_STOPPED)
            outcome = CETTA_TRANSFORM_INTERRUPTED;
    } else if (planned && !resuming) {
        planned = tf_look_read(look, host, f.plan.has_let, &looks);
        if (!planned)
            outcome = CETTA_TRANSFORM_INTERRUPTED;
        else if (looks)
            planned = tf_plan_resolve(&planner, &f.plan);
    }
    RuleMemory *memory = f.plan.memory;
    if (memory && !resuming)
        rule_memory_match(memory);
    f.deferred = resuming || looks || memory;
    if (planned && host->logic && host->logic->route) {
        CettaTransformRoute *route = host->logic->route;
        if (!route->replay) {
            route->len = f.plan.len;
            route->slots = route->len && route->len <= SIZE_MAX / sizeof *route->slots
                ? arena_alloc(a, route->len * sizeof *route->slots) : NULL;
        }
        planned = host->logic->take_selected && !f.plan.has_bound && !target &&
            route->len == f.plan.len && (!route->len || route->slots);
        for (size_t i = 0; planned && i < route->len; ++i) {
            TfKind kind = f.plan.items[i].kind;
            bool positive = kind == TF_READ || kind == TF_TAKE;
            planned = (positive || kind == TF_ABSENT) &&
                (!route->replay || positive == (route->slots[i] != 0));
            if (!route->replay) route->slots[i] = 0;
        }
    }
    if (!planned || !bindings_builder_init(&f.builder, host->environment)) {
        if (transform_trace()) {
            fprintf(stderr, "[transform] declined ");
            tf_print_firing(space, sources, template_atom, target);
            fputc('\n', stderr);
        }
        free(f.plan.items);
        arena_free(&scratch);
        return outcome;
    }
    f.borrow_match = !tf_checks_after_search(&f) && host->decide_firing &&
        cetta_transform_tcalc_receipts() && !CETTA_COORDINATION_ACTIVE() &&
        !host->spend && !f.plan.has_all;
    for (size_t i = 0u; f.borrow_match && i < f.plan.len; i++)
        f.borrow_match = !f.plan.items[i].joint && !f.plan.items[i].part &&
            (f.plan.items[i].kind == TF_READ || f.plan.items[i].kind == TF_TAKE ||
             f.plan.items[i].kind == TF_AS);
    /* Keep conditions observed by a firing whose validation or admission
     * can call the host before publication. */
    f.conditions_asked_again = CETTA_COORDINATION_ACTIVE() || memory || host->decide_firing ||
        f.plan.has_let || host->admit_take ||
        host->prepare_take || (target && (host->admit_add || host->admit_makes)) ||
        (host->logic && host->logic->selected_occurrence) ||
        (host->spend && !host->spend_poll_only);
    f.read_clock = space_prefix_epoch_clock();
    CettaReadLog *log = host->reads;
    uint32_t kept = log ? log->kept : 0u;
    f.separate_branches = pending != NULL;
    if (f.plan.has_let && host->program)
        f.walked = tf_knowledge(tf_program_space(host));
    size_t next = 0u;
    if (resuming) {
        f.plan = pending->plan;
        f.candidates = pending->items;
        f.candidate_len = pending->len;
        f.read_clock = pending->read_clock;
        f.conditions_kept = pending->conditions_kept;
        f.walked = pending->walked;
        f.known = pending->known;
        f.direct = pending->direct;
        f.visited = pending->visited;
        f.placed = true;
        f.effects = true;
        next = pending->next;
        *pending = (TfPending){0};
    }
    TfStatus status = TF_CONTINUE;
    if (!resuming && !tf_find_selection(&f, selected != NULL, &status))
        status = tf_search(&f, 0u);
    /* The answers that have waited are looked at one by one. */
    size_t until = resuming ? next + 1u : f.candidate_len;
    /* No code runs while spaces are held: beside other branches the questions
     * are asked again before. */
    bool together = looks || (resuming && shared);
    if (together && status == TF_CONTINUE)
        status = tf_candidates_asked(&f, next, until);
    if (f.plan.has_let)
        (void)tf_candidates_in_step(&f, next, until, false);
    if (looks) {
        *lost = tf_look_changed(look, f.interrupted);
        if (!tf_look_acted(look)) {
            tf_look_rest(look);
            if (look->step)
                (void)tf_answers_each(f.candidates, f.candidate_len, tf_named_outside, &f);
        }
    }
    look->did = f.acts != 0u;
    if (f.interrupted)
        status = TF_INTERRUPTED;
    /* A let can have changed earlier matches. Check those saved candidates
     * in order. Otherwise reuse the selected footprint at its live revision. */
    bool decide = !f.answer && !*lost &&
        status == (tf_checks_after_search(&f) ? TF_CONTINUE : TF_STOP);
    CettaLook *asked = looks ? tf_look_asked(look) : NULL;
    for (bool waits = decide && (looks || (resuming && shared)) &&
                      next < until, waited = false; waits;) {
        TfHoldFate took = tf_step_hold(&own_step, host, &scratch, NULL, false, asked,
                                   f.candidates + next, until - next, target);
        if (took == TF_HOLD_RENAMED && resuming) {
            tf_step_close(&own_step);
            continue;
        }
        bool stands = true;
        if (took == TF_HELD && resuming && !f.candidates[next].fallen) {
            status = tf_candidate_stands(&f, &f.candidates[next], false, &stands);
            decide = waits = status == TF_CONTINUE;
            if (!decide) break;
        }
        if (!stands) {
            /* Another branch has changed what a question read meanwhile. */
            tf_step_close(&own_step);
            status = tf_candidates_asked(&f, next, until);
            (void)tf_candidates_in_step(&f, next, until, false);
            decide = waits = status == TF_CONTINUE;
            continue;
        }
        *lost = took == TF_HOLD_RENAMED;
        decide = took == TF_HELD;
        if (took == TF_HOLD_FAILED)
            status = f.effects ? TF_ERROR : TF_FAIL;
        waits = decide && !tf_look_acted(look) &&
            (look->claim || space_claims_any());
        for (size_t i = next; waits && i < until; i++) {
            tf_entries_claim(host, &f.candidates[i].kernel, &look->claim);
            for (size_t r = 0u; r < f.candidates[i].firing_len; r++)
                tf_entries_claim(host, &f.candidates[i].firings[r].entries,
                                 &look->claim);
        }
        if (waits)
            tf_makes_claim(host, target, template_atom, &look->claim);
        waits = waits && tf_step_waits(&own_step, &look->claim, waited);
        if (waits) {
            tf_step_close(&own_step);
            waited = true;
            waits = decide = space_claim_wait(look->claim, asked);
            f.interrupted = !decide && !(asked && space_look_told(asked));
        }
    }
    /* With its spaces held, or with nothing to fire, this is the moment,
     * unless its questions acted: then it is when their step is committed. */
    if (asked && !*lost)
        *lost = !f.interrupted && space_look_told(asked);
    /* What it would take, while its plan is there to tell. */
    if (*lost && looks && !look->step &&
        space_claim_again(&look->claim, &look->own, false))
        tf_plan_claim(host, &f.plan, &look->claim);
    if (decide && !*lost && f.plan.has_parts &&
        !(tf_candidates_in_step(&f, next, until, true) &&
          tf_candidates_in_step(&f, next, until, false))) {
        status = tf_edit_refused(&f, "storage");
        decide = false;
    }
    look->spoilt = false;
    if (decide && !*lost) {
        status = TF_CONTINUE;
        while (next < until && status == TF_CONTINUE) {
            size_t i = next++;
            if (!together && !f.candidates[i].error) {
                size_t acts = f.acts;
                status = tf_candidates_asked(&f, i, i + 1u);
                if (f.acts != acts)
                    (void)tf_candidates_in_step(&f, i, i + 1u, false);
            }
            /* What became of the branches answered before can count for the
             * further ones, whose paths were found before that. */
            if (log && resuming) cetta_read_log_part(log, asked_at, f.candidates[i].path);
            else if (log) cetta_read_log_go(log, f.candidates[i].path);
            if (f.candidates[i].error) {
                f.error = f.candidates[i].error;
                status = TF_ERROR;
                break;
            }
            look->spoilt = look->spoilt || (look->did && f.candidates[i].fallen);
            if (status != TF_CONTINUE || f.candidates[i].fallen)
                continue;
            if (f.plan.has_let && host->program)
                f.knowledge = tf_knowledge(tf_program_space(host));
            bool is_new = true;
            if (f.plan.memory)
                status = tf_candidate_new(&f, &f.candidates[i], &is_new);
            if (status != TF_CONTINUE || !is_new)
                continue;
            look->spoilt = look->did;
            TfFootprint fp = {&f.candidates[i].kernel, f.candidates[i].firings,
                              f.candidates[i].firing_len, f.candidates[i].extension_basis};
            if (i == 0u && f.ready && tf_ready_current(f.ready)) {
                f.admission = f.ready->witnesses ? TF_CALCULUS : TF_HOST;
                f.used_match_receipt = true;
                bool valid = false;
                status = tf_conditions_hold(&f, &fp, &valid);
                if (status == TF_CONTINUE && valid)
                    status = tf_commit(&f, &fp, &f.ready->groups, true, NULL);
                if (status == TF_STOP)
                    cetta_runtime_stats_inc(f.admission == TF_CALCULUS
                        ? CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING
                        : CETTA_RUNTIME_COUNTER_TRANSFORM_HOST_FIRING);
                continue;
            }
            tf_ready_free(&f);
            status = tf_try_commit(&f, &fp);
            if (status == TF_STOP && pending) {
                while (next < f.candidate_len &&
                       f.candidates[next].branch == f.candidates[i].branch)
                    ++next;
            }
        }
    }
    if (status == TF_STOP && target) {
        /* tf:split, then tf:add-all of the atoms the commit admitted
         * (tf_commit), once the readers are released: a comma template gives
         * its parts, the template's own syntax deciding, never an
         * instantiated value.  A make the host still refuses undoes the
         * firing (tf_unmake). */
        Atom *fired = f.answer->expr.elems[1];
        size_t made = 0u;
        for (CettaExprLen r = 0u; r < fired->expr.len && status == TF_STOP; r++) {
            Atom *instance = fired->expr.elems[r];
            CettaExprLen first = destination.split ? 1u : 0u;
            CettaExprLen last = destination.split ? instance->expr.len : 1u;
            for (CettaExprLen k = first; k < last && status == TF_STOP; k++, made++) {
                Atom *part = destination.split ? instance->expr.elems[k] : instance;
                Atom *error = host->add_atom(host->context, destination.space_ref, part);
                if (error) {
                    TfUndone lost = {0}, left = {0};
                    tf_unmake(&f, fired, made, &lost, &left);
                    f.error = lost.len || left.len
                        ? tf_undo_incomplete(&f, error, &lost, &left) : error;
                    status = TF_ERROR;
                }
            }
        }
        if (status == TF_STOP)
            f.answer = destination.count;
    }
    if (publication.held) cetta_guard_section_close(&publication);
    if (f.interrupted)
        status = TF_INTERRUPTED;
    switch (status) {
    case TF_INTERRUPTED:
        outcome = CETTA_TRANSFORM_INTERRUPTED;
        break;
    case TF_STOP:
        *answer_out = f.answer;
        if (host->extension_basis_out) *host->extension_basis_out = f.extension_basis;
        outcome = CETTA_TRANSFORM_FIRED;
        break;
    case TF_CONTINUE:
        outcome = CETTA_TRANSFORM_NONE;
        break;
    case TF_FAIL:
        outcome = f.effects ? CETTA_TRANSFORM_ERROR : CETTA_TRANSFORM_DECLINED;
        break;
    case TF_ERROR:
        outcome = CETTA_TRANSFORM_ERROR;
        break;
    }
    if (outcome == CETTA_TRANSFORM_ERROR) {
        *answer_out = f.error ? atom_deep_copy(a, f.error)
            : atom_symbol(a, "TransformRealizationFailed");
    }
    tf_ready_free(&f);
    /* The run holds what it keeps of them (CettaTransformRun.asked). */
    if (log && log->kept > kept) log->kept = kept;
    if (pending && next < f.candidate_len &&
        (outcome == CETTA_TRANSFORM_FIRED ||
         (outcome == CETTA_TRANSFORM_NONE && resuming) ||
         (outcome == CETTA_TRANSFORM_ERROR && host->dialect == CETTA_TRANSFORM_DIALECT_HE))) {
        *pending = (TfPending){f.plan, f.candidates, f.candidate_len, next,
                               f.read_clock, f.conditions_kept, f.walked, f.known,
                               f.direct, f.visited};
        f.direct = NULL;
        f.candidates = NULL;
        f.candidate_len = 0u;
        f.plan.items = NULL;
    }
    free(f.witnesses);
    /* A question can have a point in a space that the firing does not hold. */
    tf_step_close(&own_step);
    tf_direct_close(f.direct);
    tf_candidates_free(f.candidates, f.candidate_len);
    free(f.entries.items);
    free(f.plan.items);
    bindings_builder_free(&f.builder);
    arena_free(&scratch);
    if (transform_trace()) {
        fprintf(stderr, "[transform] %s ",
                outcome == CETTA_TRANSFORM_FIRED ? "fired" :
                outcome == CETTA_TRANSFORM_NONE ? "none" :
                outcome == CETTA_TRANSFORM_INTERRUPTED ? "interrupted" :
                outcome == CETTA_TRANSFORM_ERROR ? "error" : "declined");
        tf_print_firing(space, sources, template_atom, target);
        fprintf(stderr, " (admission %s) (knowledge per-firing) (fast-path %s) (search %s)\n",
                f.admission == TF_CALCULUS ? "tcalc" : f.admission == TF_HOST ? "host" : "none",
                f.first_valid ? "total-tail" : f.used_match_receipt ? "retained-match" :
                f.used_early_checks ? "early-checks" : "none",
                f.visited ? "visitor" : f.searched ? "tcalc" : f.placed ? "ports" : "none");
    }
    return outcome;
}

/* A firing is one step: where another branch changed what it read before it
 * could act, it reads again, as if it were asked for now, and nothing its
 * questions did in between has happened.  RUN_STEP, where the run holds the
 * spaces of its plan.  SEARCH, when not NULL, looks for candidates: where the
 * firing declines after its questions have acted, *WITHHELD says so, and
 * nothing is done but what SEARCH takes over.  *SPOILT, when not NULL: see
 * TfLook. */
static CettaTransformOutcome tf_fire_execute(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *target,
    const CettaTransformHost *host, const TfPlan *prepared, Atom *selected,
    CettaTransformCandidateCursor **reader, TfPending *pending,
    TfSection *run_step, TfLook *search, const CettaReadMark *asked_at, bool *withheld,
    bool *spoilt, Atom **answer_out) {
    TfLook look = {0};
    for (;;) {
        bool lost;
        CettaTransformOutcome outcome = tf_fire_attempt(
            a, space, sources, template_atom, target, host, prepared, selected,
            reader, pending, run_step, &look, asked_at, &lost, answer_out);
        if (!lost && search && outcome == CETTA_TRANSFORM_NONE &&
            tf_look_acted(&look)) {
            host->steps->take_over(search->step, look.step);
            space_look_settled(false);
            *withheld = true;
        } else if (!lost) {
            lost = !tf_look_commit(&look, template_atom, a, pending, &outcome, answer_out);
        }
        if (!lost) {
            if (search)
                search->did = look.did;
            if (spoilt)
                *spoilt = look.spoilt;
            tf_look_end(&look);
            return outcome;
        }
        if (pending)
            tf_pending_clear(pending);
        tf_look_again(&look);
    }
}

CettaTransformOutcome cetta_transform_step(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *target,
    const CettaTransformHost *host, Atom **answer_out) {
    return tf_fire_execute(a, space, sources, template_atom, target, host,
                           NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, answer_out);
}

CettaTransformOutcome cetta_transform_step_guided(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *guide,
    const CettaTransformHost *host, Atom **answer_out) {
    TfPlanner planner = {host, space};
    TfPlan plan = {0};
    *answer_out = NULL;
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    if (guide && host && host->resolve_space && tf_plan_prepare(&planner, &plan, sources)) {
        plan.full_guide = true;
        outcome = tf_fire_execute(a, space, sources, template_atom, NULL, host,
                                  &plan, guide, NULL, NULL, NULL, NULL, NULL, NULL, NULL, answer_out);
    }
    free(plan.items);
    return outcome;
}

bool cetta_transform_read_pattern(Arena *a, Atom *sources, Atom **pattern) {
    *pattern = NULL;
    if (sources->kind != ATOM_EXPR || sources->expr.len != 2u ||
        !atom_is_symbol(sources->expr.elems[0], "tf:cs")) return false;
    Atom *list = sources->expr.elems[1];
    if (list->kind != ATOM_EXPR) return false;
    CettaExprLen count = list->expr.len;
    if (count > SIZE_MAX / sizeof(Atom *) - 1) return false;
    Atom **parts = arena_alloc(a, (count + 1) * sizeof *parts);
    if (!parts) return false;
    for (CettaExprIndex i = 0; i < count; ++i) {
        Atom *leg = list->expr.elems[i];
        TfMode mode = tf_mode(leg);
        if (mode == TF_MODE_PLAIN) parts[i+1] = leg;
        else if (mode == TF_MODE_READ && leg->expr.len == 2) parts[i+1] = leg->expr.elems[1];
        else return true;
    }
    if (count == 1) *pattern = parts[1];
    else {
        parts[0] = atom_symbol(a, ",");
        if (parts[0]) *pattern = atom_expr(a, parts, count + 1);
    }
    return *pattern != NULL;
}

CettaTransformOutcome cetta_transform_fire(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out) {
    (void)program;
    *answer_out = NULL;
    if (!call || call->kind != ATOM_EXPR ||
        (call->expr.len != 4u && call->expr.len != 5u))
        return CETTA_TRANSFORM_DECLINED;
    Atom **parts = call->expr.elems;
    return cetta_transform_step(a, parts[1], parts[2], parts[3],
        call->expr.len == 5u ? parts[4] : NULL, host, answer_out);
}

/* ── Proposals and guided sources ──────────────────────────────────────── */

static CettaTransformOutcome cetta_transform_propose_cursor(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out);

static bool tf_public_cursor_worthwhile(const TfPlan *plan) {
    const size_t threshold = 64u;
    if (plan->has_bound || plan->has_all || plan->has_let)
        return false;
    size_t product = 1u;
    for (size_t i = 0u; i < plan->len; i++) {
        const TfConjunct *c = &plan->items[i];
        if ((c->kind != TF_READ && c->kind != TF_TAKE) || c->joint ||
            atom_has_vars(c->space_ref) || !c->space)
            return false;
        CETTA_SCOPED_SPACE_READ(counting, c->space);
        size_t frontier = (size_t)space_length64(c->space);
        if (product < threshold) {
            if (frontier == 0u)
                return false;
            if (frontier >= (threshold + product - 1u) / product)
                product = threshold;
            else
                product *= frontier;
        }
    }
    return product >= threshold;
}

/* LOOK reads where the spaces proposed from are not held together; NULL where
 * the caller's look reads already. */
static CettaTransformOutcome cetta_transform_propose_impl(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out, bool allow_cursor,
    const TfPlan *prepared, TfLook *look) {
    (void)program;
    *answer_out = NULL;
    if (!call || call->kind != ATOM_EXPR ||
        call->expr.len != 4u || !host || !host->resolve_space ||
        !host->remove_atom || !host->add_atom || !host->evaluate)
        return CETTA_TRANSFORM_DECLINED;
    Arena scratch;
    arena_init_detached(&scratch);
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    TfFire f = {
        .host = host,
        .scratch = &scratch,
        .answer_arena = a,
        .template_atom = call->expr.elems[3],
        .scope = &scope,
        .propose = true,
        .read_clock = space_prefix_epoch_clock(),
    };
    TfPlanner planner = {host, call->expr.elems[1]};
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    bool use_cursor = false;
    __attribute__((cleanup(tf_step_close))) TfSection moment = {0};
    bool planned = tf_plan_use(&planner, &f.plan, call->expr.elems[2], prepared);
    if (planned && cetta_shared_transition_scope_active() &&
        tf_plan_holds(&f.plan, true)) {
        planned = tf_plan_hold(&moment, &planner, &f.plan, true, NULL, NULL,
                               &scratch) == TF_HELD;
    } else if (planned && look) {
        bool looks = false;
        planned = tf_look_read(look, host, f.plan.has_let, &looks);
        if (!planned)
            outcome = CETTA_TRANSFORM_INTERRUPTED;
        else if (looks)
            planned = tf_plan_resolve(&planner, &f.plan);
    }
    if (planned && bindings_builder_init(&f.builder, host->environment)) {
        use_cursor = allow_cursor && tf_public_cursor_worthwhile(&f.plan);
        if (!use_cursor) {
            TfStatus status = tf_search(&f, 0u);
            if (f.interrupted) {
                outcome = CETTA_TRANSFORM_INTERRUPTED;
            } else if (status == TF_CONTINUE) {
                *answer_out = tf_proposal_list(&f);
                outcome = *answer_out ? CETTA_TRANSFORM_FIRED
                                      : (f.effects ? CETTA_TRANSFORM_ERROR
                                                   : CETTA_TRANSFORM_DECLINED);
            } else if (status == TF_ERROR || f.effects) {
                outcome = CETTA_TRANSFORM_ERROR;
            }
            if (outcome == CETTA_TRANSFORM_ERROR && !*answer_out)
                *answer_out = f.error ? atom_deep_copy(a, f.error)
                    : atom_symbol(a, "TransformRealizationFailed");
        }
        bindings_builder_free(&f.builder);
    }
    free(f.proposals);
    free(f.entries.items);
    free(f.plan.items);
    arena_free(&scratch);
    if (use_cursor)
        return cetta_transform_propose_cursor(program, a, call, host, answer_out);
    if (transform_trace()) {
        fprintf(stderr, "[transform] proposals %s ",
                outcome == CETTA_TRANSFORM_FIRED ? "made" :
                outcome == CETTA_TRANSFORM_INTERRUPTED ? "interrupted" :
                outcome == CETTA_TRANSFORM_ERROR ? "error" : "declined");
        atom_print(call, stderr);
        fprintf(stderr, "\n");
    }
    return outcome;
}

static CettaTransformOutcome tf_propose_at_once(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out, bool allow_cursor) {
    TfLook look = {0};
    Atom *source = call && call->kind == ATOM_EXPR && call->expr.len == 4u
        ? call->expr.elems[3] : call;
    for (;;) {
        CettaTransformOutcome outcome = cetta_transform_propose_impl(
            program, a, call, host, answer_out, allow_cursor, NULL, &look);
        if (!tf_look_changed(&look, outcome == CETTA_TRANSFORM_INTERRUPTED) &&
            tf_look_commit(&look, source, a, NULL, &outcome, answer_out)) {
            tf_look_end(&look);
            return outcome;
        }
        tf_look_again(&look);
    }
}

CettaTransformOutcome cetta_transform_propose_eager(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out) {
    return tf_propose_at_once(program, a, call, host, answer_out, false);
}

/* Public proposals are still a materialized bag.  Large eligible frontiers
 * use the same resumable producer as first demand, with this collector as
 * their all-demand consumer.  Tiny products keep the cheaper eager collector;
 * every other source keeps the established walker. */
static CettaTransformOutcome cetta_transform_propose_cursor(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out) {
    if (answer_out)
        *answer_out = NULL;
    CettaTransformCandidateCursor *cursor = NULL;
    if (!answer_out ||
        !cetta_transform_candidate_cursor_open(program, a, call, host, &cursor))
        return cetta_transform_propose_eager(program, a, call, host, answer_out);
    Atom **items = NULL;
    size_t len = 0u, cap = 0u;
    CettaTransformOutcome outcome = CETTA_TRANSFORM_NONE;
    for (;;) {
        Atom *proposal = NULL;
        outcome = cetta_transform_candidate_cursor_next(cursor, &proposal);
        if (outcome != CETTA_TRANSFORM_FIRED)
            break;
        if (len == cap) {
            size_t next = cap ? cap * 2u : 8u;
            Atom **grown = cetta_realloc(items, next * sizeof(*grown));
            if (!grown) {
                outcome = CETTA_TRANSFORM_DECLINED;
                break;
            }
            items = grown;
            cap = next;
        }
        items[len++] = proposal;
    }
    if (outcome == CETTA_TRANSFORM_DECLINED) {
        /* Proposal production has no logical effect.  An allocation or route
         * refusal may therefore use the general eager walker exactly once. */
        free(items);
        cetta_transform_candidate_cursor_close(cursor);
        return cetta_transform_propose_eager(program, a, call, host, answer_out);
    }
    if (outcome == CETTA_TRANSFORM_NONE) {
        *answer_out = atom_expr(a, items, (CettaExprLen)len);
        outcome = *answer_out ? CETTA_TRANSFORM_FIRED : CETTA_TRANSFORM_DECLINED;
    } else if (outcome == CETTA_TRANSFORM_ERROR) {
        *answer_out = atom_symbol(a, "TransformRealizationFailed");
    }
    free(items);
    cetta_transform_candidate_cursor_close(cursor);
    if (transform_trace()) {
        fprintf(stderr, "[transform] proposals %s ",
                outcome == CETTA_TRANSFORM_FIRED ? "made" :
                outcome == CETTA_TRANSFORM_INTERRUPTED ? "interrupted" :
                outcome == CETTA_TRANSFORM_ERROR ? "error" : "declined");
        atom_print(call, stderr);
        fprintf(stderr, " ; cursor collected %zu\n", len);
    }
    return outcome;
}

CettaTransformOutcome cetta_transform_propose(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out) {
    return tf_propose_at_once(program, a, call, host, answer_out,
                              !transform_cursor_reference());
}

/* tf:locate-in: the pattern of a read, take or unique conjunct. */
static Atom *tf_locate_in(Atom *c) {
    TfMode mode = tf_mode(c);
    if (mode == TF_MODE_PLAIN)
        return c;
    if (mode == TF_MODE_UNIQUE)
        return c->expr.len >= 2u ? tf_locate_in(c->expr.elems[1]) : NULL;
    if (c->expr.len == 3u)
        return c->expr.elems[2];
    return c->expr.len >= 2u ? c->expr.elems[1] : NULL;
}

/* ── A whole transform, collected ──────────────────────────────────────── */

typedef struct {
    Atom **items;
    size_t len, cap;
    Atom *invalid_source;
} TfAtoms;

static bool tf_atoms_push(TfAtoms *xs, Atom *x) {
    if (!x)
        return false;
    if (xs->len == xs->cap) {
        size_t cap = xs->cap ? xs->cap * 2u : 16u;
        Atom **items = cetta_realloc(xs->items, cap * sizeof(*items));
        if (!items)
            return false;
        xs->items = items;
        xs->cap = cap;
    }
    xs->items[xs->len++] = x;
    return true;
}

/* tf:conjuncts */
static void tf_conjuncts(Atom *sources, Atom ***items, size_t *len) {
    if (sources->kind == ATOM_EXPR && sources->expr.len == 0u) {
        *items = NULL;
        *len = 0u;
    } else if (tf_is_comma(sources)) {
        *items = sources->expr.elems + 1u;
        *len = (size_t)sources->expr.len - 1u;
    } else {
        *items = NULL;
        *len = 1u;
    }
}

static bool tf_normalize(Arena *a, Atom **cs, size_t len, Atom *one, TfAtoms *out);

/* tf:normal-conjunct, appended to OUT. */
static bool tf_normal_conjunct(Arena *a, Atom *c, TfAtoms *out) {
    if (tf_is_comma(c))
        return tf_normalize(a, c->expr.elems + 1u, (size_t)c->expr.len - 1u,
                            NULL, out);
    TfMode mode = tf_mode(c);
    bool valid_arity = mode == TF_MODE_PLAIN ||
        ((mode == TF_MODE_READ || mode == TF_MODE_TAKE || mode == TF_MODE_ABSENT)
            ? c->expr.len == 2u || c->expr.len == 3u
            : (mode == TF_MODE_ALL || mode == TF_MODE_ONCE || mode == TF_MODE_UNIQUE)
                ? c->expr.len == 2u
                : c->expr.len == (mode == TF_MODE_LET_FIRST ? 4u : 3u));
    if (!valid_arity) {
        out->invalid_source = c;
        return false;
    }
    if (mode == TF_MODE_READ || mode == TF_MODE_TAKE) {
        Atom *p = tf_locate_in(c);
        if (!p)
            return false;
        if (!tf_is_comma(p))
            return tf_atoms_push(out, c);
        /* tf:accesses: the conjunct's access of each part */
        for (CettaExprLen i = 1u; i < p->expr.len; i++) {
            Atom *access;
            if (c->expr.len == 3u) {
                Atom *parts[3] = {c->expr.elems[0], c->expr.elems[1],
                                  p->expr.elems[i]};
                access = atom_expr(a, parts, 3u);
            } else {
                Atom *parts[2] = {c->expr.elems[0], p->expr.elems[i]};
                access = atom_expr(a, parts, 2u);
            }
            if (!access || !tf_normal_conjunct(a, access, out))
                return false;
        }
        return true;
    }
    if (mode == TF_MODE_ALL || mode == TF_MODE_ONCE) {
        if (c->expr.len < 2u)
            return false;
        Atom **inner;
        size_t inner_len;
        tf_conjuncts(c->expr.elems[1], &inner, &inner_len);
        TfAtoms body = {0};
        bool ok = tf_normalize(a, inner, inner_len, c->expr.elems[1], &body);
        Atom *wrapped = NULL;
        if (ok && body.len == 0u) {
            wrapped = atom_expr(a, NULL, 0u);
        } else if (ok) {
            Atom **parts = arena_alloc(a, sizeof(Atom *) * (body.len + 1u));
            if (parts) {
                parts[0] = atom_symbol(a, ",");
                memcpy(parts + 1u, body.items, body.len * sizeof(Atom *));
                wrapped = atom_expr(a, parts, (CettaExprLen)(body.len + 1u));
            }
        }
        if (!ok)
            out->invalid_source = body.invalid_source;
        free(body.items);
        Atom *made[2] = {c->expr.elems[0], wrapped};
        return wrapped && tf_atoms_push(out, atom_expr(a, made, 2u));
    }
    return tf_atoms_push(out, c);
}

/* tf:normalize of CS (or of the one conjunct ONE when CS is NULL). */
static bool tf_normalize(Arena *a, Atom **cs, size_t len, Atom *one, TfAtoms *out) {
    for (size_t i = 0u; i < len; i++)
        if (!tf_normal_conjunct(a, cs ? cs[i] : one, out))
            return false;
    return true;
}

static bool tf_vars_hold(const TfAtoms *vars, const Atom *v) {
    for (size_t i = 0u; i < vars->len; i++)
        if (var_id_eq(vars->items[i]->var_id, v->var_id))
            return true;
    return false;
}

/* tf:vars */
static bool tf_vars(Atom *e, TfAtoms *vars) {
    if (e->kind == ATOM_VAR)
        return tf_vars_hold(vars, e) || tf_atoms_push(vars, e);
    if (e->kind == ATOM_EXPR && atom_has_vars(e))
        for (CettaExprLen i = 0u; i < e->expr.len; i++)
            if (!tf_vars(e->expr.elems[i], vars))
                return false;
    return true;
}

/* tf:source-vars */
static bool tf_source_vars(Atom **cs, size_t len, TfAtoms *vars, bool *relational) {
    for (size_t i = 0u; i < len; i++) {
        Atom *c = cs[i];
        TfMode mode = tf_mode(c);
        if (mode == TF_MODE_LET || mode == TF_MODE_LET_FIRST) {
            bool guided = mode == TF_MODE_LET_FIRST;
            if (c->expr.len != (guided ? 4u : 3u) ||
                !tf_vars(c->expr.elems[guided ? 2u : 1u], vars))
                return false;
            if (!guided && c->expr.elems[1]->kind == ATOM_EXPR &&
                c->expr.elems[1]->expr.len)
                *relational = true;
        } else if (mode == TF_MODE_ALL || mode == TF_MODE_ONCE) {
            Atom **inner;
            size_t inner_len;
            tf_conjuncts(c->expr.elems[1], &inner, &inner_len);
            if (!tf_source_vars(inner ? inner : &c->expr.elems[1], inner_len, vars, relational))
                return false;
        } else if (!tf_vars(c, vars)) {
            return false;
        }
    }
    return true;
}

Atom *cetta_transform_bind_code(Arena *a, Atom *parameters,
                                 Atom *values, Atom *body) {
    if (!a || !parameters || !values || !body ||
        parameters->kind != ATOM_EXPR || values->kind != ATOM_EXPR ||
        parameters->expr.len != values->expr.len)
        return NULL;
    if (parameters->expr.len == 0u)
        return body;
    Atom *pair = atom_expr2(a, parameters, body);
    Atom *renamed = pair ? rename_vars_only(a, pair, parameters) : NULL;
    if (!renamed || renamed->kind != ATOM_EXPR || renamed->expr.len != 2u)
        return NULL;
    Atom *formals = renamed->expr.elems[0];
    Atom *result = renamed->expr.elems[1];
    if (formals->kind != ATOM_EXPR || formals->expr.len != parameters->expr.len)
        return NULL;
    if (result == body)
        return body;
    for (CettaExprIndex i = parameters->expr.len; i-- > 0u;) {
        if (formals->expr.elems[i]->kind != ATOM_VAR)
            return NULL;
        Atom *quoted = atom_expr2(a, atom_symbol(a, "quote"), values->expr.elems[i]);
        Atom *parts[] = {atom_symbol(a, "let"), formals->expr.elems[i], quoted, result};
        result = quoted ? atom_expr(a, parts, 4u) : NULL;
        if (!result)
            return NULL;
    }
    return result;
}

/* Source values enter through fresh binding positions, leaving raw data
 * arguments and explicit quote forms unchanged inside the code. */
static Atom *tf_protect(Arena *a, const TfAtoms *vars, Atom *e) {
    if (!atom_has_vars(e) || vars->len == 0u)
        return e;
    Atom *parameters = atom_expr(a, vars->items, (CettaExprLen)vars->len);
    return parameters ? cetta_transform_bind_code(a, parameters, parameters, e) : NULL;
}

static Atom *tf_protect_template(Arena *a, const TfAtoms *vars, Atom *e) {
    if (!tf_is_comma(e))
        return tf_protect(a, vars, e);
    Atom **parts = arena_alloc(a, sizeof(*parts) * (size_t)e->expr.len);
    if (!parts)
        return NULL;
    parts[0] = e->expr.elems[0];
    for (CettaExprLen i = 1u; i < e->expr.len; i++)
        if (!(parts[i] = tf_protect(a, vars, e->expr.elems[i])))
            return NULL;
    return atom_expr(a, parts, e->expr.len);
}

/* PeTTa evaluates both operands of an ordinary let. For a compound
 * left operand, use that relation as the question, returning True per
 * solution. Its two instantiated operands then travel together through
 * the existing answer selection. A bound evaluator needs no quoting. */
static bool tf_protect_lets(Arena *a, const TfAtoms *vars, Atom **cs, size_t len,
                            TfAtoms *out) {
    for (size_t i = 0u; i < len; i++) {
        Atom *c = cs[i];
        TfMode mode = tf_mode(c);
        if (mode == TF_MODE_LET || mode == TF_MODE_LET_FIRST) {
            CettaExprLen count = mode == TF_MODE_LET_FIRST ? 4u : 3u;
            Atom *parts[4];
            memcpy(parts, c->expr.elems, sizeof(Atom *) * (size_t)count);
            if (mode == TF_MODE_LET && parts[1]->kind == ATOM_EXPR && parts[1]->expr.len) {
                Atom *yes = atom_true(a);
                Atom *ask[4] = {parts[0], parts[1], parts[2], yes};
                parts[1] = yes;
                parts[2] = yes ? atom_expr(a, ask, 4u) : NULL;
                if (!parts[2])
                    return false;
            }
            if (vars)
                parts[count - 1u] = tf_protect(a, vars, parts[count - 1u]);
            if (!parts[count - 1u] || !tf_atoms_push(out, atom_expr(a, parts, count)))
                return false;
        } else if (mode == TF_MODE_ALL || mode == TF_MODE_ONCE) {
            Atom **inner;
            size_t inner_len;
            tf_conjuncts(c->expr.elems[1], &inner, &inner_len);
            TfAtoms body = {0};
            bool ok = tf_protect_lets(a, vars, inner ? inner : &c->expr.elems[1],
                                      inner_len, &body);
            Atom **parts = ok ? arena_alloc(a, sizeof(Atom *) * (body.len + 1u)) : NULL;
            Atom *wrapped = NULL;
            if (parts) {
                parts[0] = atom_symbol(a, ",");
                memcpy(parts + 1u, body.items, body.len * sizeof(Atom *));
                wrapped = atom_expr(a, parts, (CettaExprLen)(body.len + 1u));
            }
            free(body.items);
            Atom *made[2] = {c->expr.elems[0], wrapped};
            if (!wrapped || !tf_atoms_push(out, atom_expr(a, made, 2u)))
                return false;
        } else if (!tf_atoms_push(out, c)) {
            return false;
        }
    }
    return true;
}

static Atom *tf_call3(Arena *a, const char *head, Atom *x, Atom *y, Atom *z) {
    Atom *parts[4] = {atom_symbol(a, head), x, y, z};
    return atom_expr(a, parts, 4u);
}

/* A transform with reads and conditions only, no take, `all` or `once`, and
 * no `let` but tests of integers that follow its reads and that a join can
 * make as it joins (the host's guard_filter): no branch changes the store
 * and no code runs, so every kernel match the tests pass fires on the store
 * at the call and answers its instance, which is match's bag of answers.
 * DECLINED, having read nothing, otherwise. */
/* In an ordinary match every leg is a data pattern, including patterns
 * headed by the name of a transform operation. Build the same read plan
 * directly without writing and decoding intermediate (read P) syntax. */
static bool tf_plan_match(const TfPlanner *planner, TfPlan *plan, Atom *pattern) {
    bool joint = tf_is_comma(pattern);
    size_t count = joint ? (size_t)pattern->expr.len - 1u : 1u;
    if (count == 0u || count > TF_NATIVE_LEGS)
        return false;
    plan->default_space = planner->default_space;
    TfConjunct leg = {.kind = TF_READ, .access = TF_READ, .pattern = pattern,
                      .space_ref = planner->default_space};
    if (!tf_resolve(planner, &leg))
        return false;
    for (size_t i = 0u; i < count; i++) {
        leg.pattern = joint ? pattern->expr.elems[i + 1u] : pattern;
        if (tf_is_comma(leg.pattern) || !tf_plan_push(plan, leg))
            return false;
    }
    return true;
}

static CettaTransformOutcome tf_reads_only_attempt(
    const CettaTransformHost *host, Arena *a, Atom *space, Atom *conjuncts,
    Atom *pattern, Atom *template_atom, CettaStepReads mode, bool count_only,
    bool request_protocol, CettaLook *look,
    bool *protocol_used, const char **search, Atom **collection_out, uint64_t *count_out) {
    if (protocol_used) *protocol_used = false;
    bool bag = mode != CETTA_STEP_READS_ORDERED;
    Arena scratch;
    arena_init_detached(&scratch);
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    TfAnswers answers = {.count_only = count_only, .protocol = request_protocol &&
        host->decide_firing && (!host->spend || host->spend_poll_only)};
    TfFire f = {
        .host = host,
        .scratch = &scratch,
        .answer_arena = a,
        .template_atom = template_atom,
        .scope = &scope,
        .reads_answers = &answers,
        .bag = bag,
        .read_clock = space_prefix_epoch_clock(),
    };
    TfPlanner planner = {host, space};
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    bool planned = pattern ? tf_plan_match(&planner, &f.plan, pattern)
        : tf_plan_list(&planner, &f.plan, conjuncts->expr.elems,
                       conjuncts->expr.len);
    bool reads = planned && !f.plan.has_bound;
    for (size_t i = 0u; reads && i < f.plan.len; i++)
        reads = f.plan.items[i].access != TF_TAKE &&
                f.plan.items[i].kind != TF_TAKE;
    /* The reads first, then the lets, each a test the join makes. */
    size_t read_len = 0u;
    while (reads && read_len < f.plan.len &&
           f.plan.items[read_len].kind != TF_LET)
        read_len++;
    CettaNativeQueryFilter filters[CETTA_NATIVE_QUERY_FILTERS];
    size_t tested = 0u;
    bool guarded = reads && f.plan.has_let;
    if (guarded) {
        bool tests = host->guard_filter != NULL &&
            f.plan.len - read_len <= CETTA_NATIVE_QUERY_FILTERS;
        for (size_t i = read_len; tests && i < f.plan.len; i++) {
            const TfConjunct *c = &f.plan.items[i];
            tests = c->kind == TF_LET &&
                host->guard_filter(host->context, &scratch, c->pattern,
                                   c->expression, &filters[tested]);
            if (tests)
                tested++;
        }
        /* A let that runs code is no read: the caller proposes and fires. */
        if (!tests)
            reads = false;
    }
    /* No code runs from here on: the answers are those of one moment. */
    __attribute__((cleanup(tf_step_close))) TfSection step = {0};
    if (reads && cetta_shared_transition_scope_active()) {
        if (guarded ? !tf_plan_waits(&f.plan, f.plan.len)
                    : tf_plan_holds(&f.plan, false)) {
            reads = tf_plan_hold(&step, &planner, &f.plan, false, NULL, NULL,
                                 &scratch) == TF_HELD;
        } else {
            space_look_read(look);
            reads = tf_plan_resolve(&planner, &f.plan);
        }
    }
    /* Reads alone, every one a leg the engine joins: the engine collects
     * the template's instances directly. */
    bool legs = reads && bag && read_len != 0u &&
        read_len <= TF_NATIVE_LEGS && !tf_is_comma(template_atom);
    Space *spaces[TF_NATIVE_LEGS];
    Atom *patterns[TF_NATIVE_LEGS];
    for (size_t i = 0u; legs && i < read_len; i++) {
        legs = f.plan.items[i].kind == TF_READ && f.plan.items[i].space &&
               !f.plan.items[i].part &&
               tf_native_leg_pattern(f.plan.items[i].pattern);
        if (legs) {
            spaces[i] = f.plan.items[i].space;
            patterns[i] = f.plan.items[i].pattern;
        }
    }
    if (legs) {
        Atom *found = NULL;
        bool failed = false;
        /* The engine builds the answers in the caller's arena. */
        f.scratch = a;
        bool collected = tf_native_collect(&f, spaces, patterns, read_len,
                                           template_atom, filters, tested,
                                           request_protocol, protocol_used,
                                           &found, count_only ? count_out : NULL,
                                           &failed);
        f.scratch = &scratch;
        if (collected && failed && f.error) {
            *collection_out = f.error;
            free(f.plan.items);
            arena_free(&scratch);
            return CETTA_TRANSFORM_ERROR;
        }
        if (collected && !failed) {
            *collection_out = found;
            if (!count_only)
                *count_out = found->expr.len;
            free(f.plan.items);
            arena_free(&scratch);
            return CETTA_TRANSFORM_FIRED;
        }
    }
    /* Tests the join declined (a value that is no integer, say) are code
     * for the evaluator: the caller's route, not the walk below. */
    if (reads && !guarded && mode != CETTA_STEP_READS_ENGINE &&
        bindings_builder_init(&f.builder, host->environment)) {
        f.conditions_asked_again = answers.protocol;
        f.borrow_match = answers.protocol && cetta_transform_tcalc_receipts() && !host->spend;
        for (size_t i = 0u; f.borrow_match && i < f.plan.len; ++i)
            f.borrow_match = f.plan.items[i].kind == TF_READ && !f.plan.items[i].part &&
                             !f.plan.items[i].joint;
        TfStatus status = tf_search(&f, 0u);
        if (search) *search = f.visited ? "visitor" : "ports";
        /* An atom holding variables is renamed in this step's frame: an answer
         * holding one would outlive its names, so the caller reads it. */
        if (answers.open_result && status == TF_CONTINUE)
            status = TF_FAIL;
        for (size_t i = 0u; !count_only && status == TF_CONTINUE && i < answers.len; i++)
            if (atom_has_vars(answers.items[i]))
                status = TF_FAIL;
        if (f.interrupted) {
            outcome = CETTA_TRANSFORM_INTERRUPTED;
        } else if (status == TF_ERROR && f.error) {
            *collection_out = atom_deep_copy(a, f.error);
            outcome = CETTA_TRANSFORM_ERROR;
        } else if (status == TF_CONTINUE) {
            if (protocol_used) *protocol_used = answers.protocol;
            if (!count_only)
                *collection_out = atom_expr(a, answers.items, (CettaExprLen)answers.len);
            *count_out = answers.len;
            outcome = count_only || *collection_out ? CETTA_TRANSFORM_FIRED
                                      : CETTA_TRANSFORM_DECLINED;
        }
        bindings_builder_free(&f.builder);
    }
    free(answers.items);
    free(f.witnesses);
    free(f.entries.items);
    free(f.plan.items);
    arena_free(&scratch);
    return outcome;
}

static CettaTransformOutcome tf_reads_only_collect(
    const CettaTransformHost *host, Arena *a, Atom *space, Atom *conjuncts,
    Atom *pattern, Atom *template_atom, CettaStepReads mode, bool count_only,
    bool request_protocol,
    bool *protocol_used, const char **search, Atom **collection_out, uint64_t *count_out) {
    CettaClaim *claim = NULL;
    for (;;) {
        CettaLook look = {.claim = claim};
        CettaTransformOutcome outcome = tf_reads_only_attempt(
            host, a, space, conjuncts, pattern, template_atom, mode, count_only,
            request_protocol, &look, protocol_used, search, collection_out, count_out);
        if (!tf_look_lost(&look, outcome == CETTA_TRANSFORM_INTERRUPTED, &claim))
            return outcome;
    }
}

CettaTransformOutcome cetta_transform_reads(
    const CettaTransformHost *host, Arena *a, Atom *space, Atom *pattern,
    Atom *template_atom, CettaStepReads mode, bool count_only, Atom **collection_out,
    uint64_t *count_out) {
    *collection_out = NULL;
    *count_out = 0u;
    if (!host || !space || !pattern ||
        !template_atom)
        return CETTA_TRANSFORM_DECLINED;
    CettaTransformOutcome outcome = tf_reads_only_collect(host, a, space, NULL,
        pattern, template_atom, mode, count_only, false, NULL, NULL, collection_out, count_out);
    if (transform_trace() && outcome == CETTA_TRANSFORM_FIRED)
        fprintf(stderr, "[step] match reads: %llu answers\n",
                (unsigned long long)*count_out);
    return outcome;
}

bool cetta_transform_sources_take_parts(const Atom *sources) {
    if (!sources || sources->kind != ATOM_EXPR || sources->expr.len == 0u)
        return false;
    if (tf_is_comma((Atom *)sources)) {
        for (CettaExprLen i = 1u; i < sources->expr.len; i++)
            if (cetta_transform_sources_take_parts(sources->expr.elems[i]))
                return true;
        return false;
    }
    TfMode mode = tf_mode((Atom *)sources);
    if (mode == TF_MODE_ONCE || mode == TF_MODE_ALL)
        return sources->expr.len == 2u &&
               cetta_transform_sources_take_parts(sources->expr.elems[1]);
    if (mode != TF_MODE_TAKE || sources->expr.len < 2u || sources->expr.len > 3u)
        return false;
    const Atom *p = sources->expr.elems[sources->expr.len - 1u];
    if (!tf_is_comma((Atom *)p))
        return tf_part_match_pattern(p);
    for (CettaExprLen i = 1u; i < p->expr.len; i++)
        if (tf_part_match_pattern(p->expr.elems[i]))
            return true;
    return false;
}

bool cetta_transform_sources_take(const Atom *sources) {
    if (!sources || sources->kind != ATOM_EXPR || sources->expr.len == 0u)
        return false;
    TfMode mode = tf_mode((Atom *)sources);
    if (mode == TF_MODE_TAKE)
        return true;
    if (!tf_is_comma((Atom *)sources) && mode != TF_MODE_ONCE && mode != TF_MODE_ALL &&
        mode != TF_MODE_UNIQUE && mode != TF_MODE_COLLECT)
        return false;
    for (CettaExprLen i = 1u; i < sources->expr.len; i++)
        if (cetta_transform_sources_take(sources->expr.elems[i]))
            return true;
    return false;
}

Atom *cetta_transform_malformed_source(Arena *work, Atom *sources) {
    Atom **cs;
    size_t cs_len;
    tf_conjuncts(sources, &cs, &cs_len);
    TfAtoms plain = {0};
    bool ok = tf_normalize(work, cs, cs_len, sources, &plain);
    free(plain.items);
    return ok ? NULL : plain.invalid_source;
}

bool cetta_transform_prepare(Arena *work, Atom *sources, Atom *template_atom,
                             CettaTransformDialect dialect, bool caller,
                             bool bound_code, Atom **parameters_out,
                             Atom **conjuncts_out, Atom **template_out,
                             Atom **error_out) {
    *error_out = NULL;
    *conjuncts_out = NULL;
    *template_out = NULL;
    if (parameters_out)
        *parameters_out = NULL;
    if (!work || !sources || !template_atom)
        return false;
    Atom **cs;
    size_t cs_len;
    tf_conjuncts(sources, &cs, &cs_len);
    TfAtoms plain = {0}, vars = {0}, protected_cs = {0};
    bool ok = tf_normalize(work, cs, cs_len, sources, &plain);
    Atom **items = plain.items;
    size_t len = plain.len;
    Atom *instance = template_atom;
    if (ok && dialect == CETTA_TRANSFORM_DIALECT_PETTA) {
        bool relational = false;
        ok = tf_source_vars(plain.items, plain.len, &vars, &relational);
        /* Bound code reads source values through its environment. Quote
         * syntax inserted into a raw argument would become stored data. */
        if (ok && (!bound_code || relational)) {
            ok = tf_protect_lets(work, bound_code ? NULL : &vars,
                                 plain.items, plain.len, &protected_cs);
            items = protected_cs.items;
            len = protected_cs.len;
        }
        if (ok && caller) {
            instance = tf_protect_template(work, &vars, template_atom);
            if (parameters_out && instance && instance != template_atom &&
                !tf_is_comma(template_atom))
                *parameters_out = atom_expr(work, vars.items, (CettaExprLen)vars.len);
        }
    }
    Atom *listed = ok ? atom_expr(work, items, (CettaExprLen)len) : NULL;
    if (listed && dialect == CETTA_TRANSFORM_DIALECT_HE) {
        Atom *parts[2] = {atom_symbol(work, "tf:cs"), listed};
        listed = atom_expr(work, parts, 2u);
    }
    if (!ok && plain.invalid_source && dialect == CETTA_TRANSFORM_DIALECT_HE)
        *error_out = atom_error(work, atom_deep_copy(work, plain.invalid_source),
                                atom_symbol(work, "MalformedTransformSource"));
    free(plain.items);
    free(vars.items);
    free(protected_cs.items);
    if (!listed || !instance)
        return false;
    *conjuncts_out = listed;
    *template_out = instance;
    return true;
}

/* What cetta_transform_keep_values reads the variables around a call with. */
typedef struct {
    Arena *arena;
    Bindings *given;      /* those of tf_written */
    Atom *(*read)(void *context, Atom *variable);
    void *context;
} TfAround;

/* ATOM as it was written, which PLAN tells: where the value of a variable has been put
 * already, and it is an expression, a new variable stands, which GIVEN binds to it.  Such a
 * place has a plan without children; a list or a function that is written there has them. */
static Atom *tf_written(Arena *a, Atom *atom, const PettaPlanNode *plan, Bindings *given) {
    if (!plan || atom->kind != ATOM_EXPR || atom->expr.len == 0u)
        return atom;
    if (plan->role == PETTA_PLAN_VALUE && plan->child_count != atom->expr.len) {
        Atom *variable = atom_var_with_id(a, "v", fresh_var_id());
        return variable && bindings_add_var(given, variable, atom) ? variable : NULL;
    }
    if (plan->child_count != atom->expr.len || atom_is_list_form(atom))
        return atom;
    Atom **parts = NULL;
    for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
        Atom *part = tf_written(a, atom->expr.elems[i], &plan->children[i], given);
        if (part && part != atom->expr.elems[i] && !parts) {
            parts = arena_alloc(a, sizeof(*parts) * (size_t)atom->expr.len);
            if (parts)
                memcpy(parts, atom->expr.elems, sizeof(*parts) * (size_t)atom->expr.len);
        }
        if (!part || (part != atom->expr.elems[i] && !parts))
            return NULL;
        if (parts)
            parts[i] = part;
    }
    return parts ? atom_expr(a, parts, atom->expr.len) : atom;
}

static Atom *tf_around(const TfAround *around, Atom *variable) {
    Atom *value = bindings_apply_if_vars(around->given, around->arena, variable);
    return value == variable ? around->read(around->context, variable) : value;
}

/* The variables that hold an expression, of what CODE runs.  What it quotes it
 * doesn't run. */
static bool tf_held_vars(const TfAround *around, Atom *code, TfAtoms *held) {
    if (code->kind == ATOM_VAR) {
        Atom *value = tf_vars_hold(held, code) ? code : tf_around(around, code);
        return value && (value->kind != ATOM_EXPR || value->expr.len == 0u ||
                         tf_atoms_push(held, code));
    }
    if (code->kind != ATOM_EXPR || !atom_has_vars(code) ||
        (code->expr.len == 2u && atom_head_symbol_id(code) == g_builtin_syms.quote))
        return true;
    for (CettaExprIndex i = 0u; i < code->expr.len; i++)
        if (!tf_held_vars(around, code->expr.elems[i], held))
            return false;
    return true;
}

/* CODE under a let for each variable that holds an expression.  The variables of the lets
 * are new ones, not renamed: a frame tells its own by their names without their scope. */
static Atom *tf_keep_code(const TfAround *around, Atom *code) {
    Arena *a = around->arena;
    TfAtoms held = {0};
    Atom *kept = tf_held_vars(around, code, &held) ? code : NULL;
    Bindings own;
    bindings_init(&own);
    for (size_t i = 0u; kept && i < held.len; i++) {
        Atom *variable = atom_var_with_id(a, "v", fresh_var_id());
        if (!variable || !bindings_add_var(&own, held.items[i], variable))
            kept = NULL;
    }
    if (kept && held.len)
        kept = bindings_apply(&own, a, code);
    for (size_t i = held.len; kept && i-- > 0u;) {
        Atom *variable = bindings_apply(&own, a, held.items[i]);
        Atom *value = atom_expr2(a, atom_symbol(a, "quote"), held.items[i]);
        Atom *parts[] = {atom_symbol(a, "let"), variable, value, kept};
        kept = variable && value ? atom_expr(a, parts, 4u) : NULL;
    }
    bindings_free(&own);
    free(held.items);
    return kept;
}

/* EXPRESSION with PART in the place AT; itself where that is there already, and NULL
 * where either is missing. */
static Atom *tf_with(Arena *a, Atom *expression, CettaExprIndex at, Atom *part) {
    if (!expression || !part || expression->expr.elems[at] == part)
        return part ? expression : NULL;
    Atom **parts = arena_alloc(a, sizeof(*parts) * (size_t)expression->expr.len);
    if (!parts)
        return NULL;
    memcpy(parts, expression->expr.elems, sizeof(*parts) * (size_t)expression->expr.len);
    parts[at] = part;
    return atom_expr(a, parts, expression->expr.len);
}

/* A source reads patterns; only the question of a let runs, and so does its left side
 * where that is an expression (tf_protect_lets). */
static Atom *tf_keep_source(const TfAround *around, Atom *source) {
    TfMode mode = tf_mode(source);
    CettaExprLen len = source->kind == ATOM_EXPR ? source->expr.len : 0u;
    Atom *kept = source;
    if (tf_is_comma(source) || mode == TF_MODE_ALL || mode == TF_MODE_ONCE) {
        for (CettaExprIndex i = 1u; kept && i < len; i++)
            kept = tf_with(around->arena, kept, i,
                           tf_keep_source(around, source->expr.elems[i]));
    } else if ((mode == TF_MODE_LET && len == 3u) || (mode == TF_MODE_LET_FIRST && len == 4u)) {
        kept = tf_with(around->arena, kept, len - 1u,
                       tf_keep_code(around, source->expr.elems[len - 1u]));
        if (kept && mode == TF_MODE_LET && source->expr.elems[1]->kind == ATOM_EXPR)
            kept = tf_with(around->arena, kept, 1u,
                           tf_keep_code(around, source->expr.elems[1]));
    }
    return kept;
}

/* A template that goes to a space, to a function or into a part is data. */
static Atom *tf_keep_firing(const TfAround *around, Atom *firing) {
    Arena *a = around->arena;
    SymbolId head = atom_head_symbol_id(firing);
    CettaExprLen len = firing->kind == ATOM_EXPR ? firing->expr.len : 0u;
    Atom *kept = firing;
    if (len == 2u && head == g_builtin_syms.quote)
        return tf_with(a, firing, 1u, tf_keep_firing(around, firing->expr.elems[1]));
    if (head == cetta_transform_name_id(CETTA_TRANSFORM_NAME_CHOOSE)) {
        for (CettaExprIndex i = 1u; kept && i < len; i++)
            kept = tf_with(a, kept, i, tf_keep_firing(around, firing->expr.elems[i]));
        return kept;
    }
    if (head != cetta_transform_name_id(CETTA_TRANSFORM_NAME_TRANSFORM) ||
        (len != 4u && len != 5u))
        return firing;
    Atom *template_atom = firing->expr.elems[3];
    kept = tf_with(a, kept, 2u, tf_keep_source(around, firing->expr.elems[2]));
    if ((len == 5u && !atom_is_symbol_id(firing->expr.elems[4],
                                         atom_symbol_literal_id("tf:caller"))) ||
        cetta_transform_sources_take_parts(firing->expr.elems[2]))
        return kept;
    if (!tf_is_comma(template_atom))
        return tf_with(a, kept, 3u, tf_keep_code(around, template_atom));
    Atom *parts = template_atom;
    for (CettaExprIndex i = 1u; parts && i < template_atom->expr.len; i++)
        parts = tf_with(a, parts, i, tf_keep_code(around, template_atom->expr.elems[i]));
    return tf_with(a, kept, 3u, parts);
}

static Atom *tf_keep_call(const TfAround *around, Atom *call) {
    SymbolId head = atom_head_symbol_id(call);
    if (!cetta_transform_waits_head(head, call->expr.len - 1u) ||
        head == cetta_transform_name_id(CETTA_TRANSFORM_NAME_CHOOSE))
        return tf_keep_firing(around, call);
    bool processes = head == cetta_transform_name_id(CETTA_TRANSFORM_NAME_PAR);
    bool otherwise = head == cetta_transform_name_id(CETTA_TRANSFORM_NAME_ELSE);
    if (!processes && !otherwise && head != cetta_transform_name_id(CETTA_TRANSFORM_NAME_AWAIT) &&
        head != cetta_transform_name_id(CETTA_TRANSFORM_NAME_WHENEVER))
        return call;
    Atom *kept = call;
    for (CettaExprIndex i = 1u; kept && i < call->expr.len; i++) {
        Atom *part = call->expr.elems[i];
        kept = tf_with(around->arena, kept, i, processes || (otherwise && i == 2u)
                                                   ? tf_keep_code(around, part)
                                                   : tf_keep_firing(around, part));
    }
    return kept;
}

Atom *cetta_transform_keep_values(Arena *a, Atom *call, const PettaPlanNode *plan,
                                  Atom *(*read)(void *context, Atom *variable),
                                  void *context) {
    if (!call || call->kind != ATOM_EXPR || call->expr.len == 0u)
        return call;
    Bindings given;
    bindings_init(&given);
    const TfAround around = {a, &given, read, context};
    /* A call that was a value itself runs because it was asked for, by eval: it is written so. */
    Atom *written = plan && plan->role == PETTA_PLAN_VALUE ? call
                                                          : tf_written(a, call, plan, &given);
    Atom *kept = written && atom_has_vars(written) ? tf_keep_call(&around, written) : written;
    if (kept == written)
        kept = written ? call : NULL;
    else if (kept)
        kept = bindings_apply_if_vars(&given, a, kept);
    bindings_free(&given);
    return kept;
}

static Atom *tf_unread(void *context, Atom *variable) {
    (void)context;
    return variable;
}

Atom *cetta_code_keep_values(Arena *a, Atom *code, const PettaPlanNode *plan) {
    Bindings given;
    bindings_init(&given);
    const TfAround around = {a, &given, tf_unread, NULL};
    Atom *written = tf_written(a, code, plan, &given);
    Atom *kept = written ? tf_keep_code(&around, written) : NULL;
    /* Where no let was needed the values stand in quoted parts only. */
    kept = kept && kept == written ? code
        : kept ? bindings_apply_if_vars(&given, a, kept) : NULL;
    bindings_free(&given);
    return kept;
}

/* A match that was refused after its questions had done something. */
typedef struct TfRefused {
    Atom *match;
    struct TfRefused *next;
    bool met;             /* since the run has looked again */
} TfRefused;

struct CettaTransformRun {
    const CettaTransformHost *host;
    Atom *propose;
    Atom *target;
    Arena proposals;
    ArenaMark unasked;    /* PROPOSALS as they stand before a look */
    TfLook look;          /* what the search read, and what its questions did,
                           * where the plan's spaces are not held until the
                           * first firing */
    Arena attempt;
    ArenaMark empty_attempt;
    TfPlan plan;
    Atom *matches;
    CettaTransformCandidateCursor *cursor;
    Atom *fired;          /* the instances of the firing being answered */
    CettaExprIndex proposal_position, fired_at, part;
    CettaTransformDemand demand;
    CettaTransformObservation observation;
    TfPending pending;
    /* For an enclosing observer (CettaTransformHost.reads): where the run
     * was asked for, the log's length when its next answer was, and where
     * the firing being answered stood. */
    CettaReadMark asked;
    uint32_t called;
    CettaReadMark answered;
    bool has_questions;
    bool split, initialized, held, streaming, release_before_write;
    bool skip_proposal_errors, published, first_firing;
    bool spoilt;          /* the last try, by its own questions */
    TfConjunct rule;      /* TfPlan.rule, where it names a space */
    RuleMemory *memory;   /* TfPlan.memory, of a rule that stays */
    Atom *candidate;      /* what is being tried, */
    bool repeats;         /* and will be once more, */
    bool again;           /* or is so because it was spoilt */
    bool looks;           /* LOOK counts: the run has answered nothing yet */
    bool together;        /* up to that answer the whole search is one step */
    TfRefused *refused;   /* within a step, which goes on when the run looks again */
    CettaClaim *turn;     /* of the first match somebody else claims, */
    bool passed;          /* which the search has left for later, */
    bool kept;            /* since he keeps it, and so with all of them, */
    bool stands;          /* and it goes on to no other, that being first in its order, */
    bool waited;          /* but once it has waited only where that one acts, */
    bool impatient;       /* unless it is not to wait */
    bool rests;           /* cetta_transform_run_rests */
    CettaLook *rule_look;
    bool within;          /* a step, which rests on what fires, and on all that */
    CettaLook search;     /* was asked to find it only once nothing more fires */
};

CettaTransformRun *cetta_transform_run_open(
    Atom *space, Atom *conjuncts, Atom *instance, Atom *target,
    const CettaTransformHost *host, CettaTransformDemand demand) {
    CettaTransformRun *run = cetta_malloc(sizeof(*run));
    if (!run)
        return NULL;
    *run = (CettaTransformRun){0};
    arena_init_detached(&run->proposals);
    arena_init_detached(&run->attempt);
    run->empty_attempt = arena_mark(&run->attempt);
    run->host = host;
    run->first_firing = demand == CETTA_TRANSFORM_FIRST_FIRING ||
        demand == CETTA_TRANSFORM_ONE_FIRING;
    run->demand = run->first_firing ? CETTA_TRANSFORM_FIRST : demand;
    run->observation = (CettaTransformObservation){.demand = demand,
        .completion = CETTA_TRANSFORM_PENDING, .stop = CETTA_TRANSFORM_NONE};
    run->split = tf_is_comma(instance);
    run->target = target;
    run->propose = tf_call3(&run->proposals, "tf:propose", space, conjuncts, instance);
    if (!run->propose) {
        cetta_transform_run_close(run);
        return NULL;
    }
    run->unasked = arena_mark(&run->proposals);
    return run;
}

void cetta_transform_run_rule(CettaTransformRun *run, Atom *list, Atom *atom,
                              AtomId row, bool stays, RuleMemory *memory) {
    TfKind access = stays ? TF_READ : TF_TAKE;
    run->memory = memory;
    run->rule = (TfConjunct){.kind = access, .access = access, .space_ref = list,
        .space = list->ground.ptr, .pattern = atom, .own = true, .row = row};
}

void cetta_transform_run_rests(CettaTransformRun *run, CettaLook *look) {
    run->rests = true;
    run->rule_look = look;
}

void cetta_transform_run_close(CettaTransformRun *run) {
    if (!run)
        return;
    tf_look_end(&run->look);
    space_look_end(&run->search);
    space_claim_end(&run->turn);
    cetta_transform_candidate_cursor_close(run->cursor);
    tf_pending_clear(&run->pending);
    free(run->plan.items);
    arena_free(&run->attempt);
    arena_free(&run->proposals);
    free(run);
}

static CettaTransformOutcome tf_run_stop(CettaTransformRun *run,
                                         CettaTransformOutcome outcome) {
    run->observation.stop = outcome;
    if (outcome != CETTA_TRANSFORM_NONE)
        run->observation.completion = CETTA_TRANSFORM_INCOMPLETE;
    else if (run->first_firing && run->published)
        run->observation.completion = CETTA_TRANSFORM_SELECTED_FIRING_COMPLETE;
    else
        run->observation.completion = CETTA_TRANSFORM_EXHAUSTED;
    cetta_transform_candidate_cursor_close(run->cursor);
    run->cursor = NULL;
    return outcome;
}

bool cetta_transform_run_goes_on(const CettaTransformRun *run) {
    return !run->first_firing;
}

bool cetta_transform_run_has_answered(const CettaTransformRun *run) {
    if (run->observation.completion != CETTA_TRANSFORM_PENDING)
        return true;
    if (!run->first_firing || !run->published)
        return false;
    if (!run->fired || run->fired_at >= run->fired->expr.len)
        return true;
    return run->split && run->fired_at + 1u == run->fired->expr.len &&
        run->part >= run->fired->expr.elems[run->fired_at]->expr.len;
}

/* The run is the turn of a rule that stays: what it is to remember. */
static void tf_run_remembers(CettaTransformRun *run) {
    bool some = false, each = false;
    for (size_t i = 0u; i < run->plan.len; i++) {
        const TfConjunct *c = &run->plan.items[i];
        if (c->access != TF_TAKE)
            continue;
        some = true;
        /* A collection, or all of a kind, may be of none. */
        each = each || (c->kind != TF_COLLECT &&
                        (!run->plan.has_all || i < run->plan.kernel_len));
    }
    if (each)
        return;
    run->plan.memory = run->memory;
    rule_memory_look(run->memory);
    if (some)
        return;
    run->first_firing = false;
    run->demand = CETTA_TRANSFORM_STREAM;
}

/* Up to its first firing a transform whose questions act is one step among
 * other branches: what they did is seen when something has fired, or when it
 * is certain that nothing does, and never twice.  Where they only read, each
 * candidate is tried as a step of its own, so that a search goes on beside
 * others that change other candidates (tf_run_fire). */
static bool tf_run_inside(const CettaTransformRun *run) {
    return run->looks && (run->together || tf_look_acted(&run->look));
}

/* The look: every candidate's matches, or a reader that finds them on demand.
 * STEP holds the spaces from here to the first firing where the plan lets it.
 * Beside other branches the matches are otherwise found over a while: one that
 * is there all that while is among them, and each firing asks again. */
static CettaTransformOutcome tf_run_start(CettaTransformRun *run, TfSection *step,
                                          Atom **error) {
    run->initialized = true;
    TfPlanner planner = {run->host, run->propose->expr.elems[1]};
    bool shared = cetta_shared_transition_scope_active();
    if (!tf_plan_prepare(&planner, &run->plan, run->propose->expr.elems[2]))
        return CETTA_TRANSFORM_DECLINED;
    run->plan.rule = run->rule.space_ref ? &run->rule : NULL;
    if (run->memory)
        tf_run_remembers(run);
    run->held = shared && tf_plan_holds(&run->plan, false);
    if (run->held) {
        TfHoldFate took = tf_plan_hold(step, &planner, &run->plan, false, run->target,
                                   run->demand == CETTA_TRANSFORM_FIRST
                                       ? NULL : run->propose->expr.elems[3],
                                   &run->proposals);
        if (took != TF_HELD)
            return took == TF_HOLD_STOPPED ? CETTA_TRANSFORM_INTERRUPTED
                                           : CETTA_TRANSFORM_DECLINED;
    }
    if (run->first_firing && !run->target &&
        run->observation.demand != CETTA_TRANSFORM_ONE_FIRING) {
        run->first_firing = false;
        for (size_t i = 0; i < run->plan.len; i++) {
            if (run->plan.items[i].access == TF_TAKE) {
                run->first_firing = true;
                break;
            }
        }
    }
    size_t prefix = tf_stored_prefix(&run->plan);
    run->has_questions = prefix < run->plan.propose_len;
    run->streaming = !run->has_questions && !transform_cursor_reference() &&
        (run->demand != CETTA_TRANSFORM_COLLECT || tf_public_cursor_worthwhile(&run->plan)) &&
        tf_candidate_cursor_open(NULL, &run->attempt, run->propose,
                                 run->host, &run->plan, &run->cursor);
    if (run->streaming) {
        /* This observer stops at the first firing, so its reader is done once
         * one is about to write, and then keeps no space from being written in
         * place.  A declined firing writes nothing, and the same reader goes on
         * past it; one that another branch then keeps from firing looks again. */
        run->release_before_write = run->demand == CETTA_TRANSFORM_FIRST &&
            (run->target || run->first_firing) && !run->host->spend;
        return CETTA_TRANSFORM_FIRED;
    }
    TfPlan entry = run->plan;
    if (run->has_questions) {
        entry.propose_len = entry.len = prefix;
        entry.has_let = entry.has_all = false;
    }
    run->look.goes_on = true;
    if (!run->held && !tf_look_read(&run->look, run->host, run->plan.has_let,
                                    &run->looks))
        return CETTA_TRANSFORM_INTERRUPTED;
    CettaTransformOutcome outcome = cetta_transform_propose_impl(
        NULL, &run->proposals, run->propose, run->host, &run->matches, false,
        &entry, NULL);
    if (run->looks && !tf_run_inside(run))
        tf_look_rest(&run->look);
    if (outcome != CETTA_TRANSFORM_FIRED) {
        *error = run->matches;
        return outcome;
    }
    if (run->demand == CETTA_TRANSFORM_FIRST &&
        run->host->dialect == CETTA_TRANSFORM_DIALECT_HE)
        for (CettaExprIndex i = 0u; !run->skip_proposal_errors &&
                                   i < run->matches->expr.len; i++)
            run->skip_proposal_errors = !atom_is_error(run->matches->expr.elems[i]);
    return outcome;
}

static CettaTransformOutcome tf_run_candidate(CettaTransformRun *run, Atom **out) {
    if (!run->streaming) {
        if (run->proposal_position >= run->matches->expr.len)
            return CETTA_TRANSFORM_NONE;
        *out = run->matches->expr.elems[run->proposal_position++];
        return CETTA_TRANSFORM_FIRED;
    }
    /* Its reader gone, a run has written the firing its observer asked for. */
    return run->cursor ? cetta_transform_candidate_cursor_next(run->cursor, out)
                       : CETTA_TRANSFORM_DECLINED;
}

/* MATCH was refused, and its questions did something.  That has happened where
 * the run is part of a step that goes on, and so it is not asked again. */
static bool tf_run_refuses(CettaTransformRun *run, Atom *match) {
    if (run->look.step || !run->looks)
        return true;
    arena_reset(&run->attempt, run->empty_attempt);
    TfRefused *refused = arena_alloc(&run->attempt, sizeof(*refused));
    Atom *kept = refused ? atom_deep_copy(&run->attempt, match) : NULL;
    if (!kept)
        return false;
    *refused = (TfRefused){.match = kept, .next = run->refused, .met = true};
    run->refused = refused;
    run->empty_attempt = arena_mark(&run->attempt);
    return true;
}

/* Whether MATCH is one of those, each of which stands for one match. */
static bool tf_run_has_refused(CettaTransformRun *run, Atom *match) {
    TfRefused *refused = run->refused;
    while (refused && (refused->met || !atom_alpha_eq(refused->match, match)))
        refused = refused->next;
    if (refused)
        refused->met = true;
    return refused != NULL;
}

/* Look again, as if the transform were called now: nothing of it has fired,
 * nothing its questions did has happened, but for a match that they refused,
 * and another branch changed what the look read, so that a match may have come
 * that it did not find. */
static void tf_run_again(CettaTransformRun *run) {
    for (TfRefused *refused = run->refused; refused; refused = refused->next)
        refused->met = false;
    tf_look_again(&run->look);
    cetta_transform_candidate_cursor_close(run->cursor);
    run->cursor = NULL;
    free(run->plan.items);
    run->plan = (TfPlan){0};
    run->matches = NULL;
    run->proposal_position = 0u;
    arena_reset(&run->proposals, run->unasked);
    /* What was read in vain is on no answer's path. */
    if (run->host->reads)
        cetta_read_log_go(run->host->reads, run->asked.path);
    run->initialized = run->passed = run->kept = run->stands = false;
    run->repeats = run->again = run->observation.undecided = false;
}

/* Whether the match SELECTED is left for later: one firing is wanted, and
 * somebody else claims what this one would take or change.  Where a space
 * gives its atoms in an order, the first of them is not to be passed over,
 * whoever may be about to take it: the firing waits for him, and the search
 * for one who has acted, and may keep it for long. */
static bool tf_run_passes(CettaTransformRun *run, Atom *selected) {
    if (run->demand != CETTA_TRANSFORM_FIRST || run->published ||
        (run->impatient && !run->rests) || !space_claims_any())
        return false;
    TfPlanner planner = {run->host, run->propose->expr.elems[1]};
    TfPlan plan = {0};
    CettaClaim *turn = NULL, *first = NULL;
    const bool any = tf_plan_select(&planner, &plan, &run->plan, selected, &run->attempt);
    bool always = false;      /* every other match takes from that space, too */
    for (size_t i = 0u; any && i < plan.len; i++) {
        const TfConjunct *each = &plan.items[i];
        if (!each->space || !tf_writes(each->access))
            continue;
        const bool ordered = space_is_ordered(each->space);
        tf_claim_change(ordered ? &first : &turn, run->host, each->space, each->pattern,
                        true);
        for (size_t k = 0u; ordered && !always && k < run->plan.len; k++)
            always = tf_writes(run->plan.items[k].access) &&
                run->plan.items[k].space == each->space;
    }
    if (any)
        tf_makes_claim(run->host, run->target, run->propose->expr.elems[3], &turn);
    const bool stays = space_claim_match(first, true, run->rule_look) == CETTA_MATCH_KEPT;
    const CettaMatchStands stands = space_claim_match(turn, run->waited, run->rule_look);
    const bool kept = stays || stands == CETTA_MATCH_KEPT;
    const bool passes = kept || (stands == CETTA_MATCH_CLAIMED && !run->impatient);
    space_claim_end(&first);
    space_claim_end(&turn);
    run->stands = run->stands || (stays && always);
    /* What another keeps can take long: it is waited for only where that is so with all. */
    if (passes && (!run->passed || (run->kept && !kept))) {
        if (run->passed)
            space_claim_end(&run->turn);
        tf_plan_claim(run->host, &plan, &run->turn);
        tf_makes_claim(run->host, run->target, run->propose->expr.elems[3], &run->turn);
        run->passed = true;
        run->kept = kept;
    }
    free(plan.items);
    return passes;
}

/* Whether the thread is in a step.  A rule's turn is none: its rule is to know
 * what its own firings change, too. */
static bool tf_within_step(void) {
    return cetta_look && !space_look_of_rule();
}

/* What the thread reads is asked to find what fires, or no longer. */
static void tf_run_searches(CettaTransformRun *run, bool searches) {
    if (!run->within)
        return;
    run->search.apart = true;
    if (searches)
        space_look_read(&run->search);
    else
        space_look_rest(&run->search);
}

/* No other match has fired: wait until it is the turn of the first that was
 * left for later, and look again.  False where the search ends, and *OUTCOME says how:
 * it is undecided, or the evaluation stops.  At no time does it take what another keeps. */
static bool tf_run_wait(CettaTransformRun *run, TfSection *step,
                        CettaTransformOutcome *outcome) {
    tf_step_close(step);
    CettaSearchWait wait = run->rests && run->kept ? CETTA_SEARCH_ENDS
        : space_claim_search(run->turn, run->rests ? run->rule_look
              : run->within ? run->search.enclosing : cetta_look, run->rests);
    if (wait != CETTA_SEARCH_GOES_ON) {
        run->observation.undecided = true;
        if (wait == CETTA_SEARCH_STOPS)
            *outcome = CETTA_TRANSFORM_INTERRUPTED;
        return false;
    }
    run->waited = !space_claim_settled(run->turn);
    run->impatient = cetta_guard_any_held();
    tf_run_again(run);
    return true;
}

/* The search answers OUTCOME and *VALUE, which is no firing: it is so at this
 * moment, at which all its questions did is done.  False where it looks again. */
static bool tf_run_settle(CettaTransformRun *run, CettaTransformOutcome *outcome,
                          Atom **value) {
    if (!run->looks ||
        (!tf_look_changed(&run->look, *outcome == CETTA_TRANSFORM_INTERRUPTED) &&
         tf_look_commit(&run->look, run->propose->expr.elems[3], &run->attempt,
                        NULL, outcome, value)))
        return true;
    tf_run_again(run);
    return false;
}

/* Whether a search that has found its candidates looks again at once: what its
 * questions did cannot stand any more, or an error one of them raised is to be
 * told to the caller as it is, and so must have been so at one moment.  Every
 * other proposal is asked again where it fires. */
static bool tf_run_spoilt(CettaTransformRun *run) {
    if (!run->looks || !tf_look_changed(&run->look, false))
        return false;
    bool spoilt = tf_run_inside(run);
    for (CettaExprIndex i = 0u; !spoilt && i < run->matches->expr.len; i++)
        spoilt = atom_is_error(run->matches->expr.elems[i]);
    return spoilt;
}

/* The candidate SELECTED fired, if it still can be, as a step of its own or,
 * inside the search's, as a part of it.  *LOST: that step has not happened, and
 * the search looks again. */
static CettaTransformOutcome tf_run_fire(CettaTransformRun *run, Atom *selected,
                                         TfSection *step, bool *lost, Atom **fired) {
    Atom **args = run->propose->expr.elems;
    TfPending *pending = run->has_questions ? &run->pending : NULL;
    *lost = false;
    if (!tf_run_inside(run)) {
        /* What a firing asks, the answer that nothing fires rests on too, and so
         * does a step around it. */
        CettaLook *search = run->looks ? tf_look_asked(&run->look) : NULL;
        bool withheld = false;
        tf_run_searches(run, false);
        if (search)
            space_look_read(search);
        CettaTransformOutcome outcome = tf_fire_execute(&run->attempt, args[1],
            args[2], args[3], run->target, run->host, &run->plan, selected,
            run->release_before_write ? &run->cursor : NULL, pending,
            run->held ? step : NULL, search ? &run->look : NULL, &run->asked,
            &withheld, &run->spoilt, fired);
        if (search)
            space_look_rest(search);
        tf_run_searches(run, true);
        if (!withheld)
            return outcome;
        /* Its questions acted and it did not fire: were that seen, a later
         * look would do it a second time.  From here on they act inside the
         * search. */
        run->together = true;
    }
    CettaTransformOutcome outcome = tf_fire_attempt(&run->attempt, args[1],
        args[2], args[3], run->target, run->host, &run->plan, selected, NULL,
        pending, NULL, &run->look, &run->asked, lost, fired);
    run->spoilt = run->look.spoilt;
    if (!*lost && outcome != CETTA_TRANSFORM_NONE)
        *lost = !tf_look_commit(&run->look, args[3], &run->attempt, pending, &outcome,
                                fired);
    if (*lost && pending)
        tf_pending_clear(pending);
    return outcome;
}

CettaTransformObservation cetta_transform_run_observation(const CettaTransformRun *run) {
    return run->observation;
}

/* Whether an error is one answer among others.  It is all that a search for one
 * answer has; but in HE it answers for one match, and a rule that is to fire once
 * goes on to the next. */
static bool tf_run_goes_past_errors(const CettaTransformRun *run) {
    return run->demand != CETTA_TRANSFORM_FIRST ||
        (run->observation.demand == CETTA_TRANSFORM_ONE_FIRING &&
         run->host->dialect == CETTA_TRANSFORM_DIALECT_HE);
}

static CettaTransformOutcome tf_run_next(CettaTransformRun *run, Atom **value) {
    __attribute__((cleanup(tf_step_close))) TfSection step = {0};
    CettaReadLog *log = run->host->reads;
    for (;;) {
        if (log && run->fired) {
            cetta_read_log_leave(log, &run->answered, log->len);
            cetta_read_log_part(log, &run->answered, 0u);
        }
        if (!run->initialized) {
            *value = NULL;
            CettaTransformOutcome started = tf_run_start(run, &step, value);
            if (started != CETTA_TRANSFORM_FIRED) {
                if (!tf_run_settle(run, &started, value))
                    continue;
                return tf_run_stop(run, started);
            }
            if (tf_run_spoilt(run)) {
                tf_run_again(run);
                continue;
            }
        }
        while (run->fired && run->fired_at < run->fired->expr.len) {
            Atom *instance = run->fired->expr.elems[run->fired_at];
            if (!run->split) {
                run->fired_at++;
                *value = instance;
                return CETTA_TRANSFORM_FIRED;
            }
            if (run->part < instance->expr.len) {
                Atom *part = instance->expr.elems[run->part++];
                /* tf:route superposes the parts of a comma template. Each
                 * answer has its own variables even when the packet shared them. */
                if (run->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA && atom_has_vars(part)) {
                    part = rename_vars_except(&run->attempt, part, atom_unit(&run->attempt));
                    if (!part)
                        return tf_run_stop(run, CETTA_TRANSFORM_INTERRUPTED);
                }
                *value = part;
                return CETTA_TRANSFORM_FIRED;
            }
            run->fired_at++;
            run->part = 1u;
        }
        run->fired = NULL;
        /* The selected firing can have no instances, or every instance
         * can fail in the caller. Its commit still closes this search. */
        if (run->first_firing && run->published)
            return tf_run_stop(run, CETTA_TRANSFORM_NONE);
        bool resuming = run->pending.items != NULL;
        Atom *candidate = NULL;
        CettaTransformOutcome outcome = CETTA_TRANSFORM_FIRED;
        if (!resuming && run->repeats) {
            candidate = run->candidate;
            run->repeats = false;
        } else if (!resuming) {
            /* The matches refused so far, and the list of them, are on no
             * other's path. */
            if (log) cetta_read_log_refuse(log, &run->asked);
            arena_reset(&run->attempt, run->empty_attempt);
            outcome = run->stands ? CETTA_TRANSFORM_NONE
                                  : tf_run_candidate(run, &candidate);
            if (log) cetta_read_log_refuse(log, &run->asked);
            run->candidate = candidate;
            run->again = false;
        }
        bool raised = !resuming && outcome == CETTA_TRANSFORM_FIRED &&
            atom_is_error(candidate);
        if (raised && run->skip_proposal_errors)
            continue;
        if (raised)
            outcome = CETTA_TRANSFORM_ERROR;
        if (outcome == CETTA_TRANSFORM_NONE && run->passed &&
            tf_run_wait(run, &step, &outcome))
            continue;
        if (outcome != CETTA_TRANSFORM_FIRED) {
            if (!tf_run_settle(run, &outcome, &candidate))
                continue;
            if (log && !raised) cetta_read_log_exhaust(log, &run->asked);
            *value = candidate;
            return raised && outcome == CETTA_TRANSFORM_ERROR &&
                    tf_run_goes_past_errors(run)
                ? outcome : tf_run_stop(run, outcome);
        }
        if (!resuming && (candidate->kind != ATOM_EXPR || candidate->expr.len != 2u))
            return tf_run_stop(run, CETTA_TRANSFORM_DECLINED);
        if (!resuming && (tf_run_has_refused(run, candidate->expr.elems[1]) ||
                          tf_run_passes(run, candidate->expr.elems[1])))
            continue;
        Atom *fired = NULL;
        bool lost;
        outcome = tf_run_fire(run, resuming ? NULL : candidate->expr.elems[1],
                              &step, &lost, &fired);
        if (lost) {
            tf_run_again(run);
            continue;
        }
        if (outcome == CETTA_TRANSFORM_NONE) {
            if (run->streaming && !run->cursor) {
                tf_run_again(run);
                continue;
            }
            /* The questions of a rule that waits all said yes, and one of them has
             * changed what another had read, or what is to be there still.  No
             * news will come of that, so they are asked once more. */
            if (!resuming && run->spoilt && run->rule.space_ref && !run->again) {
                run->repeats = run->again = true;
                continue;
            }
            if (!resuming && run->look.did &&
                !tf_run_refuses(run, candidate->expr.elems[1]))
                return tf_run_stop(run, CETTA_TRANSFORM_INTERRUPTED);
            continue;
        }
        if (outcome != CETTA_TRANSFORM_FIRED) {
            *value = fired;
            /* Where the writing itself failed the reader has gone, too. */
            if (outcome == CETTA_TRANSFORM_ERROR &&
                run->host->dialect == CETTA_TRANSFORM_DIALECT_HE &&
                (!run->streaming || run->cursor) && tf_run_goes_past_errors(run))
                return outcome;
            return tf_run_stop(run, outcome);
        }
        run->published = true;
        if (log) {
            /* A transform is free to choose which match fires.  What this
             * one did stands before the next, also when it has no instance. */
            cetta_read_log_chosen(log, run->called);
            run->answered = cetta_read_log_mark(log);
            cetta_read_log_leave(log, &run->asked, log->len);
            run->called = log->len;
        }
        if (run->plan.memory) {
            rule_memory_keep(run->plan.memory);
            /* A rule that is equal to it fires on the same. */
            run->repeats = !run->first_firing && rule_memory_repeats(run->plan.memory);
        }
        if (run->target) {
            *value = fired;
            return outcome;
        }
        run->fired = fired->expr.elems[1];
        run->fired_at = 0u;
        run->part = 1u;
    }
}

CettaTransformOutcome cetta_transform_run_next(CettaTransformRun *run, Atom **value) {
    *value = NULL;
    if (run->observation.completion != CETTA_TRANSFORM_PENDING)
        return CETTA_TRANSFORM_NONE;
    CettaReadLog *log = run->host->reads;
    if (log) {
        /* The answers given name what stands before this. */
        if (!run->asked.first) run->asked = cetta_read_log_mark(log);
        else cetta_read_log_leave(log, &run->asked, log->len);
        run->called = log->len;
    }
    run->within = tf_within_step();
    tf_run_searches(run, true);
    CettaTransformOutcome outcome = tf_run_next(run, value);
    tf_run_searches(run, false);
    if (run->within && outcome != CETTA_TRANSFORM_FIRED &&
        !(run->first_firing && run->published))
        space_look_count(&run->search);
    /* It has answered: from now on it looks at nothing a second time. */
    run->looks = false;
    tf_look_end(&run->look);
    space_claim_end(&run->turn);
    /* An error is what became of all that the run did. */
    if (log && outcome == CETTA_TRANSFORM_ERROR)
        cetta_read_log_join(log, &run->asked, true);
    return outcome;
}

Atom *cetta_transform_split(Arena *a, Atom *call,
                            CettaTransformDialect dialect) {
    if (!a || !call || call->kind != ATOM_EXPR || call->expr.len != 3u)
        return NULL;
    Atom *instances = call->expr.elems[2];
    if (!instances || instances->kind != ATOM_EXPR)
        return NULL;
    bool comma = atom_is_symbol_id(call->expr.elems[1],
        atom_symbol_literal_id(dialect == CETTA_TRANSFORM_DIALECT_HE
                               ? "True" : "true"));
    if (!comma)
        return instances;
    TfAtoms split = {0};
    for (CettaExprLen i = 0u; i < instances->expr.len; i++) {
        Atom *instance = instances->expr.elems[i];
        if (!instance || instance->kind != ATOM_EXPR || instance->expr.len == 0u)
            goto fail;
        for (CettaExprLen k = 1u; k < instance->expr.len; k++)
            if (!tf_atoms_push(&split, instance->expr.elems[k]))
                goto fail;
    }
    Atom *answer = atom_expr(a, split.items, (CettaExprLen)split.len);
    free(split.items);
    return answer;
fail:
    free(split.items);
    return NULL;
}

/* Who gathers the answers of a transform rests on all that it read. */
typedef struct {
    CettaReadLog *log;
    CettaReadMark asked;
} TfGathering;

static void tf_gathered(const TfGathering *gathering) {
    if (gathering->log) cetta_read_log_join(gathering->log, &gathering->asked, true);
}

CettaTransformOutcome cetta_transform_collect(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    bool count_only, Atom **collection_out, uint64_t *count_out) {
    (void)program;
    *collection_out = NULL;
    *count_out = 0u;
    bool into = call && call->kind == ATOM_EXPR && call->expr.len == 5u;
    if (!call || call->kind != ATOM_EXPR ||
        (call->expr.len != 4u && !into) || !host)
        return CETTA_TRANSFORM_DECLINED;
    if (host->dialect == CETTA_TRANSFORM_DIALECT_HE)
        return CETTA_TRANSFORM_DECLINED;
    __attribute__((cleanup(tf_gathered))) const TfGathering gathering = {
        host->reads, host->reads ? cetta_read_log_mark(host->reads) : (CettaReadMark){0}};
    Atom *space = call->expr.elems[1];
    Atom *sources = call->expr.elems[2];
    Atom *template_atom = call->expr.elems[3];
    Atom *destination = into ? call->expr.elems[4] : NULL;
    if (into) {
        Space *target = NULL;
        if (!host->resolve_space(host->context, destination, &target) || !target)
            return CETTA_TRANSFORM_DECLINED;
    }
    /* The same preparation the streaming runner uses. */
    Arena work;
    arena_init_detached(&work);
    TfAtoms answers = {0};
    uint64_t count = 0u;
    CettaTransformOutcome outcome = CETTA_TRANSFORM_DECLINED;
    Atom *answer = NULL;
    Atom *listed = NULL, *prepared_template = NULL;
    if (!cetta_transform_prepare(&work, sources, template_atom, host->dialect,
                                 false, host->evaluate_bound != NULL, NULL,
                                 &listed, &prepared_template, &answer)) {
        if (answer) outcome = CETTA_TRANSFORM_ERROR;
        goto done;
    }
    template_atom = prepared_template;
    if (!into) {
        bool protocol_used = false;
        const char *search = "query";
        CettaTransformOutcome reads =
            tf_reads_only_collect(host, a, space, listed, NULL, template_atom,
                                  CETTA_STEP_READS_BAG, count_only,
                                  host->decide_firing != NULL,
                                  &protocol_used, &search, collection_out, count_out);
        if (reads != CETTA_TRANSFORM_DECLINED) {
            outcome = reads;
            if (reads == CETTA_TRANSFORM_FIRED) {
                cetta_runtime_stats_add(protocol_used
                        ? CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING
                        : CETTA_RUNTIME_COUNTER_TRANSFORM_HOST_FIRING, *count_out);
                if (!protocol_used && host->decide_firing)
                    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FALLBACK,
                                             *count_out);
            }
            if (transform_trace()) {
                fprintf(stderr, "[transform] %s reads only: %zu answers ",
                        reads == CETTA_TRANSFORM_FIRED ? "fired," :
                        reads == CETTA_TRANSFORM_NONE ? "none" :
                        reads == CETTA_TRANSFORM_INTERRUPTED ? "interrupted" : "error",
                        (size_t)*count_out);
                atom_print(call, stderr);
                fprintf(stderr, " (admission %s) (knowledge per-firing) (fast-path %s) (search %s)\n",
                    protocol_used ? "tcalc" : reads == CETTA_TRANSFORM_FIRED ? "host" : "none",
                    protocol_used ? (!strcmp(search, "query") ? "query-read" : "port-read") : "none",
                    search);
            }
            arena_free(&work);
            return outcome;
        }
    }
    CettaTransformRun *run = cetta_transform_run_open(
        space, listed, template_atom, destination, host, CETTA_TRANSFORM_COLLECT);
    if (!run)
        goto done;
    for (;;) {
        Atom *value = NULL;
        CettaTransformOutcome step = cetta_transform_run_next(run, &value);
        if (step == CETTA_TRANSFORM_NONE) {
            CettaTransformObservation observed = cetta_transform_run_observation(run);
            outcome = observed.completion == CETTA_TRANSFORM_EXHAUSTED
                ? CETTA_TRANSFORM_FIRED : CETTA_TRANSFORM_ERROR;
            break;
        }
        if (step == CETTA_TRANSFORM_INTERRUPTED) {
            outcome = step;
            break;
        }
        if (step == CETTA_TRANSFORM_ERROR) {
            outcome = step;
            answer = value ? atom_deep_copy(&work, value) : NULL;
            break;
        }
        if (step != CETTA_TRANSFORM_FIRED || count == UINT64_MAX) {
            outcome = run->published || run->plan.has_let
                ? CETTA_TRANSFORM_ERROR : CETTA_TRANSFORM_DECLINED;
            break;
        }
        if (!count_only && !tf_atoms_push(&answers, atom_deep_copy(a, value))) {
            outcome = CETTA_TRANSFORM_ERROR;
            break;
        }
        count++;
    }
    cetta_transform_run_close(run);
done:
    if (outcome == CETTA_TRANSFORM_FIRED) {
        *count_out = count;
        if (!count_only) {
            *collection_out = atom_expr(a, answers.items, (CettaExprLen)answers.len);
            if (!*collection_out)
                outcome = CETTA_TRANSFORM_ERROR;
        }
    }
    if (outcome == CETTA_TRANSFORM_ERROR)
        *collection_out = answer ? atom_deep_copy(a, answer)
            : atom_symbol(a, "TransformRealizationFailed");
    free(answers.items);
    arena_free(&work);
    return outcome;
}
