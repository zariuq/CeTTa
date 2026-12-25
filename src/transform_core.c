#include "transform_core.h"

#include "checked.h"
#include "eval.h"
#include "match.h"
#include "native/kernel/kernel.h"
#include "native_query.h"
#include "parser.h"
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
#include "generated/transform_engine_names.generated.h"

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

CettaTransformEngine cetta_transform_engine(void) {
    if (cetta_kernel_requested() == CETTA_KERNEL_X86)
        return CETTA_TRANSFORM_ENGINE_TCALC;
    static _Thread_local int selected = -1;
    if (selected < 0) {
        const char *setting = getenv("CETTA_TRANSFORM_ENGINE");
        selected = setting && strcmp(setting, "tcalc") == 0
            ? CETTA_TRANSFORM_ENGINE_TCALC : CETTA_TRANSFORM_ENGINE_DIRECT;
    }
    return (CettaTransformEngine)selected;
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
    TF_NAMED,          /* one observation in the PeTTa named-state registry */
    TF_STATE,          /* an observed immutable image of a managed cell */
    TF_PROBE,          /* a service read, retained until publication */
    TF_AS,             /* a branch's pattern unified with the atom its proposal matched */
    TF_EDIT,           /* a footprint's take of a part: the stored atom it is
                        * in is edited where it stands (transform_core.h,
                        * parts) */
} TfKind;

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
    bool own;          /* the row of the waiting rule that fires (TfPlan.rule) */
    /* A read or take of (part:match P [A]) (PART): PATTERN is P, matched at
     * any part of a stored atom, EXPRESSION is A, or NULL, and, guided
     * (exact), GUIDE is (tf:part ATOM PATH), the stored atom and the path its
     * proposal met. */
    bool part;
    union {
        Atom *collection; /* collect: the collection pattern */
        Atom *preferred;  /* explicit tf:let-first operand */
        Atom *guide;      /* guided part: (tf:part ATOM PATH) */
        Atom *found_by;   /* exact, no part: what the rule asks for, or NULL */
        AtomId row;       /* own: which atom of its space */
    };
    Atom *expression;  /* let: the code; a part: its address pattern */
    /* A let, in the plan of one firing: */
    bool tested;       /* it has refused rows of an `all` unasked (TfPretest) */
    Atom **variables;  /* those of EXPRESSION, once their values are kept: */
    size_t variable_len, shared_len;    /* first the ones that the rule has elsewhere, too */
} TfConjunct;

typedef struct {
    TfConjunct *items;
    size_t len, cap;
    size_t kernel_len; /* conjuncts before the first `all` */
    size_t propose_len;/* conjuncts before the first `all` or `once` */
    bool has_all;
    bool has_bound;    /* an `all` or a `once` met: propose_len is set */
    bool has_let;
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
                /* A binding theory of its own reads whole atoms only. */
                if (planner->host->logic)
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
    size_t prefix = tf_stored_prefix(prepared);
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
            if (c.part) {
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
                c = (TfConjunct){.exact = true, .found_by = bind};
                if (!tf_locate(planner, entry, &c.access, &c.space_ref, &c.pattern))
                    return false;
                c.kind = c.access;
                value = c.pattern;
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

typedef struct {
    const Registry *registry;
    Atom *name;
    uint64_t revision;
} TfNamedRead;

typedef struct TfDirectRead {
    SpaceEntry entry;
    struct TfDirectRead *next;
} TfDirectRead;

/* One of several patterns that a question asked for at once, as its space was then. */
typedef struct {
    Space *space;
    const SpaceEntry *since;
    Atom **rows;            /* else all that the space had for it */
    size_t row_len;
} TfLeg;

/* All of them, each asked for with the values that those before it had found. */
typedef struct {
    Atom *patterns;         /* a tuple, as they share variables */
    TfLeg at[];
} TfLegs;

typedef struct TfServiceRead {
    SpaceReadToken token;
    Atom *pattern;
    struct TfServiceRead *before;   /* what its question had read before it, or NULL */
    TfLegs *legs;           /* NULL, or those that the pattern is one of, */
    size_t leg;             /* and which */
    CettaCount length;
    /* A direct projection has one selected row per answer. A test of
     * the whole result bag instead depends on every matching row. */
    const SpaceEntry *edits;
    bool projected;
    bool fallen;            /* judged when its question has ended: it stays so */
    bool over;              /* and so it does where the question had ended it itself */
    size_t rank;
    /* What the question changes itself is not judged. */
    struct TfOwn *own;
    size_t passed;          /* so many of its changes came before EDITS */
    size_t looked;          /* which of its takes is the next that may have ended the read */
    size_t ended;           /* one more than the first that has, or 0 */
    uint64_t landed;        /* where its step came to the space, or 0 */
    bool again;             /* it can ask for what those before it had asked for: what
                             * their legs rest on is held as well (tf_asked_before) */
    bool copied;            /* all of a space, for less than that (tf_observe_copied) */
} TfServiceRead;

/* What has become of a state that a question has read: the question has set it itself,
 * and it is no condition any more, or somebody else had before that. */
typedef enum { TF_RESTS, TF_SET, TF_FALLEN } TfFate;

/* A footprint entry: an atom the firing reads or takes (or, proposing, a let's
 * answer), or a condition its walk asked (absent, unique, collect), which the
 * commit asks again where its space has changed since (tf_conditions_hold). */
typedef struct {
    TfKind access;
    union {
        uint32_t receipt;  /* a read or take: one-based ephemeral match
                            * witness, zero when absent */
        uint32_t conjunct; /* a condition: its position in the firing's plan */
    };
    union {
        StateCell *cell;   /* TF_STATE */
        Atom *space_ref;   /* the space as the conjunct names it */
    };
    uint64_t revision;     /* a condition: its space's revision when asked */
    Space *space;
    union {
        Atom *atom;        /* a matched atom, condition, or (PATTERN COLLECTION) */
        StateCellImage *image;  /* TF_STATE */
        TfNamedRead *named;        /* TF_NAMED, and */
        TfServiceRead *observation; /* TF_PROBE: owned by this attempt, and
                                     * shared by the answers that rest on it */
    };
    union {
        CettaIndex slot;   /* one-based logical position for a private batch */
        CettaCount first_reply; /* first answer that can depend on a probe */
    };
    union {
        Atom *path;        /* a read of a part, or a take of one (TF_EDIT):
                            * its path in ATOM, a list of positions; NULL
                            * for a whole atom */
        TfFate *fate;      /* TF_STATE, TF_NAMED: shared by the answers */
    };
} TfEntry;

static inline bool tf_condition_kind(TfKind kind) {
    return kind == TF_ABSENT || kind == TF_UNIQUE || kind == TF_COLLECT ||
           kind == TF_PROBE || kind == TF_STATE || kind == TF_NAMED;
}

/* A condition that a question has read. */
static inline bool tf_from_question(const TfEntry *e) {
    return e->access == TF_PROBE || e->access == TF_STATE || e->access == TF_NAMED;
}

typedef struct {
    TfEntry *items;
    size_t len, cap;
} TfEntries;

typedef struct {
    TfEntries entries;
    Atom *instance;
} TfFiring;

/* A let's question as the walk asked it, for the answers that rest on it.  What
 * it has read is kept with them as entries.  The definitions it has used are not
 * known one by one: where the program has changed since, the question is asked
 * again when the rule fires, with the same values, and has to have the same
 * answers.  One that has done something is not asked again: it has happened. */
typedef struct TfAsking {
    struct TfAsking *before;  /* the question whose answer led to it */
    struct TfAsking *beside;  /* another that the same `all` rests on */
    struct TfAsking *kept;    /* while it runs: its record in the arena, if any */
    size_t at;                /* its conjunct */
    Atom **values;            /* of its variables, in their order */
    Atom **answers;           /* each with what it gave the open variables */
    size_t len, cap;
    size_t program;           /* TfFire.programs when it was asked last */
    bool acted;               /* it has done something */
    bool fallen;              /* it has other answers now */
    TfEntries reads;          /* what it read when it was asked again */
} TfAsking;

typedef struct {
    TfEntries kernel;
    size_t walked;       /* its entries that the walk has made */
    size_t chosen;       /* its entries before the first `once` */
    TfFiring *firings;
    size_t firing_len;
    Atom *extension_basis;
    size_t branch;
    Atom *error;
    TfAsking *asking;    /* the last question that led to it, */
    TfAsking *all;       /* those that its `all` rests on, */
    size_t program;      /* and TfFire.programs when they stood last, or 0 */
    bool fallen;         /* one of them has not */
} TfCandidate;

typedef struct {
    SpaceTheoryToken theory;
    CettaPettaPlanAuthority authority;
    uint64_t modules;
} TfKnowledge;

static TfKnowledge tf_knowledge(Space *program) {
    TfKnowledge k = {.theory = space_theory_token(program)};
    if (eval_current_petta_plan_authority)
        eval_current_petta_plan_authority(&k.authority);
    k.modules = eval_current_module_mask ? eval_current_module_mask() : 0u;
    return k;
}

static bool tf_authority_current(const TfKnowledge *saved) {
    CettaPettaPlanAuthority now = {0};
    if (eval_current_petta_plan_authority)
        eval_current_petta_plan_authority(&now);
    return petta_program_plan_authority_eq(&saved->authority, &now) &&
        (!eval_current_module_mask || saved->modules == eval_current_module_mask());
}

static bool tf_knowledge_current(const TfKnowledge *saved) {
    return !saved->theory.space ||
        (space_theory_token_is_current(saved->theory) && tf_authority_current(saved));
}

/* Another space by whose definitions a question has gone: a part of the program
 * that the questions find.  Or one that a question has seen in a copy: it goes by all
 * that is there. */
typedef struct TfElsewhere {
    Space *space;            /* itself, and not its copy in a step */
    bool copied;
    SpaceTheoryToken theory; /* of what a question found there, */
    SpaceReadToken rows;     /* or saw in a copy */
    struct TfElsewhere *next;
} TfElsewhere;

/* AT is as it is in SPACE now, or, without one, as it has never been. */
static void tf_elsewhere_now(TfElsewhere *at, const Space *space) {
    at->theory = space_theory_token(space);
    at->rows = space_read_token(space);
}

/* What a question that asks for SPACE finds: inside a step of the thread, its copy. */
static Space *tf_in_step(const CettaTransformHost *host, Space *space) {
    return host->step_space ? host->step_space(host->context, space, false) : space;
}

static bool tf_elsewhere_stands(const CettaTransformHost *host, const TfElsewhere *at) {
    for (; at; at = at->next) {
        const Space *space = tf_in_step(host, at->space);
        if (at->copied ? !space_read_token_unmoved(at->rows, space)
                       : at->theory.space != space || !space_theory_token_is_current(at->theory))
            return false;
    }
    return true;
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
    TfKnowledge program;
    TfElsewhere *elsewhere;
    size_t programs;
    TfDirectRead *direct;
} TfPending;

typedef enum {
    TF_CONTINUE = 0,
    TF_STOP,      /* a candidate validated, or committed */
    TF_FAIL,      /* capacity refusal before anything ran: decline */
    TF_ERROR,     /* an error after something ran: answered */
    TF_INTERRUPTED, /* the host records fuel/cancellation separately */
} TfStatus;

typedef struct TfDestination TfDestination;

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
    bool bag;               /* the consumer takes every answer as a bag: the
                             * order of the matches is free */
    bool conditions_asked_again; /* the footprint keeps conditions across
                             * evaluation and write admission */
    bool conditions_kept;   /* some candidate's footprint keeps one */
    size_t extension_start; /* entries before the extension */
    TfFiring *firings;      /* the extension firings of the current kernel match */
    size_t firing_len, firing_cap;
    TfCandidate *candidates;/* kept when a let may run code: validated after;
                             * otherwise the first that validates, committed
                             * after the proposal has released its readers */
    size_t candidate_len, candidate_cap, branch;
    TfKnowledge knowledge;  /* the program of the present decision */
    TfKnowledge program;    /* the program when it was last looked at, */
    TfElsewhere *elsewhere; /* with the other spaces that questions ran in: */
    size_t programs;        /* it has been a different one so often */
    bool asks_again;        /* code can run between a question and the firing */
    TfAsking *asking;       /* the last question on the walk's way, */
    TfAsking *all;          /* those that the extension has asked, */
    size_t acts;            /* and how many of them have done something */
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
    bool tcalc;             /* the final decision's realization */
    bool used_match_receipt;
    bool borrow_match;
    bool checked_after;     /* the walk may run code, or runs with nothing held:
                             * every candidate is kept and checked after it */
    bool used_early_checks;
    const CettaTransformWitness *current_witness;
    CettaTransformWitness *witnesses;
    size_t witness_len, witness_cap;
    struct TfReadyReceipt *ready;
    TfDestination *destination;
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
static bool tf_match_in(TfFire *f, Arena *arena, Atom *left, Atom *right) {
    if (f->host->dialect == CETTA_TRANSFORM_DIALECT_PETTA &&
        petta_semantics_open_cons_built())
        return petta_semantics_match_lowered_head(arena, left, right,
                                                  &f->builder);
    return match_atoms_builder(left, right, &f->builder, arena);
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
                              Atom *asked, uint64_t revision) {
    if (!asked || at > UINT32_MAX ||
        !tf_entries_push(&f->entries, (TfEntry){
            .access = c->kind, .conjunct = (uint32_t)at,
            .space_ref = c->space_ref, .revision = revision,
            .space = c->space, .atom = asked}))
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

/* Each stored atom of `space` matching `pattern` under the current bindings,
 * in declaration order, as `match` reads them; `visit` sees the bindings the
 * match adds, which are undone after it.  EXACT: only the stored atoms that
 * are the pattern, the same atom or the same but for the names of its
 * variables.  PRETEST, when given: the atoms it certainly refuses are passed
 * over unmatched (tf_pretest_refuses). */
static TfStatus tf_each_match(TfFire *f, Space *space, Atom *pattern,
                              bool exact, const TfPretest *pretest,
                              TfVisit visit, void *data) {
    if (!space)
        return TF_CONTINUE; /* an empty location */
    Atom *resolved = atom_has_vars(pattern) ? tf_apply(f, pattern) : pattern;
    /* A contextual atom can refine its stored skeleton when opened, so its
     * scan reads every atom. */
    Atom *selected = f->host->logic && f->host->logic->open_atom
        ? atom_var_with_id(f->scratch, "stored", fresh_var_id())
        : resolved;
    SpaceMatchScan scan;
    if (!selected ||
        space_match_scan_open(&scan, space, f->scratch, selected,
                              SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
            SPACE_MATCH_CURSOR_READY)
        return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = TF_CONTINUE;
    /* Fixed when the scan opens: whether its positions are its own. */
    bool positions = f->host->logic && f->host->logic->take_selected;
    bool lends_kept = (f->borrow_match || positions) && space_match_scan_lends_kept(&scan);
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
        /* The atom as stored first: an atom the tests refuse is not lent. */
        if (pretest && !f->host->logic &&
            tf_pretest_refuses(pretest, space_match_scan_universe(&scan),
                               occurrence.id))
            continue;
        ArenaMark received = arena_mark(f->scratch);
        Atom *candidate = space_match_scan_occurrence_received(&scan, occurrence, f->scratch);
        CettaIndex position = occurrence.index;
        if (!candidate || (exact && !atom_alpha_eq(candidate, resolved))) {
            if (scan.cursor.source_ops) arena_reset(f->scratch, received);
            continue;
        }
        Atom *open = NULL;
        uint32_t mark = bindings_builder_save(&f->builder);
        if (f->host->logic && f->host->logic->open_atom) {
            open = candidate;
            int opened = f->host->logic->open_atom(f->host->context, f->scratch, &f->builder, candidate, &candidate);
            if (opened != 1) {
                bindings_builder_rollback(&f->builder, mark);
                if (opened != 0) { f->interrupted = true; status = TF_INTERRUPTED; break; }
                continue;
            }
        } else if (atom_has_vars(candidate)) {
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            if (!cetta_frame_identity_scope_try(f->scope, &epoch)) {
                status = f->effects ? TF_ERROR : TF_FAIL;
                break;
            }
            candidate = atom_freshen_epoch(f->scratch, candidate, epoch);
            if (!candidate) {
                status = f->effects ? TF_ERROR : TF_FAIL;
                break;
            }
            open = candidate;
        }
        /* An atom is itself whatever a space it holds would answer. */
        bool spaces_answer = g_match_spaces_custom;
        g_match_spaces_custom = spaces_answer && !exact;
        bool matched = tf_unify(f, pattern, candidate);
        g_match_spaces_custom = spaces_answer;
        if (matched) {
            Atom *outer = f->stored;
            const CettaTransformWitness *outer_witness = f->current_witness;
            CettaTransformWitness witness = {
                space, space_match_scan_read(&scan), position, candidate,
                lends_kept};
            f->stored = open;
            f->current_witness = f->borrow_match || positions ? &witness : NULL;
            status = visit(f, data);
            f->stored = outer;
            f->current_witness = outer_witness;
            space_look_goes_on(space, selected);
        }
        bindings_builder_rollback(&f->builder, mark);
        /* What a source lent and nothing met is given back row by row. */
        if (!matched && scan.cursor.source_ops)
            arena_reset(f->scratch, received);
        /* Entry already enumerated occurrences. Restoring one guided
         * row must never multiply its continuations by the copy count. */
        if (status != TF_CONTINUE ||
            (matched && exact && (f->separate_branches || f->plan.memory)))
            break;
    }
    space_match_scan_release(&scan);
    return status;
}

/* The parts of CANDIDATE, a stored atom whose record in UNIVERSE is ROOT,
 * that conjunct C's pattern matches, each visited (tf_each_part). */
typedef struct {
    CettaExprIndex ports;
    CettaExprIndex next;
    AtomId node;
    const CettaTermHdr *header;
    Atom *atom;
} TfPartFrame;

static TfStatus tf_part_visit(TfFire *f, const TfConjunct *c, Atom *candidate,
                              Atom *part, Atom *path, TfVisit visit,
                              void *data) {
    Atom *whole = NULL, *guided = NULL;
    if (c->exact && tf_part_guide(c->guide, &whole, &guided) &&
        !atom_eq(path, guided))
        return TF_CONTINUE;
    uint32_t mark = bindings_builder_save(&f->builder);
    TfStatus status = TF_CONTINUE;
    Atom *address = c->expression ? atom_expr2(f->scratch, candidate, path) : NULL;
    if (c->expression && !address) {
        status = f->effects ? TF_ERROR : TF_FAIL;
    } else if (tf_unify(f, c->pattern, part) &&
               (!c->expression || tf_unify(f, c->expression, address))) {
        Atom *outer = f->stored, *outer_path = f->part_path;
        f->stored = candidate;
        f->part_path = path;
        status = visit(f, data);
        f->stored = outer;
        f->part_path = outer_path;
    }
    bindings_builder_rollback(&f->builder, mark);
    return status;
}

static TfStatus tf_each_part_of(TfFire *f, const TfConjunct *c, Atom *candidate,
                                const TermUniverse *universe, AtomId root,
                                TfVisit visit, void *data) {
    TfPartFrame inline_frames[16];
    TfPartFrame *frames = inline_frames;
    size_t depth = 0u, cap = 16u;
    Atom *inline_positions[16];
    Atom **positions = inline_positions;
    TfStatus status = TF_CONTINUE;
    AtomId node = root;
    Atom *atom = candidate;
    for (;;) {
        /* A part that holds a variable is not met: the match is one way
         * (transform_core.h, parts).  Its own parts may be. */
        if (!atom_has_vars(atom)) {
            Atom *path = depth ? atom_expr(f->scratch, positions, (CettaExprLen)depth)
                               : atom_unit(f->scratch);
            if (!path) { status = f->effects ? TF_ERROR : TF_FAIL; break; }
            status = tf_part_visit(f, c, candidate, atom, path, visit, data);
            if (status != TF_CONTINUE)
                break;
        }
        /* Its ports, where a path may enter it (term_parts.h), the atom
         * read beside the record it mirrors. */
        const CettaTermHdr *header = NULL;
        CettaExprLen ports = 0u;
        if (universe && node != CETTA_ATOM_ID_NONE &&
            cetta_part_node_ports(universe, node, &header, &ports) && ports &&
            atom->kind == ATOM_EXPR && atom->expr.len == ports + 1u) {
            if (depth == cap) {
                size_t next = cap * 2u;
                TfPartFrame *grown = frames == inline_frames
                    ? cetta_malloc(next * sizeof(*grown))
                    : cetta_realloc(frames, next * sizeof(*grown));
                Atom **grown_positions = grown ? (positions == inline_positions
                    ? cetta_malloc(next * sizeof(*grown_positions))
                    : cetta_realloc(positions, next * sizeof(*grown_positions))) : NULL;
                if (grown && frames == inline_frames)
                    memcpy(grown, inline_frames, depth * sizeof(*grown));
                if (grown)
                    frames = grown;
                if (grown_positions && positions == inline_positions)
                    memcpy(grown_positions, inline_positions, depth * sizeof(*grown_positions));
                if (grown_positions)
                    positions = grown_positions;
                if (!grown || !grown_positions) { status = f->effects ? TF_ERROR : TF_FAIL; break; }
                cap = next;
            }
            frames[depth++] = (TfPartFrame){ports, 0u, node, header, atom};
        }
        while (depth && frames[depth - 1u].next == frames[depth - 1u].ports)
            depth--;
        if (!depth)
            break;
        if (!tf_spend(f)) { status = TF_INTERRUPTED; break; }
        TfPartFrame *frame = &frames[depth - 1u];
        CettaExprIndex port = frame->next++;
        positions[depth - 1u] = atom_int(f->scratch, (int64_t)port + 1);
        node = cetta_part_port_child(universe, frame->header, port);
        atom = frame->atom->expr.elems[port + 1u];
        if (!positions[depth - 1u]) { status = f->effects ? TF_ERROR : TF_FAIL; break; }
    }
    if (frames != inline_frames)
        free(frames);
    if (positions != inline_positions)
        free(positions);
    return status;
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

/* Each part of each stored atom of C's space that C's pattern matches, as a
 * read or a take of (part:match P [A]) meets them (transform_core.h,
 * parts): the stored atoms in the order `match` reads them and, in each,
 * the parts at every path a path may enter, in preorder, the atom itself
 * first, one way: a part that holds a variable is not met, nor, where C
 * has an address pattern, any part of an atom that holds one.  VISIT sees
 * the bindings the part's match adds, f->stored the stored atom and
 * f->part_path the path.  Guided (exact), only the stored atoms that are
 * C's atom, at C's path. */
static TfStatus tf_each_part(TfFire *f, const TfConjunct *c, TfVisit visit,
                             void *data) {
    Space *space = c->space;
    if (!space)
        return TF_CONTINUE; /* an empty location */
    Atom *whole = NULL, *guided = NULL;
    if (c->exact && !tf_part_guide(c->guide, &whole, &guided))
        return f->effects ? TF_ERROR : TF_FAIL;
    SpaceMatchScan scan;
    if (whole || !tf_parts_narrowed(f, c, space, &scan)) {
        Atom *selected = whole ? whole
            : atom_var_with_id(f->scratch, "stored", fresh_var_id());
        if (!selected ||
            space_match_scan_open(&scan, space, f->scratch, selected,
                                  SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
                SPACE_MATCH_CURSOR_READY)
            return f->effects ? TF_ERROR : TF_FAIL;
    }
    const TermUniverse *universe = space_match_scan_universe(&scan);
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
        Atom *candidate = space_match_scan_occurrence_received(&scan, occurrence, f->scratch);
        if (!candidate || (whole && !atom_alpha_eq(candidate, whole)))
            continue;
        /* An address binds the stored atom: one that holds a variable has
         * no address a one-way match may bind. */
        if (c->expression && atom_has_vars(candidate))
            continue;
        AtomId root = occurrence.id != CETTA_ATOM_ID_NONE ? occurrence.id
            : universe ? term_universe_lookup_atom_id(universe, candidate)
                       : CETTA_ATOM_ID_NONE;
        if (atom_has_vars(candidate)) {
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            if (!cetta_frame_identity_scope_try(f->scope, &epoch) ||
                !(candidate = atom_freshen_epoch(f->scratch, candidate, epoch))) {
                status = f->effects ? TF_ERROR : TF_FAIL;
                break;
            }
        }
        status = tf_each_part_of(f, c, candidate, universe, root, visit, data);
        if (status != TF_CONTINUE || (whole && f->separate_branches))
            break;
    }
    space_match_scan_release(&scan);
    return status;
}

typedef struct {
    Space *space;
    Atom **parts;
    size_t nparts, k;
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
    return tf_each_match(f, j->space, j->parts[j->k], false, NULL,
                         tf_joint_next, &deeper);
}

/* Each joint match of (, p1 ... pn), as `match` reads the conjunction: a match
 * of p1, then a match of p2 under its bindings, and so on; `visit` sees the
 * bindings of all n.  A read may meet one occurrence at several parts. */
static TfStatus tf_each_joint(TfFire *f, Space *space, Atom *pattern,
                              TfVisit visit, void *data) {
    if (!space)
        return TF_CONTINUE; /* an empty location */
    size_t nparts = (size_t)pattern->expr.len - 1u;
    Atom **met = arena_alloc(f->scratch, (nparts ? nparts : 1u) * sizeof(*met));
    if (!met)
        return f->effects ? TF_ERROR : TF_FAIL;
    if (f->host->observe_query) {
        Atom *asked = f->host->logic ? NULL
            : atom_has_vars(pattern) ? tf_apply(f, pattern) : pattern;
        if (asked && nparts)
            eval_observe_legs(NULL, space, asked->expr.elems + 1u, nparts);
        else
            tf_observe_query(f, space, NULL, NULL);
    }
    TfJoint j = {space, pattern->expr.elems + 1u, nparts, 0u, visit, data,
                 met};
    return tf_joint_next(f, &j);
}

/* A condition's matches: of its pattern, or the joint ones. */
static TfStatus tf_each_query(TfFire *f, const TfConjunct *c, TfVisit visit,
                              void *data) {
    return c->joint ? tf_each_joint(f, c->space, c->pattern, visit, data)
                    : tf_each_match(f, c->space, c->pattern, c->exact, NULL,
                                    visit, data);
}

static TfStatus tf_walk(TfFire *f, size_t at);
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
    if (f->host->spend || !cetta_native_query_enabled() ||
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
        status = bound ? tf_walk(f, after) : (f->effects ? TF_ERROR : TF_FAIL);
        f->entries.len = entries_before;
        bindings_builder_rollback(&f->builder, mark);
    }
    return status;
}

/* A condition's matches.  ITEMS are the pattern's instances, which are the
 * condition's value.  MET, where it is kept, holds for each the stored
 * atoms the match met, in the instance's shape: the instance itself where
 * they are ground, and the stored atoms where they hold variables, which
 * are what a take of the match removes (tf_after_match). */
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
                             size_t limit, size_t *count);

/* A condition's instances in one query: its pattern's, or the tuples
 * (, a1 ... an) of a joint one, LIMIT at most when LIMIT is set.  *HANDLED
 * false, having read nothing, when the engine declines. */
static TfStatus tf_native_condition(TfFire *f, const TfConjunct *c,
                                    TfFound *found, bool *handled) {
    *handled = false;
    /* absence and uniqueness only: a collection's order is its value */
    if (!found->limit || !c->space || !atom_has_vars(c->pattern))
        return TF_CONTINUE;
    Atom *resolved = tf_apply(f, c->pattern);
    if (!resolved || !atom_has_vars(resolved))
        return TF_CONTINUE;
    Space *spaces[TF_NATIVE_LEGS];
    Atom **patterns;
    size_t count;
    if (c->joint) {
        count = (size_t)resolved->expr.len - 1u;
        patterns = resolved->expr.elems + 1u;
    } else {
        count = 1u;
        patterns = &resolved;
    }
    if (count > TF_NATIVE_LEGS)
        return TF_CONTINUE;
    for (size_t i = 0u; i < count; i++) {
        if (!tf_native_leg_pattern(patterns[i]))
            return TF_CONTINUE;
        spaces[i] = c->space;
    }
    Atom *instances = NULL;
    bool failed = false;
    if (!tf_native_collect(f, spaces, patterns, count, resolved, NULL, 0u,
                           false, NULL, &instances, NULL, &failed))
        return TF_CONTINUE;
    if (failed) {
        *handled = true;
        return f->effects ? TF_ERROR : TF_FAIL;
    }
    size_t len = instances->expr.len;
    if (found->limit && len > found->limit)
        len = found->limit;
    /* A unique read needs the stored row too. If the firing also takes
     * that row it needs another copy. Where the instance is not stored,
     * use the cursors to recover the open row the query met. */
    for (size_t i = 0u; c->kind == TF_UNIQUE && len == 1u && i < count; i++) {
        Atom *part = c->joint ? instances->expr.elems[0]->expr.elems[i + 1u]
                              : instances->expr.elems[0];
        size_t copies = 0u;
        TfStatus status = tf_each_copy(f, c->space, part, 1u, &copies);
        if (status != TF_CONTINUE)
            return status;
        if (copies == 0u)
            return TF_CONTINUE;
    }
    *handled = true;
    if (failed)
        return f->effects ? TF_ERROR : TF_FAIL;
    if (len) {
        Atom **items = cetta_realloc(found->items, len * sizeof(*items));
        if (!items)
            return f->effects ? TF_ERROR : TF_FAIL;
        found->items = items;
        found->cap = len;
        memcpy(items, instances->expr.elems, len * sizeof(*items));
    }
    found->len = len;
    return TF_CONTINUE;
}
static bool tf_stored(TfFire *f, const TfEntry *entry, size_t limit,
                      size_t *out);

typedef struct {
    size_t at;
    const TfConjunct *conjunct;
} TfStep;

/* The entry of a read or take is the stored atom its match met: the pattern
 * under its bindings for a ground atom, and the atom itself for one with
 * variables, which the pattern may have bound. */
static TfStatus tf_after_match(TfFire *f, void *data) {
    TfStep *step = data;
    Atom *matched = !step->conjunct->joint && f->stored
        ? f->stored : tf_apply(f, step->conjunct->pattern);
    /* A part's entry is its stored atom and its path: a read reads the
     * atom, a take edits it (TF_EDIT). */
    TfKind access = step->conjunct->access;
    Atom *path = step->conjunct->part ? f->part_path : NULL;
    if (path && access == TF_TAKE)
        access = TF_EDIT;
    CettaIndex slot = 0;
    if (f->host->logic && f->host->logic->take_selected && f->current_witness &&
        !f->current_witness->kept && !step->conjunct->joint && !path) {
        slot = f->current_witness->position + 1u;
        /* Multiple reads can share one occurrence. A take cannot reuse a
         * read or an earlier take, even if a different slot holds a copy. */
        for (size_t i = 0; i < f->entries.len; ++i) {
            const TfEntry *earlier = &f->entries.items[i];
            if (earlier->space == step->conjunct->space && earlier->slot == slot &&
                (access == TF_TAKE || earlier->access == TF_TAKE)) return TF_CONTINUE;
        }
    }
    size_t witness_origin = f->witness_len;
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
            .space_ref = step->conjunct->space_ref,
            .space = step->conjunct->space, .atom = matched, .path = path}))
        return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = tf_walk(f, step->at + 1u);
    f->entries.len--;
    f->witness_len = witness_origin;
    return status;
}

static bool tf_row_held(Space *list, AtomId row) {
    CETTA_LOOK_COVER(own); /* its list tells a rule that it has gone */
    return space_holds_atom_id_exact(list, row);
}

/* The rule that fires is still there: its entry is the first (TfPlan.rule). */
static TfStatus tf_own_row(TfFire *f, size_t at, const TfConjunct *c) {
    if (!tf_row_held(c->space, c->row))
        return TF_CONTINUE;
    if (!tf_entries_push(&f->entries, (TfEntry){
            .access = c->access, .space_ref = c->space_ref, .space = c->space,
            .atom = c->pattern}))
        return f->effects ? TF_ERROR : TF_FAIL;
    TfStatus status = tf_walk(f, at + 1u);
    f->entries.len--;
    return status;
}

static TfStatus tf_collect(TfFire *f, void *data) {
    TfFound *found = data;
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

/* A condition's instances, LIMIT at most when LIMIT is set: by the native
 * query engine, or by the occurrence cursors where it declines. */
static TfStatus tf_condition(TfFire *f, const TfConjunct *c, TfFound *found) {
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
    return tf_record_proposal(f, tf_guide(f));
}

/* ── Demand-driven entry proposals ─────────────────────────────────────── */

typedef struct {
    SpaceMatchScan unstarted;
    SpaceMatchScan active;
    /* The point the level is read at by its bound pattern, how many atoms the
     * capture offers at most, and the atoms read at the point after a write. */
    SpaceEntry entry;
    CettaCount offer;
    Atom **listed;
    CettaCount listed_len, listed_next;
    ArenaMark arena_origin;
    ArenaMark candidate_origin;
    uint32_t binding_origin;
    uint32_t candidate_binding;
    size_t entries_origin;
    bool active_owned;
    bool from_list;   /* entered at LISTED, not at a scan */
    bool as_captured; /* from now on the level reads its capture */
    bool entered;
} TfCursorLevel;

struct CettaTransformCandidateCursor {
    TfFire fire;
    Arena scratch;
    CettaFrameIdentityScope scope;
    TfCursorLevel *levels;
    size_t depth;
    bool finished;
    bool empty_pending;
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
        owned += (uint64_t)level->listed_len * sizeof(*level->listed);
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
    level->listed = NULL;
    level->listed_len = level->listed_next = 0u;
    level->active_owned = level->from_list = false;
    level->entered = false;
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
 * check that its atoms are there to its last make it holds every space it
 * names, those it takes from and the one it makes into for writing: no other
 * branch writes between the two, or sees some of its writes without the rest.
 * On one thread nothing is held.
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
typedef struct {
    CettaGuardSection section;
    const CettaTransformHost *names;
} TfSection;

static void tf_step_close(TfSection *step) {
    cetta_guard_section_end(&step->section);
    if (step->names)
        step->names->hold_names(step->names->context, false);
    step->names = NULL;
}

/* The space that the program names, where SPACE is a step's copy of it. */
static Space *tf_named_space(const Space *space) {
    while (space && space->stands_for)
        space = space->stands_for;
    return (Space *)space;
}

/* SPACE is asked, and the one that it is a step's copy of: where the question had put
 * something before the step began, it is counted there (tf_own_copies). */
static bool tf_hold_asked(TfHold *hold, Space *space) {
    return tf_hold_space(hold, space, false) &&
        tf_hold_space(hold, tf_named_space(space), false);
}

/* The spaces that are asked what the legs before READ had found. */
static bool tf_hold_legs(TfHold *hold, const TfServiceRead *read) {
    bool held = true;
    for (size_t i = 0u; held && read->legs && i < read->leg; i++) {
        const TfLeg *leg = &read->legs->at[i];
        held = leg->rows || !leg->since || tf_hold_space(hold, leg->since->space, false);
    }
    return held;
}

static bool tf_hold_entries(TfHold *hold, const TfEntries *entries) {
    bool held = true;
    const Space *before = NULL;     /* what the last read asks is held */
    for (size_t i = 0u; held && i < entries->len; i++) {
        const TfEntry *e = &entries->items[i];
        const TfServiceRead *read = e->access == TF_PROBE ? e->observation : NULL;
        if (!read) {
            held = tf_hold_space(hold, e->space, e->access == TF_TAKE || e->access == TF_EDIT);
            continue;
        }
        /* What is judged for good is asked of no space, which can have ended. */
        if (read->fallen || read->over) continue;
        /* It can go on elsewhere than it began (tf_service_moves). */
        Space *space = (Space *)read->token.space, *named = NULL;
        if (space != before) {
            CettaTransformCopy copy = {0};
            if (space && hold->host->step_copy)
                (void)hold->host->step_copy(hold->host->context, space, &copy);
            held = tf_hold_asked(hold, space) && tf_hold_asked(hold, copy.space);
            before = space;
        }
        if (held && e->space_ref) {
            (void)hold->host->resolve_space(hold->host->context, e->space_ref, &named);
            held = tf_hold_asked(hold, named);
        }
        held = held && (!read->legs || tf_hold_legs(hold, read));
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

typedef enum { TF_HOLD_FAILED, TF_HOLD_RENAMED, TF_HOLD_STOPPED, TF_HELD } TfHeld;

/* STEP holds, together, the spaces PLAN names, or those it reads where it only
 * PROPOSES, or, for a NULL plan, those LOOK asked, those of the CANDIDATES
 * its walk found and the program, and the one TARGET names.  A target that no
 * branch has made yet is made by the first firing into it, alone in the
 * program: the world comes before every space.  The names were read before
 * their spaces were held: from here on they stay as they are, and
 * TF_HOLD_RENAMED says that TARGET's or one of PLAN's had come to stand for
 * another (LOOK is told of those it asked). */
static TfHeld tf_step_hold(TfSection *step, const CettaTransformHost *host,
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
static TfHeld tf_plan_hold(TfSection *step, const TfPlanner *planner,
                           TfPlan *plan, bool proposes, Atom *target,
                           Atom *makes, Arena *arena) {
    CettaClaim *turn = NULL;
    TfHeld took;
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
                SPACE_MATCH_SCAN_INDEX_ORDER, NULL) != SPACE_MATCH_CURSOR_READY) {
            ok = false;
            break;
        }
    }
    if (!ok) {
        cetta_transform_candidate_cursor_close(cursor);
        return false;
    }
    cursor->fire.plan.propose_len = count;
    cursor->empty_pending = count == 0u;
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

static TfStatus tf_cursor_backtrack(CettaTransformCandidateCursor *cursor,
                                    size_t at) {
    TfFire *f = &cursor->fire;
    TfCursorLevel *level = &cursor->levels[at];
    /* Rollback releases scratch syntax and binding history.  Preserve their
     * high-water mark before a failed match or successful yield can erase it. */
    tf_cursor_note_bytes(cursor);
    bindings_builder_rollback(&f->builder, level->candidate_binding);
    arena_reset(&cursor->scratch, level->candidate_origin);
    f->entries.len = level->entries_origin;
    return TF_CONTINUE;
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
                SPACE_MATCH_SCAN_INDEX_ORDER, NULL) == SPACE_MATCH_CURSOR_READY;
            chosen = level->active_owned &&
                space_occurrence_cursor_offer(&level->active.cursor) <= level->offer;
        } else {
            selector = match_index_selector(&cursor->scratch, selector, NULL);
            chosen = selector && space_plan_plain_bag(c->space) &&
                space_entry_candidates(&level->entry, selector, &level->listed,
                                       &level->listed_len) &&
                level->listed_len <= level->offer;
            level->from_list = chosen;
        }
    }
    if (!chosen) {
        tf_cursor_release_level(level);
        space_entry_close(&level->entry);
        level->entered = level->as_captured = true;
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
    size_t count = f->plan.len;
    if (cursor->empty_pending) {
        cursor->empty_pending = false;
        cursor->finished = true;
        if (!tf_spend(f))
            return CETTA_TRANSFORM_INTERRUPTED;
        *proposal_out = tf_proposal_atom(f);
        if (!*proposal_out)
            return CETTA_TRANSFORM_DECLINED;
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_CANDIDATE, 1u);
        cetta_runtime_stats_add(
            CETTA_RUNTIME_COUNTER_TRANSFORM_CURSOR_PROPOSAL_ALLOC, 2u);
        return CETTA_TRANSFORM_FIRED;
    }
    TfStatus failure = TF_CONTINUE;
    for (;;) {
        if (cursor->depth == count) {
            if (!tf_spend(f)) {
                failure = TF_INTERRUPTED;
                break;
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
            tf_cursor_backtrack(cursor, count - 1u);
            cursor->depth--;
            return CETTA_TRANSFORM_FIRED;
        }
        size_t at = cursor->depth;
        TfCursorLevel *level = &cursor->levels[at];
        TfConjunct *c = &f->plan.items[at];
        if (!level->entered) {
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
            level->entered = true;
            if (c->space && !tf_cursor_choose(cursor, at)) {
                if (!space_match_scan_clone(&level->unstarted,
                                            &level->active)) {
                    failure = TF_FAIL;
                    break;
                }
                level->active_owned = true;
            }
        }
        if (!tf_spend(f)) {
            failure = TF_INTERRUPTED;
            break;
        }
        SpaceMatchScanOccurrence occurrence;
        SpaceMatchScanStep step = level->from_list
            ? (level->listed_next < level->listed_len ? SPACE_MATCH_SCAN_OCCURRENCE
                                                      : SPACE_MATCH_SCAN_END)
            : c->space
            ? tf_scan_next(&level->active, &occurrence)
            : SPACE_MATCH_SCAN_END;
        if (step != SPACE_MATCH_SCAN_OCCURRENCE && step != SPACE_MATCH_SCAN_END) {
            failure = TF_FAIL;
            break;
        }
        if (step == SPACE_MATCH_SCAN_END) {
            /* Active selection buffers and this level's scratch high-water mark
             * disappear here even when the whole traversal yields no proposal. */
            tf_cursor_note_bytes(cursor);
            bindings_builder_rollback(&f->builder, level->binding_origin);
            arena_reset(&cursor->scratch, level->arena_origin);
            f->entries.len = level->entries_origin;
            tf_cursor_release_level(level);
            if (at == 0u) {
                cursor->finished = true;
                break;
            }
            cursor->depth--;
            tf_cursor_backtrack(cursor, cursor->depth);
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
        if (!candidate)
            continue;
        level->candidate_binding = bindings_builder_save(&f->builder);
        if (atom_has_vars(candidate)) {
            CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
            if (!cetta_frame_identity_scope_try(f->scope, &epoch)) {
                failure = TF_FAIL;
                break;
            }
            candidate = atom_freshen_epoch(&cursor->scratch, candidate, epoch);
            if (!candidate) {
                failure = TF_FAIL;
                break;
            }
        }
        if (!tf_match_in(f, &cursor->scratch, c->pattern, candidate)) {
            tf_cursor_backtrack(cursor, at);
            continue;
        }
        if (!tf_entries_push(&f->entries, (TfEntry){
                .access = c->access, .space_ref = c->space_ref, .space = c->space, .atom = candidate})) {
            failure = TF_FAIL;
            break;
        }
        cursor->depth++;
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
            space_entry_close(&cursor->levels[i].entry);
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
} TfAnswers;

static TfStatus tf_finish(TfFire *f) {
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
    if (!f->extension) {
        TfEntries kernel = f->entries;
        TfFiring firing = {{NULL, 0u, 0u}, instance};
        return tf_candidate(f, &kernel, &firing, 1u);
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
    TfFiring firing = {{NULL, 0u, 0u}, instance};
    for (size_t i = 0u; i < own; i++)
        if (!tf_entries_push(&firing.entries,
                             f->entries.items[f->extension_start + i]))
            return f->effects ? TF_ERROR : TF_FAIL;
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
    f->extension_start = f->entries.len;
    TfStatus status = tf_walk(f, at);
    f->extension = false;
    if (status == TF_CONTINUE) {
        TfEntries kernel = f->entries;
        status = tf_candidate(f, &kernel, f->firings, f->firing_len);
    }
    f->all = NULL;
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

/* The tuple of the variables RESOLVED, a let's code under the firing's
 * bindings, still holds: the ones its evaluation may bind. */
static Atom *tf_unbound_tuple(TfFire *f, Atom *resolved) {
    Atom **vars = NULL;
    size_t len = 0u, cap = 0u;
    Atom *tuple = tf_collect_vars(resolved, &vars, &len, &cap)
        ? atom_expr(f->scratch, vars, (CettaExprLen)len) : NULL;
    free(vars);
    return tuple;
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

/* The classes of answers that come one by one: a power of two of buckets, and no
 * more classes than those. */
typedef struct {
    TfLetClass **buckets;
    size_t width, len;
} TfLetClasses;

static bool tf_let_classes_rank(Arena *arena, TfLetClasses *of, Atom *answer, size_t *rank) {
    if (of->len == of->width) {
        size_t width = of->width ? of->width * 2u : 32u;
        TfLetClass **buckets = arena_alloc(arena, width * sizeof(*buckets));
        if (!buckets)
            return false;
        memset(buckets, 0, width * sizeof(*buckets));
        for (size_t i = 0u; i < of->width; i++)
            for (TfLetClass *c = of->buckets[i], *next; c; c = next) {
                next = c->next;
                TfLetClass **slot = &buckets[cetta_term_key_of_atom(c->answer) % width];
                c->next = *slot;
                *slot = c;
            }
        of->buckets = buckets;
        of->width = width;
    }
    if (!tf_let_rank(arena, of->buckets, of->width, answer, rank))
        return false;
    of->len += *rank == 0u;
    return true;
}

typedef struct {
    Atom *answer;
    size_t first;
} TfLetGroup;

/* Which of several things are noted, by a hash of each. */
typedef struct {
    struct TfNote {
        uint64_t hash;
        size_t entry;     /* one more than its index; zero: the slot is free */
    } *slots;
    size_t width, len;
} TfNotes;

/* Copies of an atom that a question has put into a space itself. */
typedef struct {
    Space *space;       /* as the program names it, and no copy, which ends with its step */
    AtomId id;
    uint64_t since;     /* a step of its journal, or of that of the step's copy; 0: the
                         * step has ended (TfServiceRead.landed) */
    int64_t then, now;  /* so many were there at that step, and after its own last one, */
    uint64_t last;      /* which was this */
    size_t walk;        /* see tf_rows_miss */
    int64_t left;
} TfOwnRow;

/* It has taken a row that it had not put there. */
typedef struct {
    Space *space;
    Atom *row;          /* NULL: no atom says it, as when all are replaced */
    size_t at;          /* TfOwn.len then */
    uint64_t step;      /* in the journal, or 0 */
} TfOwnTake;

/* What a question changes itself.  It is no news to its answers, each change by itself.
 * A firing is one moment, in which its questions follow one another: what a question
 * has itself ended, as it took the row, cannot hold as well when the rule fires, and so
 * is no condition from then on; all else that it has read has to hold. */
typedef struct TfOwn {
    size_t len;         /* so many changes */
    TfOwnRow *rows;
    TfOwnTake *takes;
    SpaceOwnSteps *steps;   /* one for each journal */
    size_t row_len, row_cap, take_len, take_cap, step_len, step_cap;
    TfNotes row_at, step_at;
    struct TfServiceRead *reads;    /* what its question has read last, */
    bool joins;         /* and whether by several patterns at once */
    size_t walks;
    bool ended;         /* its step has: the rows were counted there for the last time */
    bool happened;      /* its question has: see tf_question_happened */
} TfOwn;

typedef struct {
    TfFire *fire;
    const TfConjunct *conjunct;
    Atom *resolved, *unbound;
    size_t at, slot;
    bool integer_test;
    TfLetGroup *groups;
    size_t len, cap;
    TfStatus status;
    CettaEvalReadScope reads;
    TfNotes notes;
    TfOwn *own;
    TfAsking asking;
    TfLetClasses projections;
} TfLetWalk;

/* HE collects the whole answer bag before running the continuations.
 * Count only the visible answers preceding the read. An unresolved
 * representation keeps the observation conservatively. */
static CettaCount tf_prior_replies(const TfLetWalk *walk) {
    const OutcomeSet *bag = walk->reads.delivered;
    CettaCount prior = 0u;
    if (bag) {
        for (CettaCount i = 0; i < bag->len; ++i) {
            const Outcome *out = &bag->items[i];
            if (out->kind != CETTA_OUTCOME_INLINE || !out->atom) break;
            if (!atom_is_empty(out->atom)) ++prior;
        }
    }
    return prior;
}

/* Follow SPACE from now on, as long as READS are kept.  NULL: out of memory. */
static const SpaceEntry *tf_direct_open(TfDirectRead **reads, Arena *arena, Space *space) {
    TfDirectRead *link = *reads;
    for (int looked = 0; link && link->entry.space != space && looked < 16; looked++)
        link = link->next;
    if (link && link->entry.space == space && !space_entry_written(&link->entry))
        return &link->entry;
    link = arena_alloc(arena, sizeof(*link));
    if (!link) return NULL;
    link->entry = (SpaceEntry){0};
    if (!space_entry_open(space, &link->entry)) return NULL;
    link->next = *reads;
    *reads = link;
    return &link->entry;
}

/* Two elements that disagree show at sight that ROW does not answer PATTERN.
 * The outer expression of a private list cell is not its logical shape. */
static bool tf_elements_disagree(Atom *p, Atom *q) {
    return p->kind != ATOM_VAR && p->kind != ATOM_EXPR &&
        q->kind != ATOM_VAR && q->kind != ATOM_EXPR && !atom_eq(p, q);
}

static bool tf_row_misses(Atom *pattern, Atom *row) {
    /* A space that answers for the atoms it holds disagrees with none at sight. */
    if (g_match_spaces_custom || atom_is_carrier(row) || atom_is_carrier(pattern))
        return false;
    if (pattern->kind != ATOM_EXPR || row->kind != ATOM_EXPR)
        return tf_elements_disagree(pattern, row);
    if (row->expr.len != pattern->expr.len) return true;
    for (CettaExprIndex i = 0; i < pattern->expr.len; ++i)
        if (tf_elements_disagree(pattern->expr.elems[i], row->expr.elems[i])) return true;
    return false;
}

/* Whether the stored ROW, with variables of its own in SCOPE, answers PATTERN, as F's
 * reads find it, under the VALUES so far, to which it adds. */
static CettaMatchCompletion tf_row_met(const TfFire *f, Arena *arena, CettaFrameIdentityScope *scope,
                                       Atom *pattern, Atom *row, BindingsBuilder *values) {
    if (tf_row_misses(pattern, row)) return CETTA_MATCH_REFUTED;
    CettaFrameIdentity epoch = CETTA_FRAME_IDENTITY_NONE;
    if (atom_has_vars(row) && !cetta_frame_identity_scope_try(scope, &epoch))
        return CETTA_MATCH_INCOMPLETE;
    if (f->host->dialect != CETTA_TRANSFORM_DIALECT_PETTA || !petta_semantics_open_cons_built())
        return match_atoms_epoch_builder_checked(pattern, row, values, arena, epoch, UINT64_MAX);
    if (atom_has_vars(row) && !(row = atom_freshen_epoch(arena, row, epoch)))
        return CETTA_MATCH_INCOMPLETE;
    return petta_semantics_match_lowered_head(arena, pattern, row, values)
        ? CETTA_MATCH_MATCHED : CETTA_MATCH_REFUTED;
}

static CettaMatchCompletion tf_row_answers(const TfFire *f, Atom *pattern, Atom *row) {
    if (tf_row_misses(pattern, row)) return CETTA_MATCH_REFUTED;
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    Arena arena;
    arena_init_detached(&arena);
    CettaMatchCompletion found = CETTA_MATCH_INCOMPLETE;
    BindingsBuilder values;
    if (bindings_builder_init(&values, NULL)) {
        found = tf_row_met(f, &arena, &scope, pattern, row, &values);
        bindings_builder_free(&values);
    }
    arena_free(&arena);
    return found;
}

/* The two sides of a change part where the comparison gives up: what OTHERS change may
 * then have met PATTERN (tf_others_miss), and what the question changes ITSELF has not,
 * so that either way the answer is refused and never fires on something that went. */
static bool tf_itself_meets(const TfFire *f, Atom *pattern, Atom *row) {
    return !pattern || !row || tf_row_answers(f, pattern, row) == CETTA_MATCH_MATCHED;
}

/* ── What a question changes itself (TfOwn) ────────────────────────────── */

/* Equal atoms, but for the names of their variables, have one key. */
static uint64_t tf_atom_key(Atom *atom) {
    return atom_has_vars(atom) ? cetta_term_key_of_atom(atom) : atom_hash(atom);
}

static uint64_t tf_note_hash(uint64_t hash, const Space *space, Atom *pattern) {
    hash = (hash ^ (uint64_t)(uintptr_t)space) * UINT64_C(0x9e3779b97f4a7c15);
    return (hash ^ (hash >> 29u) ^ (pattern ? tf_atom_key(pattern) : 0u)) *
        UINT64_C(0xbf58476d1ce4e5b9);
}

/* The next slot of HASH after *AT looks. */
static struct TfNote *tf_note_slot(const TfNotes *notes, uint64_t hash, size_t *at) {
    struct TfNote *slot;
    do
        slot = &notes->slots[((hash >> 32u) + (*at)++) & (notes->width - 1u)];
    while (slot->entry && slot->hash != hash);
    return slot;
}

/* One more than the index that NOTES has next for HASH after *AT looks, or 0. */
static size_t tf_noted(const TfNotes *notes, uint64_t hash, size_t *at) {
    return notes->slots ? tf_note_slot(notes, hash, at)->entry : 0u;
}

/* What has the index LEN - 1 is found by HASH from now on. */
static bool tf_note_keep(TfNotes *notes, Arena *arena, uint64_t hash, size_t len) {
    if (notes->len * 2u >= notes->width) {
        TfNotes grown = {.width = notes->width ? notes->width * 2u : 16u, .len = notes->len};
        grown.slots = arena_alloc(arena, grown.width * sizeof(*grown.slots));
        if (!grown.slots) return false;
        memset(grown.slots, 0, grown.width * sizeof(*grown.slots));
        for (size_t i = 0u, at; i < notes->width; i++) {
            if (!notes->slots[i].entry) continue;
            struct TfNote *slot;
            for (at = 0u; (slot = tf_note_slot(&grown, notes->slots[i].hash, &at))->entry;) {}
            *slot = notes->slots[i];
        }
        *notes = grown;
    }
    struct TfNote *slot;
    for (size_t at = 0u; (slot = tf_note_slot(notes, hash, &at))->entry;) {}
    *slot = (struct TfNote){hash, len};
    notes->len++;
    return true;
}

/* ITEMS, of SIZE bytes each, with room for one more than LEN, or NULL. */
static void *tf_room(Arena *arena, void *items, size_t len, size_t *cap, size_t size) {
    if (len < *cap)
        return items;
    size_t wider = *cap ? *cap * 2u : 8u;
    void *room = wider <= SIZE_MAX / size ? arena_alloc(arena, wider * size) : NULL;
    if (room && len)
        memcpy(room, items, len * size);
    if (room)
        *cap = wider;
    return room;
}

/* What OWN says of the atom ID in SPACE, or NULL. */
static TfOwnRow *tf_own_says(const TfOwn *own, const Space *space, AtomId id) {
    if (!own || !own->row_len)
        return NULL;
    uint64_t hash = tf_note_hash(id, space, NULL);
    for (size_t at = 0u, found; (found = tf_noted(&own->row_at, hash, &at));) {
        TfOwnRow *its = &own->rows[found - 1u];
        if (its->space == space && its->id == id)
            return its;
    }
    return NULL;
}

/* Its own steps in the journal that has the step SERIAL, or NULL. */
static SpaceOwnSteps *tf_own_steps(const TfOwn *own, uint64_t serial) {
    if (!own || !own->step_len)
        return NULL;
    uint64_t hash = tf_note_hash(serial >> 32u, NULL, NULL);
    for (size_t at = 0u, found; (found = tf_noted(&own->step_at, hash, &at));)
        if (own->steps[found - 1u].generation == serial >> 32u)
            return &own->steps[found - 1u];
    return NULL;
}

/* CHANGE, which the journal has as a step, is one of its own.  NULL: out of memory. */
static const SpaceOwnSteps *tf_own_step(TfOwn *own, Arena *arena, SpaceOwnSteps *steps,
                                        const SpaceChange *change) {
    const uint64_t serial = change->serial;
    if (!steps) {
        steps = tf_room(arena, own->steps, own->step_len, &own->step_cap, sizeof(*steps));
        if (!steps)
            return NULL;
        own->steps = steps;
        steps = &own->steps[own->step_len++];
        *steps = (SpaceOwnSteps){.generation = serial >> 32u};
        if (!tf_note_keep(&own->step_at, arena, tf_note_hash(serial >> 32u, NULL, NULL),
                          own->step_len))
            return NULL;
    }
    if (change->kept) {
        if (steps->lost[1] != change->kept)
            steps->lost[0] = change->kept;
        steps->lost[1] = serial;
    }
    if (steps->len && steps->runs[steps->len - 1u][1] + 1u == serial) {
        steps->runs[steps->len - 1u][1] = serial;
        return steps;
    }
    void *runs = tf_room(arena, steps->runs, steps->len, &steps->cap, sizeof(*steps->runs));
    if (!runs)
        return NULL;
    steps->runs = runs;
    steps->runs[steps->len][0] = steps->runs[steps->len][1] = serial;
    steps->len++;
    return steps;
}

static TfOwn *tf_own(TfLetWalk *walk) {
    if (!walk->own && (walk->own = arena_alloc(walk->fire->scratch, sizeof(*walk->own))))
        *walk->own = (TfOwn){0};
    return walk->own;
}

/* Whether TAKE came before READ was judged last, or before the step SERIAL. */
static bool tf_take_before(const TfOwnTake *take, const TfServiceRead *read, uint64_t serial) {
    return take->at <= read->passed ||
        (take->step >> 32u == serial >> 32u && take->step < serial);
}

/* ── Several patterns asked for at once ────────────────────────────────── */

/* Whether READ, a leg, asked for a row: the legs before it had found the values with
 * which the row answers it.  The search goes from the row back to them. */
typedef struct {
    const TfFire *f;
    TfServiceRead *read;
    Atom *just;           /* NULL, or the row, which is a pattern: did it ask for just that? */
    uint64_t serial;      /* the step with which others have changed the row */
    Arena arena;
    CettaFrameIdentityScope *scope;
    BindingsBuilder values;
    Atom **met;           /* the row that each leg before it had found */
} TfLegAsked;

static bool tf_asked_before(const TfFire *f, TfServiceRead *read, const Space *space,
                            Atom *asked);

/* The leg has asked for the row with the rows that were MET.  Whether that counts: neither
 * had the question ended it itself, as it took a row, nor had it asked for the same before. */
static bool tf_leg_counts(TfLegAsked *q) {
    TfServiceRead *read = q->read;
    const TfOwn *own = read->own;
    BindingsBuilder values;
    if ((!q->just && (!own || !own->take_len)) || !bindings_builder_init(&values, NULL))
        return !q->just;
    bool known = true;
    for (size_t i = 0u; known && i < read->leg; i++)
        known = tf_row_met(q->f, &q->arena, q->scope, read->legs->patterns->expr.elems[i],
                           q->met[i], &values) == CETTA_MATCH_MATCHED;
    Atom *asked = known ? bindings_apply_if_vars(bindings_builder_bindings(&values), &q->arena,
                                                 read->pattern) : NULL;
    const Space *space = tf_named_space(read->token.space);
    bool counts = q->just ? asked && atom_alpha_eq(asked, q->just) : true;
    for (size_t i = read->looked; !q->just && asked && counts && i < own->take_len; i++) {
        const TfOwnTake *take = &own->takes[i];
        counts = take->space != space || !tf_take_before(take, read, q->serial) ||
            !tf_itself_meets(q->f, asked, take->row);
    }
    if (!q->just && asked && counts)
        counts = !tf_asked_before(q->f, read, space, asked);
    bindings_builder_free(&values);
    return counts;
}

static CettaMatchCompletion tf_leg_search(TfLegAsked *q, size_t at) {
    if (at == q->read->leg)
        return tf_leg_counts(q) ? CETTA_MATCH_MATCHED : CETTA_MATCH_REFUTED;
    const TfLeg *leg = &q->read->legs->at[at];
    ArenaMark origin = arena_mark(&q->arena);
    Atom *pattern = bindings_apply_if_vars(bindings_builder_bindings(&q->values), &q->arena,
                                           q->read->legs->patterns->expr.elems[at]);
    Atom **rows = leg->rows;
    CettaCount len = leg->row_len;
    if (!pattern ||
        (!rows && (!leg->since || !leg->since->space ||
                   !space_guard_admits(leg->since->space, space_observation_mode(leg->since->space)) ||
                   !space_entry_candidates(leg->since, pattern, &rows, &len))))
        return CETTA_MATCH_INCOMPLETE;
    CettaMatchCompletion asked = CETTA_MATCH_REFUTED;
    for (CettaCount i = 0u; asked == CETTA_MATCH_REFUTED && i < len; i++) {
        uint32_t mark = bindings_builder_save(&q->values);
        ArenaMark row = arena_mark(&q->arena);
        asked = tf_row_met(q->f, &q->arena, q->scope, pattern, rows[i], &q->values);
        q->met[at] = rows[i];
        if (asked == CETTA_MATCH_MATCHED)
            asked = tf_leg_search(q, at + 1u);
        bindings_builder_rollback(&q->values, mark);
        arena_reset(&q->arena, row);
    }
    if (rows != leg->rows)
        free(rows);
    arena_reset(&q->arena, origin);
    return asked;
}

/* Whether the leg READ asked for ROW, and that counts.  INCOMPLETE: it cannot be told what
 * the legs before had found. */
static CettaMatchCompletion tf_leg_asked(const TfFire *f, TfServiceRead *read, Atom *row,
                                         Atom *just, uint64_t serial) {
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    TfLegAsked q = {.f = f, .read = read, .just = just, .serial = serial, .scope = &scope};
    arena_init_detached(&q.arena);
    CettaMatchCompletion asked = CETTA_MATCH_INCOMPLETE;
    q.met = arena_alloc(&q.arena, (read->leg + 1u) * sizeof(*q.met));
    if (q.met && bindings_builder_init(&q.values, NULL)) {
        asked = tf_row_met(f, &q.arena, &scope, read->pattern, row, &q.values);
        if (asked == CETTA_MATCH_MATCHED)
            asked = tf_leg_search(&q, 0u);
        bindings_builder_free(&q.values);
    }
    arena_free(&q.arena);
    return asked;
}

/* Whether the question had asked SPACE for just ASKED before READ, alone or with the
 * values that a leg gets.  That is a condition, or the question has ended it itself. */
static bool tf_asked_before(const TfFire *f, TfServiceRead *read, const Space *space,
                            Atom *asked) {
    const TfOwn *own = read->own;
    if (!asked || !own || !own->take_len || !own->joins)
        return false;
    read->again = true;
    bool before = false;
    for (TfServiceRead *at = read->before; at && !before; at = at->before) {
        if (!at->pattern || (!at->legs && !read->legs) || tf_named_space(at->token.space) != space)
            continue;
        before = at->legs ? tf_leg_asked(f, at, asked, asked, 0u) == CETTA_MATCH_MATCHED
                          : atom_alpha_eq(at->pattern, asked);
    }
    return before;
}

/* A READ of SPACE that is judged: rows that others have changed. */
typedef struct {
    TfFire *f;
    TfServiceRead *read;
    const Space *space;     /* as the program names it */
    bool ended;             /* the question had ended READ itself before they did */
} TfJudged;

static bool tf_others_miss(void *raw, Atom *pattern, Atom *row) {
    return tf_row_answers(((const TfJudged *)raw)->f, pattern, row) == CETTA_MATCH_REFUTED;
}

/* Others' step SERIAL with a ROW that answers PATTERN is nothing that READ asked for, or
 * nothing any more. */
static bool tf_others_pass(void *raw, Atom *pattern, Atom *row, uint64_t serial) {
    TfJudged *judged = raw;
    TfServiceRead *read = judged->read;
    const TfOwn *own = read->own;
    if (read->legs)
        return tf_leg_asked(judged->f, read, row, NULL, serial) == CETTA_MATCH_REFUTED;
    for (; own && !read->ended && read->looked < own->take_len; read->looked++) {
        const TfOwnTake *take = &own->takes[read->looked];
        if (take->space == judged->space && tf_itself_meets(judged->f, pattern, take->row))
            read->ended = read->looked + 1u;
    }
    bool passes = (read->ended && tf_take_before(&own->takes[read->ended - 1u], read, serial)) ||
        tf_asked_before(judged->f, read, judged->space, pattern);
    judged->ended |= passes;
    return passes;
}

static int64_t tf_own_copies(void *raw, AtomId id, uint64_t *at) {
    const TfJudged *judged = raw;
    const TfServiceRead *read = judged->read;
    const TfOwnRow *its = tf_own_says(read->own, judged->space, id);
    if (!its)
        return 0;
    const uint64_t since = its->since ? its->since : read->landed;
    const int64_t then = its->since ? its->then : its->now;
    if (since >> 32u == *at >> 32u) {
        if (since > *at)
            return 0;
        *at = since;
        return then;
    }
    /* They were there when the step that is asked copied the space. */
    *at = *at >> 32u << 32u;
    return space_own_copies(judged->space, id, tf_own_steps(read->own, since), since, then,
                            UINT64_MAX);
}

/* Whether nothing that others have changed since SINCE is news to READ; *RANK: see
 * tf_service_current. */
static inline __attribute__((always_inline)) bool tf_others_left(TfFire *f, TfServiceRead *read,
        const SpaceEntry *since, size_t *rank) {
    static const SpaceEntryReader question = {tf_others_miss, tf_own_copies, tf_others_pass};
    TfJudged judged = {f, read, tf_named_space(since->space), false};
    if (!space_entry_pattern_current(since, read->pattern, rank,
                                     tf_own_steps(read->own, since->serial), &question, &judged))
        return false;
    read->over |= judged.ended;
    return true;
}

/* Whether SPACE, of which READ has seen nothing, has no row that answers it but those
 * that the question has put there itself. */
static __attribute__((noinline, cold)) bool tf_rows_miss(TfFire *f, TfServiceRead *read,
                                                         Space *space) {
    TfJudged judged = {f, read, tf_named_space(space), false};
    TfOwn *own = read->own;
    const size_t walk = ++own->walks;
    const SpaceEntry *now = own->row_len ? tf_direct_open(&f->direct, f->scratch, space) : NULL;
    const SpaceReadToken moment = space_read_token(space);
    CettaIndex length = space_length64(space);
    for (CettaIndex i = 0u; i < length; ++i) {
        if (!tf_spend(f)) return false;
        Atom *row = space_get_at64(space, i);
        if (!row) return false;
        if (read->pattern && tf_others_miss(&judged, read->pattern, row)) continue;
        TfOwnRow *its = now ? tf_own_says(own, judged.space, space_get_atom_id_at64(space, i))
                            : NULL;
        if (its && its->walk != walk) {
            uint64_t since = now->serial;
            its->walk = walk;
            its->left = tf_own_copies(&judged, its->id, &since);
            its->left = space_own_copies(space, its->id, tf_own_steps(own, since), since,
                                         its->left, UINT64_MAX);
        }
        if ((!its || its->left-- <= 0) && !tf_others_pass(&judged, read->pattern, row, 0u))
            return false;
    }
    return space_read_token_is_current(moment);
}

/* What SPACE, a plain one, has for PATTERN now is kept with LEG. */
static bool tf_leg_rows(TfFire *f, TfLeg *leg, Space *space, Atom *pattern) {
    CettaIndex *found = NULL;
    CettaCount len = space_match_candidates64(space, pattern, &found);
    leg->rows = arena_alloc(f->scratch, (len + 1u) * sizeof(*leg->rows));
    bool kept = leg->rows != NULL;
    for (CettaIndex i = 0u; kept && i < len; i++) {
        Atom *row = space_match_candidate_at64(space, found[i]);
        if (row && tf_row_misses(pattern, row)) continue;
        kept = row && (leg->rows[leg->row_len++] = atom_deep_copy(f->scratch, row));
    }
    free(found);
    return kept;
}

/* The question has read E, which is a condition of its answers. */
static bool tf_question_notes(TfLetWalk *walk, TfEntry e) {
    TfFire *f = walk->fire;
    e.first_reply = tf_prior_replies(walk);
    f->conditions_kept = true;
    if (e.access == TF_PROBE) {
        e.observation->before = walk->own->reads;
        walk->own->reads = e.observation;
        walk->own->joins = walk->own->joins || e.observation->legs;
    }
    return tf_entries_push(&f->entries, e);
}

/* The question has read E, a state, or has only SET it. */
static bool tf_question_notes_state(TfLetWalk *walk, TfEntry e, bool set) {
    e.fate = arena_alloc(walk->fire->scratch, sizeof(*e.fate));
    if (!e.fate)
        return false;
    *e.fate = set ? TF_SET : TF_RESTS;
    return tf_question_notes(walk, e);
}

/* The question of WALK reads at EDITS, with all that it has changed so far. */
static bool tf_service_begins(TfLetWalk *walk, TfServiceRead *read, const SpaceEntry *edits) {
    TfOwn *own = tf_own(walk);
    if (!own)
        return false;
    read->edits = edits;
    read->own = own;
    read->passed = own->len;
    read->looked = own->take_len;
    return true;
}

/* E notes what is read of SPACE, or where a step's copy stands for it, by PATTERN, or
 * without one.  Asked for again it is no other condition, also where the question has
 * changed something there itself. */
static bool tf_note_is(const TfEntry *e, const Space *space, Atom *pattern) {
    const TfServiceRead *seen = e->observation;
    if (tf_named_space(e->space) != tf_named_space(space) || seen->legs) return false;
    return pattern ? seen->pattern && atom_alpha_eq(seen->pattern, pattern) : !seen->pattern;
}

/* E notes one of the LEN patterns that are ASKED for at once, the tuple PATTERNS. */
static bool tf_note_is_of(const TfEntry *e, const CettaEvalReadLeg *asked, size_t len,
                          Atom *patterns) {
    const TfLegs *legs = e->observation->legs;
    bool same = legs && legs->patterns->expr.len == len;
    for (size_t i = 0u; same && i < len; i++)
        same = tf_named_space(legs->at[i].space) == tf_named_space(asked[i].read.space);
    return same && atom_alpha_eq(legs->patterns, patterns);
}

/* What the legs before the last find can lead them elsewhere now than E notes. */
static bool tf_legs_lead_on(const TfEntry *e, const CettaEvalReadLeg *asked, size_t len) {
    const TfLeg *legs = e->observation->legs->at;
    bool written = false;
    for (size_t i = 0u; !written && i + 1u < len; i++)
        written = legs[i].since && (legs[i].since->space != asked[i].read.space ||
                                    space_entry_written(legs[i].since));
    return written;
}

/* The next entry of HASH after *AT looks, or NULL. */
static const TfEntry *tf_noted_entry(const TfLetWalk *walk, uint64_t hash, size_t *at) {
    size_t entry = tf_noted(&walk->notes, hash, at);
    return entry ? &walk->fire->entries.items[entry - 1u] : NULL;
}

/* The question's last entry is found by HASH from now on, in place of WAS, if any, which
 * is one more than the index of another. */
static bool tf_entry_keep(TfLetWalk *walk, uint64_t hash, size_t was) {
    const size_t last = walk->fire->entries.len;
    struct TfNote *slot;
    for (size_t at = 0u; was && (slot = tf_note_slot(&walk->notes, hash, &at))->entry;)
        if (slot->entry == was) {
            slot->entry = last;
            return true;
        }
    return tf_note_keep(&walk->notes, walk->fire->scratch, hash, last);
}

/* Whether the answers of a pattern are the rows SPACE has. */
static bool tf_space_answers_by_rows(const Space *space) {
    return (!space->overlay_base || space_layer_has_cursor(space)) &&
        space->match_backend.kind == SPACE_ENGINE_NATIVE && !space_reads_type_evidence(space);
}

/* Whether what F's question asks of SPACE by PATTERN is noted as that and not as all. */
static bool tf_notes_part(const TfFire *f, const Space *space, Atom *pattern) {
    return pattern && !tf_is_comma(pattern) && tf_space_answers_by_rows(space) &&
        !f->host->logic;
}

/* A service can read a space that never appeared in a source pattern.
 * Retain those reads with the discharged premise, including a failed
 * lookup. A nested continuation gets its own scope. */
static bool tf_question_reads(TfLetWalk *walk, SpaceReadToken read, Atom *pattern,
                              bool copied) {
    TfFire *f = walk->fire;
    if (!read.space) return true;
    bool specific = tf_notes_part(f, read.space, pattern);
    if (!specific) pattern = NULL;
    uint64_t hash = tf_note_hash(0u, tf_named_space(read.space), pattern);
    const TfEntry *e;
    for (size_t at = 0u; (e = tf_noted_entry(walk, hash, &at));)
        if (tf_note_is(e, read.space, pattern)) {
            e->observation->copied = e->observation->copied && copied;
            return true;
        }
    TfServiceRead *held = arena_alloc(f->scratch, sizeof(*held));
    if (!held || !space_retain_in_arena(read.space, f->scratch)) return false;
    *held = (TfServiceRead){.token = read, .copied = copied};
    if (specific)
        space_look_ask_matches(read.space, pattern);
    CETTA_LOOK_COVER_WHERE(said, specific);
    if (specific) {
        held->length = space_length64(read.space);
        held->pattern = atom_deep_copy(f->scratch, pattern);
        if (!held->pattern) return false;
        /* A direct projection can return one answer per occurrence. Its
         * siblings can take different rows before this result is used. */
        Atom *call = walk->resolved;
        held->projected = call && call->kind == ATOM_EXPR && call->expr.len == 4u &&
            atom_is_symbol(call->expr.elems[0], "match") &&
            call->expr.elems[3]->kind == ATOM_VAR &&
            atom_alpha_eq(call->expr.elems[2], pattern);
    }
    const SpaceEntry *edits = tf_direct_open(&f->direct, f->scratch, (Space *)read.space);
    const bool current = edits && space_read_token_is_current(read);
    /* A table can have read the whole before now: from then on nobody has followed it. */
    if (!edits || (specific && !current) ||
        !tf_service_begins(walk, held, current ? edits : NULL))
        return false;
    return tf_question_notes(walk, (TfEntry){.access = TF_PROBE,
        .space = (Space *)read.space, .observation = held}) && tf_entry_keep(walk, hash, 0u);
}

static bool tf_observe_match(void *raw, SpaceReadToken read, Atom *pattern) {
    return tf_question_reads(raw, read, pattern, false);
}

static bool tf_observe_reply(void *raw, SpaceReadToken read) {
    return tf_question_reads(raw, read, NULL, false);
}

/* The questions of F go by SPACE from here on: by its definitions or, COPIED, by all that
 * is there. */
static bool tf_goes_by(TfFire *f, Space *space, bool copied) {
    TfElsewhere *at = f->elsewhere;
    while (at && (at->space != space || at->copied != copied))
        at = at->next;
    if (at)
        return true;
    at = arena_alloc(f->scratch, sizeof(*at));
    if (!at || !space_retain_in_arena(space, f->scratch))
        return false;
    *at = (TfElsewhere){.space = space, .copied = copied, .next = f->elsewhere};
    tf_elsewhere_now(at, tf_in_step(f->host, space));
    f->elsewhere = at;
    return true;
}

/* All of a space is read, and the question has less of it: it asks a copy in its place, or
 * is given what a table has kept.  One that only looks needs what its answers show: it is
 * asked again once the space has changed.  One that does something rests on all of it.  What
 * it has made itself, as a union that another is made of, nobody else changes. */
static bool tf_observe_copied(void *raw, SpaceReadToken read) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    return (!f->asks_again || space_instance_id(read.space) >= walk->reads.next_space ||
            tf_goes_by(f, tf_named_space(read.space), true)) &&
        tf_question_reads(walk, read, NULL, f->asks_again);
}

/* READ is what its question, which only looked, has seen in a copy. */
static bool tf_read_in_copy(const TfServiceRead *read) {
    return read->copied && !read->own->happened;
}

/* The LEN patterns of ASKED are asked for at once, each with the values that those before
 * it find.  The first asks as it stands.  What another asks for shows when it is judged:
 * what the legs before it had is kept, as the point where it was read or, where nobody
 * will know that, as the rows. */
static bool tf_observe_legs(void *raw, const CettaEvalReadLeg *asked, size_t len) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    Atom **elems = arena_alloc(f->scratch, len * sizeof(*elems));
    if (!elems) return false;
    uint64_t hash = len;
    bool inner = false;
    for (size_t i = 0u; i < len; i++) {
        elems[i] = asked[i].pattern;
        hash = tf_note_hash(hash, tf_named_space(asked[i].read.space), NULL);
        inner = inner || asked[i].read.space->inner || asked[i].space != asked[i].read.space;
    }
    Atom *patterns = atom_expr(f->scratch, elems, (CettaExprLen)len);
    if (!patterns) return false;
    hash = tf_note_hash(hash, NULL, patterns);
    bool noted = false;
    size_t was = 0u;
    for (size_t at = 0u, entry; !inner && !was && (entry = tf_noted(&walk->notes, hash, &at));) {
        const TfEntry *e = &f->entries.items[entry - 1u];
        if (!tf_note_is_of(e, asked, len, patterns)) continue;
        if (!tf_legs_lead_on(e, asked, len)) return true;
        was = entry;
    }
    TfLegs *legs = arena_alloc(f->scratch, sizeof(*legs) + len * sizeof(legs->at[0]));
    if (!legs || !(patterns = atom_deep_copy(f->scratch, patterns))) return false;
    legs->patterns = patterns;
    CETTA_LOOK_COVER(asked_where_it_is_read);
    for (size_t i = 0u; i < len; i++) {
        Space *space = (Space *)asked[i].read.space;
        TfLeg *leg = &legs->at[i];
        *leg = (TfLeg){.space = space};
        Atom *pattern = patterns->expr.elems[i];
        bool part = !space->inner && tf_notes_part(f, space, pattern);
        if ((space->inner || asked[i].space != space) && i + 1u < len &&
            tf_notes_part(f, asked[i].space, pattern) &&
            !space_has_dependencies(asked[i].space) &&
            !tf_leg_rows(f, leg, asked[i].space, pattern))
            return false;
        for (size_t k = 0u; part && !leg->since && k < i; k++)
            leg->since = legs->at[k].space == space ? legs->at[k].since : NULL;
        if (part && !leg->since &&
            (!space_retain_in_arena(space, f->scratch) ||
             !(leg->since = tf_direct_open(&f->direct, f->scratch, space)) ||
             !space_read_token_is_current(asked[i].read)))
            return false;
        if (space->inner) continue;
        if (!i || !part) {
            if (!tf_observe_match(raw, asked[i].read, part ? pattern : NULL)) return false;
            continue;
        }
        TfServiceRead *held = arena_alloc(f->scratch, sizeof(*held));
        if (!held) return false;
        *held = (TfServiceRead){.token = asked[i].read, .pattern = pattern, .legs = legs,
            .leg = i, .length = space_length64(space)};
        if (!tf_service_begins(walk, held, leg->since) ||
            !tf_question_notes(walk, (TfEntry){.access = TF_PROBE, .space = space,
                .observation = held}) || (!noted && !tf_entry_keep(walk, hash, was)))
            return false;
        noted = true;
    }
    return true;
}

static bool tf_admits(const Space *space) {
    return space_guard_admits(space, space_observation_mode(space));
}

static bool tf_read_hold_slow(TfFire *f, CettaGuardSection *section, const TfServiceRead *read,
                              const Space *space) {
    const Space *named = tf_named_space(space);
    if (!tf_admits(space) || !tf_admits(named))
        return false;
    if (named == space && !read->legs && !read->again) {
        space_guard_section_open_asked(section, space);
        return true;
    }
    ArenaMark before = arena_mark(f->scratch);
    TfHold hold = {.host = f->host, .arena = f->scratch};
    bool held = tf_hold_asked(&hold, (Space *)space) && tf_hold_legs(&hold, read);
    for (const TfServiceRead *at = read->again ? read->before : NULL; held && at; at = at->before)
        if (at->legs && tf_named_space(at->token.space) == tf_named_space(space))
            held = tf_hold_legs(&hold, at);
    CETTA_LOOK_COVER(asked);
    if (held)
        space_guard_section_enter_spaces(section, hold.spaces, hold.modes, hold.len);
    arena_reset(f->scratch, before);
    return held;
}

/* READ is judged at one moment: SPACE is held, and what the legs before it read.  Not
 * where a name has come to lead there while the firing holds its spaces. */
static inline bool tf_read_hold(TfFire *f, CettaGuardSection *section, const TfServiceRead *read,
                                const Space *space) {
    return !CETTA_COORDINATION_ACTIVE() || tf_read_hold_slow(f, section, read, space);
}

/* READ stands in SPACE as that is, its row at the ordinal RANK, and so it is as
 * if it were made now: what came before is not looked at again.  The caller holds
 * SPACE since it judged.  Where the legs before it had looked stays as it was. */
static void tf_service_renew(TfFire *f, TfServiceRead *read, Space *space, size_t rank) {
    if (!read->token.space)
        return;
    CETTA_LOOK_COVER(asked);    /* READ's own pattern */
    const SpaceEntry *edits = f->direct ? &f->direct->entry : NULL;
    if (!edits || edits->space != space || space_entry_written(edits))
        edits = tf_direct_open(&f->direct, f->scratch, space);
    if (!edits)
        return;
    read->token = space_read_token(space);
    read->length = space_length64(space);
    read->rank = rank;
    read->edits = edits;
    read->passed = read->own->len;
}

/* Whether SPACE, which nobody has followed, has only got rows since READ, and none that
 * answers it. */
static __attribute__((noinline, cold)) bool tf_rows_added_miss(TfFire *f, TfServiceRead *read,
                                                               Space *space) {
    const SpaceReadToken moment = space_read_token(space);
    CettaCount length = space_length64(space);
    if (!space_read_token_prefix_intact(read->token) || length <= read->length) return false;
    TfJudged judged = {f, read, tf_named_space(space), false};
    for (CettaIndex i = read->length; i < length; ++i) {
        if (!tf_spend(f)) return false;
        Atom *added = space_get_at64(space, i);
        if (!added || !(tf_others_miss(&judged, read->pattern, added) ||
                        tf_others_pass(&judged, read->pattern, added, 0u)))
            return false;
    }
    return space_read_token_is_current(moment);
}

/* Preserve the order and multiplicity of a whole answer bag. For a
 * projected row, the journal also distinguishes removal and reinsertion
 * from the consumption of an unrelated row; *RANK becomes the row's ordinal
 * now. Never call the premise here. */
static bool tf_service_current(TfFire *f, TfServiceRead *read, Space *space,
                               size_t *rank) {
    if (read->pattern && space == read->token.space)
        space_look_ask_matches(space, read->pattern);
    CETTA_LOOK_COVER_WHERE(asked, read->pattern && space == read->token.space);
    *rank = read->rank;
    if (read->token.space && space_read_token_is_current(read->token)) return true;
    if (!space) return !read->token.space;
    /* Judged at one moment: what others write into SPACE meanwhile, which can be
     * no change to READ at all, comes after it. */
    __attribute__((cleanup(cetta_guard_section_close))) CettaGuardSection moment = {0};
    if (!tf_read_hold(f, &moment, read, space) ||
        (read->pattern && !tf_space_answers_by_rows(space))) return false;
    cetta_guard_stretch();
    if (!read->token.space) return tf_rows_miss(f, read, space);
    if (space_instance_id(space) != read->token.instance_id) return false;
    if (!read->edits || !tf_others_left(f, read, read->edits, rank)) {
        *rank = read->rank;
        if (!read->pattern || !tf_rows_added_miss(f, read, space)) return false;
    }
    tf_service_renew(f, read, space, *rank);
    return true;
}

/* The name that READ asked for leads to NAMED now.  Whether that has nothing of it but
 * what is the question's own; READ goes on from there. */
static bool tf_service_moves(TfFire *f, TfServiceRead *read, Space *named) {
    __attribute__((cleanup(cetta_guard_section_close))) CettaGuardSection moment = {0};
    if (!named || !tf_read_hold(f, &moment, read, named) || !tf_rows_miss(f, read, named) ||
        !space_retain_in_arena(named, f->scratch))
        return false;
    tf_service_renew(f, read, named, read->rank);
    return true;
}

/* Whether all that has changed in the thread's own COPY of what READ has read, which goes
 * on from there, is nothing to it. */
static bool tf_copy_current(TfFire *f, TfServiceRead *read, const CettaTransformCopy *copy,
                            size_t *rank) {
    __attribute__((cleanup(cetta_guard_section_close))) CettaGuardSection moment = {0};
    if (!tf_read_hold(f, &moment, read, copy->space) ||
        (read->pattern && !tf_space_answers_by_rows(copy->space)) ||
        !tf_others_left(f, read, copy->changes, rank))
        return false;
    if (space_retain_in_arena(copy->space, f->scratch))
        tf_service_renew(f, read, copy->space, *rank);
    return true;
}

/* Whether what E, a probe, read stands: as others see it, and, INSIDE a step of
 * the thread, against all that this has written since where it was read before
 * the step wrote there.  *RANK: see tf_service_current. */
static bool tf_probe_stands(TfFire *f, const TfEntry *e, bool inside, size_t *rank) {
    const CettaTransformHost *host = f->host;
    TfServiceRead *read = e->observation;
    *rank = read->rank;
    if (read->fallen || read->over)
        return !read->fallen;
    Space *space = (Space *)read->token.space, *named = NULL;
    CettaTransformCopy own = {0};
    bool copied = inside && space && host->step_copy(host->context, space, &own);
    if (e->space_ref && !host->resolve_space(host->context, e->space_ref, &named))
        return false;
    space = space ? space : named;
    const bool elsewhere = e->space_ref && named != (copied ? own.space : space);
    bool stands, again;
    do {
        again = read->again;
        stands = tf_service_current(f, read, space, rank);
    } while (!stands && read->again != again && !f->interrupted);
    if (!stands || (copied && own.changed && !tf_copy_current(f, read, &own, rank)) ||
        (elsewhere && !tf_service_moves(f, read, named))) {
        read->fallen = !f->interrupted;
        return false;
    }
    return true;
}

/* The question has put copies of the atom ID into SPACE, the first of them, as it says
 * from the step SINCE on. */
static TfOwnRow *tf_own_puts(TfOwn *own, Arena *arena, Space *space, AtomId id, uint64_t since) {
    TfOwnRow *rows = tf_room(arena, own->rows, own->row_len, &own->row_cap, sizeof(*rows));
    if (!rows || !space_retain_in_arena(space, arena))
        return NULL;
    own->rows = rows;
    own->rows[own->row_len++] = (TfOwnRow){.space = space, .id = id, .since = since, .last = since};
    return tf_note_keep(&own->row_at, arena, tf_note_hash(id, space, NULL), own->row_len)
        ? &own->rows[own->row_len - 1u] : NULL;
}

/* The question changes the space CHANGED itself. */
static bool tf_observe_written(void *raw, Space *changed, const SpaceChange *change) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    Arena *arena = f->scratch;
    TfOwn *own = tf_own(walk);
    if (!own)
        return false;
    own->len++;
    SpaceOwnSteps *steps = tf_own_steps(own, change->serial);
    const SpaceEntry *from = NULL;
    /* From here on the journal has what others change there meanwhile.  A space that only
     * imports the changed one is not held. */
    if (!steps && space_guard_admits(changed, CETTA_GUARD_WRITE) &&
        !(from = tf_direct_open(&f->direct, arena, changed)))
        return false;
    const SpaceOwnSteps *now = change->serial ? tf_own_step(own, arena, steps, change) : NULL;
    if (change->serial && !now)
        return false;
    Space *space = tf_named_space(changed);
    const AtomId id = change->id;
    TfOwnRow *its = id == CETTA_ATOM_ID_NONE ? NULL : tf_own_says(own, space, id);
    if (id != CETTA_ATOM_ID_NONE && !its && change->delta > 0 && (now || from)) {
        its = tf_own_puts(own, arena, space, id, now ? change->serial - 1u : from->serial);
        if (!its)
            return false;
        its->then = now ? 0 : change->delta;
    }
    /* Of equal copies its own go first, and others can have taken them meanwhile. */
    if (its && change->delta < 0 && its->now &&
        !space_own_steps_hold(now, its->last + 1u, change->serial))
        its->now = space_own_copies(changed, id, now, its->since, its->then, change->serial);
    const int64_t left = (its ? its->now : 0) + change->delta;
    if (its) {
        its->now = left > 0 ? left : 0;
        its->last = change->serial;
    }
    if (left > 0 || (left == 0 && change->delta))
        return true;
    /* It takes what was there without it.  Copied from its record, the row leaves no
     * decoded atom behind; one that holds a space or a handle has none, and is an atom. */
    const TermUniverse *universe = changed->native.universe;
    Atom *row = id == CETTA_ATOM_ID_NONE ? NULL
        : tu_hdr(universe, id) ? term_universe_copy_atom(universe, arena, id)
        : atom_deep_copy(arena, term_universe_peek_atom(universe, id));
    TfOwnTake *takes = tf_room(arena, own->takes, own->take_len, &own->take_cap, sizeof(*takes));
    if (!takes || (!row && id != CETTA_ATOM_ID_NONE) || !space_retain_in_arena(space, arena))
        return false;
    own->takes = takes;
    own->takes[own->take_len++] = (TfOwnTake){space, row, own->len, change->serial};
    return true;
}

static bool tf_observe_location(void *raw, Atom *location, Atom *pattern,
                                SpaceReadToken created) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    if (pattern && (tf_is_comma(pattern) || f->host->logic))
        pattern = NULL;
    for (size_t i = walk->slot; i < f->entries.len; ++i) {
        TfEntry *e = &f->entries.items[i];
        if (e->access != TF_PROBE || e->space || !atom_eq(e->space_ref, location)) continue;
        if (!created.space) {
            Atom *seen = e->observation->pattern;
            if (seen ? pattern && atom_eq(seen, pattern) : !pattern) return true;
            continue;
        }
        /* The first write in an empty logical location materializes it.
         * Keep the name as well as the new physical identity. */
        Space *space = (Space *)created.space;
        TfServiceRead *read = e->observation;
        const SpaceEntry *edits = tf_direct_open(&f->direct, f->scratch, space);
        if (!edits || !space_retain_in_arena(space, f->scratch) ||
            !tf_service_begins(walk, read, edits))
            return false;
        read->token = created;
        read->length = space_length64(space);
        e->space = space;
    }
    if (created.space) return true;
    Atom *name = atom_deep_copy(f->scratch, location);
    TfServiceRead *pending = arena_alloc(f->scratch, sizeof(*pending));
    if (!name || !pending) return false;
    *pending = (TfServiceRead){0};
    if (pattern) {
        pending->pattern = atom_deep_copy(f->scratch, pattern);
        if (!pending->pattern) return false;
    }
    return tf_service_begins(walk, pending, NULL) &&
        tf_question_notes(walk, (TfEntry){.access = TF_PROBE, .space_ref = name,
            .observation = pending});
}

/* Whether CELL holds IMAGE. */
static bool tf_state_stands(StateCell *cell, const StateCellImage *image) {
    StateCellSnapshot now = {0};
    bool stands = state_cell_snapshot_acquire(cell, &now) && now.image == image;
    state_cell_snapshot_release(&now);
    return stands;
}

/* Pin the actual image, so changing a cell and changing it back still
 * invalidates a prior answer.  A null image: the question is about to change
 * the cell, and what it has read there says no more than until now. */
static bool tf_observe_state(void *raw, StateCell *cell, StateCellImage *image) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    for (size_t i = walk->slot; i < f->entries.len; ++i) {
        const TfEntry *e = &f->entries.items[i];
        if (e->access != TF_STATE || e->cell != cell) continue;
        if (!image && *e->fate == TF_RESTS)
            *e->fate = tf_state_stands(cell, e->image) ? TF_SET : TF_FALLEN;
        return true;
    }
    StateCellSnapshot snapshot = {.image = image};
    StateCellLease lease = state_cell_lease_into(f->scratch, cell);
    if (!image && lease == STATE_CELL_UNMANAGED) return true;
    return lease == STATE_CELL_HELD &&
        (!image || state_cell_snapshot_retain_into(f->scratch, &snapshot)) &&
        tf_question_notes_state(walk, (TfEntry){.access = TF_STATE, .cell = cell,
            .image = image}, !image);
}

/* PeTTa locations have a per-name revision. Two unrelated counters
 * need not block one another. Only compare within the same registry.
 * Each write counts one, and WRITTEN says that the question has just made one. */
static bool tf_observe_named(void *raw, Registry *registry, const Atom *name, bool written) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    if (!f->host->named_registry || f->host->named_registry() != registry) return true;
    for (size_t i = walk->slot; i < f->entries.len; ++i) {
        const TfEntry *e = &f->entries.items[i];
        if (e->access != TF_NAMED || e->named->registry != registry ||
            !atom_eq(e->named->name, (Atom *)name)) continue;
        if (written && *e->fate == TF_RESTS)
            *e->fate = registry_state_revision(registry, name) == e->named->revision + 1u
                ? TF_SET : TF_FALLEN;
        return true;
    }
    TfNamedRead *saved = arena_alloc(f->scratch, sizeof(*saved));
    if (!saved) return false;
    *saved = (TfNamedRead){registry, atom_deep_copy(f->scratch, (Atom *)name),
                          registry_state_revision(registry, name)};
    return saved->name && tf_question_notes_state(walk,
        (TfEntry){.access = TF_NAMED, .named = saved}, written);
}

/* The question of the walk RAW goes on by the definitions of SPACE. */
static bool tf_observe_definitions(void *raw, Space *space) {
    TfFire *f = ((TfLetWalk *)raw)->fire;
    if (!f->asks_again || space == f->program.theory.space)
        return true;
    /* What the code lays over a space for itself, nobody else changes. */
    while (space->stands_for ||
           (space->overlay_base && !space->lifetime.ops && !space->laid_by_transaction))
        space = space->stands_for ? space->stands_for : (Space *)space->overlay_base;
    return space == f->host->program || tf_goes_by(f, space, false);
}

static void tf_observe_ended(void *raw, const Space *space);

/* What the code of WALK's question reads and changes is noted from here to
 * tf_question_leave.  With LOOKS it changes nothing. */
static void tf_question_enter(TfLetWalk *walk, CettaEvalOnlyLooks *looks) {
    const CettaTransformHost *host = walk->fire->host;
    if (walk->fire->propose || !host->read_enter || !host->read_leave)
        return;
    walk->reads = (CettaEvalReadScope){
        .observe = tf_observe_reply, .match = tf_observe_match, .legs = tf_observe_legs,
        .copied = tf_observe_copied,
        .context = walk, .location = tf_observe_location,
        .state = tf_observe_state, .named = tf_observe_named,
        .written = tf_observe_written, .ended = tf_observe_ended,
        .definitions = tf_observe_definitions, .looks = looks};
    host->read_enter(&walk->reads);
}

/* Whether WALK's question has happened: it has done something, or has asked for a change
 * that there was nothing to make.  Then its answers stand. */
static bool tf_question_happened(const TfLetWalk *walk) {
    return walk->reads.acted || walk->reads.wrote;
}

static void tf_question_leave(TfLetWalk *walk) {
    if (!walk->reads.observe)
        return;
    walk->fire->host->read_leave(&walk->reads);
    if (walk->own)
        walk->own->happened = tf_question_happened(walk);
    if (walk->reads.incomplete)
        walk->fire->interrupted = true;
}

/* The question of WALK under the bindings so far, and the variables that its code
 * may still bind.  False: out of memory. */
static bool tf_let_resolve(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    Atom *code = walk->conjunct->expression;
    walk->resolved = atom_has_vars(code) ? tf_apply(f, code) : code;
    if (!walk->resolved || !f->host->evaluate_bound || !atom_has_vars(walk->resolved))
        return walk->resolved != NULL;
    walk->unbound = tf_unbound_tuple(f, walk->resolved);
    return walk->unbound != NULL;
}

/* Its answers, in ARENA, and what each gave those variables. */
static bool tf_let_evaluate(TfLetWalk *walk, Arena *arena, Atom ***results,
                            Atom ***givens, size_t *len, Atom **error) {
    TfFire *f = walk->fire;
    f->effects = true;
    space_look_question(true);
    bool evaluated = f->host->evaluate_bound
        ? f->host->evaluate_bound(f->host->context, arena, walk->conjunct->expression,
                                  tf_bindings(f), walk->unbound, results,
                                  walk->unbound ? givens : NULL, len, error)
        : f->host->evaluate(f->host->context, arena, walk->resolved, results, len, error);
    space_look_question(false);
    return evaluated;
}

/* ── Questions asked again (TfAsking) ──────────────────────────────────── */

static bool tf_let_match(TfFire *f, Atom *pattern, Atom *value) {
    /* PeTTa can return private list carriers. HE uses structural matching. */
    return f->host->dialect == CETTA_TRANSFORM_DIALECT_HE
        ? tf_unify(f, pattern, value)
        : petta_semantics_match_lowered_head(f->scratch, pattern, value, &f->builder);
}

/* The program that the questions find. */
static Space *tf_program(const CettaTransformHost *host) {
    return host->program ? tf_in_step(host, host->program) : NULL;
}

/* Which program that is now, by a number of its own. */
static size_t tf_program_now(TfFire *f) {
    Space *program = tf_program(f->host);
    if (!f->programs || f->program.theory.space != program ||
        !tf_knowledge_current(&f->program) ||
        !tf_elsewhere_stands(f->host, f->elsewhere)) {
        f->program = tf_knowledge(program);
        for (TfElsewhere *at = f->elsewhere; at; at = at->next)
            tf_elsewhere_now(at, tf_in_step(f->host, at->space));
        f->programs++;
    }
    return f->programs;
}

/* Whether a number can stay: the program tells its changes apart. */
static bool tf_program_tells(const TfFire *f) {
    bool tells = space_theory_token_cacheable(f->program.theory);
    for (const TfElsewhere *at = f->elsewhere; tells && at; at = at->next)
        tells = at->copied ? space_read_token_unmoved(at->rows, at->rows.space)
                           : space_theory_token_cacheable(at->theory);
    return tells;
}

/* Whether the rule of F has VARIABLE anywhere but in the code of its question at AT. */
static bool tf_rule_shares(const TfFire *f, size_t at, VarId variable) {
    bool has = cetta_observation_atom_contains_var(f->template_atom, variable);
    for (size_t i = 0u; !has && i < f->plan.len; i++) {
        const TfConjunct *c = &f->plan.items[i];
        const Atom *parts[] = {c->space_ref, c->pattern, c->own ? NULL : c->collection,
                               i == at ? NULL : c->expression};
        for (size_t p = 0u; !has && p < sizeof(parts) / sizeof(*parts); p++)
            has = parts[p] && cetta_observation_atom_contains_var(parts[p], variable);
    }
    return has;
}

/* The values of the variables of the question at AT, now. */
static Atom **tf_question_values(TfFire *f, size_t at) {
    TfConjunct *c = &f->plan.items[at];
    if (!c->variables) {
        Atom *all = tf_unbound_tuple(f, c->expression);
        if (!all) return NULL;
        c->variables = all->expr.elems;
        c->variable_len = all->expr.len;
        for (size_t i = 0u; i < c->variable_len; i++) {
            Atom *variable = c->variables[i];
            if (!tf_rule_shares(f, at, variable->var_id)) continue;
            c->variables[i] = c->variables[c->shared_len];
            c->variables[c->shared_len++] = variable;
        }
    }
    Atom **values = arena_alloc(f->scratch, (c->variable_len + 1u) * sizeof(*values));
    for (size_t i = 0u; values && i < c->variable_len; i++) {
        Atom *value = tf_apply(f, c->variables[i]);
        values[i] = value ? atom_deep_copy(f->scratch, value) : NULL;
        if (!values[i]) return NULL;
    }
    return values;
}

/* WALK's question is asked. */
static bool tf_asking_begin(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    if (!f->asks_again)
        return true;
    walk->asking = (TfAsking){.before = f->asking, .at = walk->at,
                              .program = tf_program_now(f)};
    f->asking = &walk->asking;
    /* An answer can bind the variables that are open now. */
    if (atom_has_vars(walk->resolved))
        walk->asking.values = tf_question_values(f, walk->at);
    return walk->asking.values || !atom_has_vars(walk->resolved);
}

/* What the rule has of an answer: RESULT, and what it has GIVEN the open variables, but
 * for those that only the question's own code has. */
static Atom *tf_answer_kept(const TfLetWalk *walk, Arena *arena, Atom *result, Atom *given) {
    const TfConjunct *c = &walk->fire->plan.items[walk->at];
    Atom **kept = given ? arena_alloc(arena, (given->expr.len + 1u) * sizeof(*kept)) : NULL;
    if (!kept)
        return given ? NULL : result;
    CettaExprLen len = 0u;
    kept[len++] = result;
    for (CettaExprLen i = 0u; i < given->expr.len; i++) {
        size_t own = c->shared_len;
        while (own < c->variable_len &&
               !var_id_eq(c->variables[own]->var_id, walk->unbound->expr.elems[i]->var_id))
            own++;
        if (own == c->variable_len)
            kept[len++] = given->expr.elems[i];
    }
    return len > 1u ? atom_expr(arena, kept, len) : result;
}

/* RESULT, which gave the open variables what GIVEN says, is an answer.  LENT:
 * only until the next is sought. */
static bool tf_asking_answer(TfLetWalk *walk, Atom *result, Atom *given, bool lent) {
    TfFire *f = walk->fire;
    TfAsking *asking = &walk->asking;
    if (!f->asks_again || tf_question_happened(walk))
        return true;
    if (asking->len == asking->cap) {
        size_t cap = asking->cap ? asking->cap * 4u : 1u;
        Atom **answers = arena_alloc(f->scratch, cap * sizeof(*answers));
        if (!answers) return false;
        if (asking->len)
            memcpy(answers, asking->answers, asking->len * sizeof(*answers));
        asking->answers = answers;
        asking->cap = cap;
    }
    Atom *answer = tf_answer_kept(walk, f->scratch, result, given);
    if (answer && lent)
        answer = atom_deep_copy(f->scratch, answer);
    asking->answers[asking->len] = answer;
    asking->len += answer != NULL;
    return answer != NULL;
}

/* The record of ASKING, which outlives the walk, and of those before it. */
static bool tf_asking_keep(TfFire *f, TfAsking *asking, TfAsking **kept) {
    *kept = NULL;
    if (!asking)
        return true;
    if (!asking->kept) {
        TfAsking *before;
        if (!tf_asking_keep(f, asking->before, &before))
            return false;
        if (!asking->values)
            asking->values = tf_question_values(f, asking->at);
        TfAsking *record = arena_alloc(f->scratch, sizeof(*record));
        if (!record || !asking->values)
            return false;
        *record = (TfAsking){.before = before, .at = asking->at,
            .values = asking->values, .program = asking->program};
        asking->kept = record;
    }
    *kept = asking->kept;
    return true;
}

static void tf_asking_end(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    TfAsking *asking = &walk->asking, *kept = NULL;
    if (f->asking != asking)
        return;
    /* What an `all` found rests on each of its questions, also on one without
     * answers. */
    if (f->extension && !tf_asking_keep(f, asking, &kept))
        f->interrupted = true;
    if (kept) {
        kept->beside = f->all;
        f->all = kept;
    }
    if ((kept = asking->kept)) {
        kept->answers = asking->answers;
        kept->len = asking->len;
        kept->acted = tf_question_happened(walk);
    }
    f->asking = asking->before;
}

/* Whether the LEN atoms of RIGHT are those of LEFT, as often each. */
static bool tf_same_answers(Arena *arena, Atom *const *left, Atom *const *right,
                            size_t len) {
    size_t from = 0u;
    while (from < len && atom_alpha_eq(left[from], right[from]))
        from++;
    if (from == len)
        return true;
    size_t rest = len - from;
    TfLetClass **classes = arena_alloc(arena, rest * sizeof(*classes));
    if (!classes)
        return false;
    memset(classes, 0, rest * sizeof(*classes));
    for (size_t i = from; i < 2u * len - from; i++) {
        Atom *answer = i < len ? left[i] : right[i - rest];
        TfLetClass **slot = &classes[cetta_term_key_of_atom(answer) % rest], *seen = *slot;
        while (seen && !atom_alpha_eq(seen->answer, answer))
            seen = seen->next;
        if (i < len) {
            if (!seen) {
                seen = arena_alloc(arena, sizeof(*seen));
                if (!seen)
                    return false;
                *seen = (TfLetClass){.answer = answer, .next = *slot};
                *slot = seen;
            }
            seen->count++;
        } else if (!seen || !seen->count--) {
            return false;
        }
    }
    return true;
}

/* Ask the question of ASKING, which only looked, as it was asked then.  It falls unless it
 * has the same answers.  One that would do something now has others: it is stopped before.
 * What it reads now counts, too. */
static void tf_ask_again(TfFire *f, TfAsking *asking) {
    const TfConjunct *c = &f->plan.items[asking->at];
    TfLetWalk walk = {.fire = f, .conjunct = c, .at = asking->at, .slot = f->entries.len};
    Atom **results = NULL, **givens = NULL, *error = NULL;
    size_t len = 0u;
    uint32_t mark = bindings_builder_save(&f->builder);
    Arena arena;
    arena_init_detached(&arena);
    if (transform_trace())
        fprintf(stderr, "[transform] ask let again\n");
    asking->program = tf_program_now(f);
    bool same = true;
    for (size_t i = 0u; same && i < c->variable_len; i++)
        same = tf_let_match(f, c->variables[i], asking->values[i]);
    if (same && (same = tf_let_resolve(&walk))) {
        CettaEvalOnlyLooks looks;
        tf_question_enter(&walk, &looks);
        same = tf_let_evaluate(&walk, &arena, &results, &givens, &len, &error);
        tf_question_leave(&walk);
        if (tf_question_happened(&walk)) {
            same = false;
            if (transform_trace() && !atomic_load(&looks.stopped))
                fprintf(stderr, "[transform] asked again, it has changed something\n");
        }
    }
    for (size_t i = 0u; same && givens && i < len; i++)
        same = (results[i] = tf_answer_kept(&walk, &arena, results[i], givens[i])) != NULL;
    asking->fallen = !same || len != asking->len ||
        !tf_same_answers(&arena, asking->answers, results, len);
    size_t reads = f->entries.len - walk.slot;
    asking->reads = (TfEntries){0};
    if (reads && !asking->fallen) {
        TfEntry *items = arena_alloc(f->scratch, reads * sizeof(*items));
        if (items) {
            memcpy(items, f->entries.items + walk.slot, reads * sizeof(*items));
            asking->reads = (TfEntries){items, reads, reads};
        }
        asking->fallen = !items;
    }
    f->entries.len = walk.slot;
    free(results);
    free(givens);
    bindings_builder_rollback(&f->builder, mark);
    arena_free(&arena);
}

/* Whether ASKING and those before it stand in the program as it is. */
static bool tf_asking_stands(TfFire *f, TfAsking *asking) {
    if (!asking)
        return true;
    if (!tf_asking_stands(f, asking->before))
        return false;
    if (!asking->acted && !asking->fallen && asking->program != tf_program_now(f))
        tf_ask_again(f, asking);
    return !asking->fallen && !f->interrupted;
}

/* Whether the program still makes the tests of an `all`, which have refused rows
 * without a question, as it did. */
static bool tf_tests_stand(TfFire *f) {
    CettaNativeQueryFilter filter;
    for (size_t i = f->plan.kernel_len; f->plan.has_all && i < f->plan.len; i++) {
        const TfConjunct *c = &f->plan.items[i];
        if (c->tested && !f->host->guard_filter(f->host->context, f->scratch, c->pattern,
                                                c->expression, &filter))
            return false;
    }
    return true;
}

static bool tf_entries_onto(TfEntries *to, const TfEntries *from) {
    bool kept = true;
    for (size_t i = 0u; kept && i < from->len; i++)
        kept = tf_entries_push(to, from->items[i]);
    return kept;
}

static TfStatus tf_candidate_asked(TfFire *f, TfCandidate *c) {
    if (c->fallen || c->error || c->program == tf_program_now(f))
        return TF_CONTINUE;
    bool stands = tf_asking_stands(f, c->asking);
    for (TfAsking *q = c->all; stands && q; q = q->beside)
        stands = tf_asking_stands(f, q);
    if (f->interrupted)
        return TF_INTERRUPTED;
    c->fallen = !stands || !tf_tests_stand(f);
    c->program = f->programs;
    c->kernel.len = c->walked;
    bool kept = true;
    for (const TfAsking *q = c->asking; kept && q; q = q->before)
        kept = tf_entries_onto(&c->kernel, &q->reads);
    for (const TfAsking *q = c->all; kept && q; q = q->beside)
        kept = tf_entries_onto(&c->kernel, &q->reads);
    return kept ? TF_CONTINUE : TF_ERROR;
}

/* The questions that the candidates FROM up to UNTIL rest on have the answers now
 * that they had, or a candidate is fallen. */
static TfStatus tf_candidates_asked(TfFire *f, size_t from, size_t until) {
    TfStatus status = TF_CONTINUE;
    for (size_t i = from; f->asks_again && status == TF_CONTINUE && i < until; i++)
        status = tf_candidate_asked(f, &f->candidates[i]);
    return status;
}

static void tf_end_question(TfLetWalk *walk) {
    tf_question_leave(walk);
    walk->fire->acts += walk->reads.acted;
    tf_asking_end(walk);
    walk->fire->entries.len = walk->slot;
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

/* The tuple and value use the same substitution. Snapshot both before
 * unifying the result with its pattern, which can further bind the tuple. */
static Atom *tf_let_answer(TfLetWalk *walk, Atom *result) {
    TfFire *f = walk->fire;
    Atom *instance = walk->unbound
        ? tf_apply(f, walk->conjunct->expression) : walk->resolved;
    Atom *value = atom_has_vars(result) ? tf_apply(f, result) : result;
    return value && instance ? atom_expr2(f->scratch, value, instance) : NULL;
}

/* A direct match projecting a variable is a positive choice. Keep its
 * particular row under the bindings of this reply. A test of a collection
 * of replies cannot be narrowed this way. Restore the uninstantiated
 * question before asking the generator for its next answer. */
static TfStatus tf_after_reply(TfLetWalk *walk) {
    TfFire *f = walk->fire;
    for (size_t i = walk->slot; i < f->entries.len; ++i) {
        TfEntry *e = &f->entries.items[i];
        if (e->access != TF_PROBE || !e->space) continue;
        TfServiceRead *question = e->observation;
        if (!question->projected || !atom_has_vars(question->pattern)) continue;
        Atom *row = tf_apply(f, walk->resolved->expr.elems[2]);
        if (!row) return TF_ERROR;
        if (atom_has_vars(row)) break;
        /* An argument can be lent by a machine that resumes after this
         * answer. Keep the saved projection and its ordinal together. */
        row = atom_deep_copy(f->scratch, row);
        if (!row) return TF_ERROR;
        TfServiceRead *reply = arena_alloc(f->scratch, sizeof(*reply));
        if (!reply) return TF_ERROR;
        *reply = *question;
        reply->pattern = row;
        if (!tf_let_classes_rank(f->scratch, &walk->projections, row, &reply->rank))
            return TF_ERROR;
        e->observation = reply;
        TfStatus status = tf_walk(f, walk->at + 1u);
        f->entries.items[i].observation = question;
        return status;
    }
    return tf_walk(f, walk->at + 1u);
}

/* Run the tail while this answer is current. The proposals of a single
 * answer form a contiguous interval, possibly empty. Even an empty interval
 * counts towards the question's multiplicity and the answer's rank. */
static bool tf_visit_answer(TfLetWalk *walk, Atom *result, Atom *given) {
    TfFire *f = walk->fire;
    if (f->propose && walk->len == walk->cap) {
        size_t cap = walk->cap ? walk->cap * 2u : 4u;
        if (cap < walk->cap || cap > SIZE_MAX / sizeof(TfLetGroup))
            return false;
        TfLetGroup *groups = cetta_realloc(walk->groups, cap * sizeof(*groups));
        if (!groups)
            return false;
        walk->groups = groups;
        walk->cap = cap;
    }
    if (!f->propose && !tf_asking_answer(walk, result, given, true)) {
        walk->status = TF_ERROR;
        return false;
    }
    uint32_t mark = bindings_builder_save(&f->builder);
    if (walk->unbound && given && !tf_let_match(f, walk->unbound, given)) {
        bindings_builder_rollback(&f->builder, mark);
        return true;
    }
    if (!f->propose) {
        walk->reads.paused = true;
        if (tf_let_match(f, walk->conjunct->pattern, result))
            walk->status = tf_after_reply(walk);
        walk->reads.paused = false;
    } else {
        Atom *answer = tf_let_answer(walk, result);
        if (!answer) {
            walk->status = TF_ERROR;
        } else {
            walk->groups[walk->len++] = (TfLetGroup){answer, f->proposal_len};
            if (tf_let_match(f, walk->conjunct->pattern, result)) {
                bool kept = tf_entries_push(&f->entries, (TfEntry){.access = TF_LET});
                walk->status = kept ? tf_walk(f, walk->at + 1u) : TF_ERROR;
                f->entries.len = walk->slot;
            }
        }
    }
    bindings_builder_rollback(&f->builder, mark);
    return walk->status == TF_CONTINUE;
}

/* The same while the question still runs. */
static bool tf_visit_let(void *data, Atom *result, Atom *given) {
    space_look_question(false);
    bool more = tf_visit_answer(data, result, given);
    space_look_question(true);
    return more;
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

static TfStatus tf_walk(TfFire *f, size_t at) {
    if (!tf_spend(f))
        return TF_INTERRUPTED;
    if (!f->extension && at == f->plan.propose_len) {
        if (f->propose) return tf_propose(f);
        if (f->branch == SIZE_MAX) return TF_ERROR;
        ++f->branch;
        f->chosen = f->entries.len;
    }
    if (f->plan.has_all && !f->extension && at == f->plan.kernel_len)
        return tf_extend(f, at);
    if (at == f->plan.len)
        return tf_finish(f);
    TfConjunct current = f->plan.items[at];
    const TfConjunct *c = &current;
    if (c->space_ref) {
        current.space_ref = atom_has_vars(c->space_ref)
            ? tf_apply(f, c->space_ref) : c->space_ref;
        if (!current.space_ref)
            return f->effects ? TF_ERROR : TF_FAIL;
        current.space = NULL;
        bool resolved = f->host->resolve_space(f->host->context,
            current.space_ref, &current.space);
        /* A joint condition says itself what it asks for. */
        if (resolved && !(c->joint && current.space))
            tf_observe_query(f, current.space, current.space_ref,
                             c->joint || c->part || f->host->logic ? NULL
                             : c->exact && c->found_by ? c->found_by : c->pattern);
        if (!resolved && f->host->dialect == CETTA_TRANSFORM_DIALECT_HE) {
            Atom *parts[4] = {atom_symbol(f->scratch, "match"), current.space_ref,
                c->pattern, f->template_atom};
            return tf_semantic_error(f, atom_error(f->scratch,
                atom_expr(f->scratch, parts, 4u),
                atom_symbol(f->scratch, "match expects a space as the first argument")));
        }
    }
    TfStep step = {at, c};
    switch (c->kind) {
    case TF_READ:
    case TF_TAKE: {
        if (c->own)
            return tf_own_row(f, at, c);
        if (c->part)
            return tf_each_part(f, c, tf_after_match, &step);
        bool handled = false;
        TfStatus status = tf_native_legs(f, at, &handled);
        if (handled)
            return status;
        TfPretest pretest;
        bool tested = tf_pretest_build(f, at, &pretest);
        for (size_t i = 1u; tested && f->extension && i <= pretest.len; i++)
            f->plan.items[at + i].tested = true;
        return tf_each_match(f, c->space, c->pattern, c->exact,
                             tested ? &pretest : NULL, tf_after_match, &step);
    }
    case TF_ABSENT: {
        uint64_t revision = space_revision(c->space);
        TfFound found = {.limit = 1u, .conjunct = c};
        TfStatus status = tf_condition(f, c, &found);
        bool any = found.len != 0u;
        tf_found_free(&found);
        if (status != TF_CONTINUE || any)
            return status;
        if (!f->conditions_asked_again)
            return tf_walk(f, at + 1u);
        size_t entries_before = f->entries.len;
        status = tf_keep_condition(f, at, c, tf_apply(f, c->pattern), revision)
            ? tf_walk(f, at + 1u) : (f->effects ? TF_ERROR : TF_FAIL);
        f->entries.len = entries_before;
        return status;
    }
    case TF_UNIQUE: {
        /* A joint unique counts tuples; its one tuple's parts are its
         * footprint entries, in order. */
        uint64_t revision = space_revision(c->space);
        TfFound found = {.limit = 2u, .conjunct = c};
        TfStatus status = tf_condition(f, c, &found);
        if (status == TF_CONTINUE && found.len == 1u) {
            Atom *one = found.items[0];
            /* Its entries are the stored atoms the one match met. */
            Atom *met = tf_found_met(&found, 0u);
            size_t entries_before = f->entries.len;
            /* The pattern as asked, before the one match binds it. */
            Atom *asked = f->conditions_asked_again ? tf_apply(f, c->pattern) : NULL;
            uint32_t mark = bindings_builder_save(&f->builder);
            if (f->conditions_asked_again &&
                !tf_keep_condition(f, at, c, asked, revision)) {
                status = f->effects ? TF_ERROR : TF_FAIL;
            } else if (tf_unify(f, c->pattern, one)) {
                bool pushed = true;
                if (c->joint) {
                    for (CettaExprLen i = 1u; pushed && i < met->expr.len; i++)
                        pushed = tf_entries_push(&f->entries, (TfEntry){
                            .access = c->access, .space_ref = c->space_ref, .space = c->space,
                            .atom = met->expr.elems[i]});
                } else {
                    pushed = tf_entries_push(&f->entries, (TfEntry){
                        .access = c->access, .space_ref = c->space_ref, .space = c->space, .atom = met});
                }
                status = pushed ? tf_walk(f, at + 1u)
                                : (f->effects ? TF_ERROR : TF_FAIL);
            }
            bindings_builder_rollback(&f->builder, mark);
            f->entries.len = entries_before;
        }
        tf_found_free(&found);
        return status;
    }
    case TF_COLLECT: {
        uint64_t revision = space_revision(c->space);
        TfFound found = {.limit = 0u, .conjunct = c};
        TfStatus status = tf_condition(f, c, &found);
        bool joint_take = c->joint && c->access == TF_TAKE;
        if (status == TF_CONTINUE && joint_take)
            status = tf_distinct_tuples(f, c, &found);
        if (status != TF_CONTINUE) {
            tf_found_free(&found);
            return status;
        }
        Atom *collection = atom_expr(f->scratch, found.items,
                                     (CettaExprLen)found.len);
        size_t entries_before = f->entries.len;
        bool kept = true;
        if (collection && f->conditions_asked_again) {
            Atom *asked[2] = {tf_apply(f, c->pattern), collection};
            kept = asked[0] &&
                tf_keep_condition(f, at, c, atom_expr(f->scratch, asked, 2u),
                                  revision);
        }
        uint32_t mark = bindings_builder_save(&f->builder);
        if (!kept) {
            status = f->effects ? TF_ERROR : TF_FAIL;
        } else if (collection &&
                   tf_unify(f, c->collection, collection)) {
            /* A proposal keeps no collected take (tf:collect in the propose
             * phase): the branch takes them when it fires. */
            if (joint_take && !f->propose)
                status = tf_participant_copies(f, c, &found);
            for (size_t i = 0u; c->access == TF_TAKE && !joint_take &&
                                !f->propose &&
                                i < found.len && status == TF_CONTINUE; i++)
                if (!tf_entries_push(&f->entries, (TfEntry){
                        .access = TF_TAKE, .space_ref = c->space_ref, .space = c->space,
                        .atom = tf_found_met(&found, i)}))
                    status = f->effects ? TF_ERROR : TF_FAIL;
            if (status == TF_CONTINUE)
                status = tf_walk(f, at + 1u);
        }
        bindings_builder_rollback(&f->builder, mark);
        f->entries.len = entries_before;
        tf_found_free(&found);
        return status;
    }
    case TF_AS: {
        Atom *value = tf_apply(f, c->expression);
        if (!value)
            return f->effects ? TF_ERROR : TF_FAIL;
        uint32_t mark = bindings_builder_save(&f->builder);
        TfStatus status = TF_CONTINUE;
        if (tf_unify(f, c->pattern, value))
            status = tf_walk(f, at + 1u);
        bindings_builder_rollback(&f->builder, mark);
        return status;
    }
    case TF_LET: {
        Atom **results = NULL;
        size_t result_len = 0u;
        Atom *error = NULL;
        bool evaluated;
        /* Code holding a variable the firing has not bound may bind
         * it, as an ordinary let does. Each answer then
         * comes back with the values its evaluation gave those variables. */
        Atom **givens = NULL;
        bool he = f->host->dialect == CETTA_TRANSFORM_DIALECT_HE;
        bool keep_answer = f->propose && !c->preferred;
        __attribute__((cleanup(tf_end_question))) TfLetWalk walk = {
            .fire = f, .conjunct = c, .at = at, .slot = f->entries.len};
        if (!tf_let_resolve(&walk) || !tf_asking_begin(&walk))
            return f->effects ? TF_ERROR : TF_FAIL;
        Atom *unbound = walk.unbound;
        tf_question_enter(&walk, NULL);
        if (keep_answer && !unbound)
            walk.integer_test = tf_integer_test(f, c);
        if (transform_trace())
            fprintf(stderr, "[transform] evaluate let (%s)\n",
                    f->propose ? "propose" : "fire");
        if (!c->preferred && f->host->visit_bound &&
            at + 1u < f->plan.propose_len) {
            f->effects = true;
            space_look_question(true);
            evaluated = f->host->visit_bound(f->host->context, f->scratch,
                c->expression, tf_bindings(f), unbound, tf_visit_let, &walk, &error);
            space_look_question(false);
            TfStatus status = walk.status;
            if (status == TF_CONTINUE) {
                if (!evaluated)
                    f->error = error;
                status = !evaluated ? TF_ERROR :
                    keep_answer ? tf_label_let(&walk) : TF_CONTINUE;
            }
            free(walk.groups);
            return status;
        }
        evaluated = tf_let_evaluate(&walk, f->scratch, &results, &givens, &result_len,
                                    &error);
        if (!evaluated) {
            free(results);
            free(givens);
            f->error = error;
            return TF_ERROR;
        }
        TfStatus status = TF_CONTINUE;
        size_t answer_count = he ? 0u : result_len;
        for (size_t i = 0u; he && i < result_len; i++)
            answer_count += !atom_is_error(results[i]);
        bool asked = true;
        for (size_t i = 0u; !f->propose && asked && i < result_len; i++)
            asked = tf_asking_answer(&walk, results[i], givens ? givens[i] : NULL, false);
        Atom *preferred = c->preferred ? tf_apply(f, c->preferred) : NULL;
        if (!asked || (c->preferred && !preferred)) {
            free(results);
            free(givens);
            return TF_ERROR;
        }
        walk.reads.paused = true;
        /* A later branch may look up a space the first answer did not
         * read. Save the batch before walking any continuation, since its
         * own conditions reuse the tail of the same entries array. */
        size_t observations = f->entries.len - walk.slot;
        TfEntry *batch = NULL;
        if (he && observations && f->entries.items[f->entries.len - 1u].first_reply) {
            batch = arena_alloc(f->scratch, observations * sizeof(*batch));
            if (!batch) {
                free(results);
                free(givens);
                return TF_ERROR;
            }
            memcpy(batch, f->entries.items + walk.slot, observations * sizeof(*batch));
        }
        /* Only the explicitly written tf:let-first requests a preference. */
        for (unsigned pass = 0u; pass < (preferred ? 2u : 1u); pass++) {
            for (size_t i = 0u; i < result_len && status == TF_CONTINUE; i++) {
                if (preferred && atom_alpha_eq(preferred, results[i]) != (pass == 0u))
                    continue;
                if (he && atom_is_error(results[i])) {
                    if (answer_count == 0u) {
                        if (f->separate_branches && at < f->plan.propose_len) {
                            Atom *fault = atom_deep_copy(f->answer_arena, results[i]);
                            if (!fault || !tf_reserve_candidate(f) || f->branch == SIZE_MAX)
                                status = TF_ERROR;
                            else
                                f->candidates[f->candidate_len++] =
                                    (TfCandidate){.branch = ++f->branch, .error = fault};
                        } else status = tf_semantic_error(f, results[i]);
                    }
                    continue;
                }
                if (keep_answer) {
                    if (!tf_visit_answer(&walk, results[i], givens ? givens[i] : NULL))
                        status = walk.status == TF_CONTINUE ? TF_ERROR : walk.status;
                    continue;
                }
                if (batch) {
                    f->entries.len = walk.slot;
                    for (size_t j = 0; j < observations; ++j)
                        if (batch[j].first_reply <= i)
                            f->entries.items[f->entries.len++] = batch[j];
                }
                uint32_t mark = bindings_builder_save(&f->builder);
                if (unbound && givens && givens[i] && !tf_let_match(f, unbound, givens[i])) {
                    bindings_builder_rollback(&f->builder, mark);
                    continue;
                }
                if (tf_let_match(f, c->pattern, results[i]))
                    status = tf_after_reply(&walk);
                bindings_builder_rollback(&f->builder, mark);
            }
        }
        if (keep_answer && status == TF_CONTINUE)
            status = tf_label_let(&walk);
        free(walk.groups);
        free(results);
        free(givens);
        return status;
    }
    case TF_NAMED:
    case TF_STATE:
    case TF_PROBE:
    case TF_EDIT:
        break; /* an entry's access, never a conjunct's */
    }
    return f->effects ? TF_ERROR : TF_FAIL;
}

/* ── Validation and the commit ─────────────────────────────────────────── */

static bool tf_exact_occurrences(const TfFire *f) {
    return f->host->logic && f->host->logic->exact_occurrences;
}

static bool tf_entry_eq(const TfEntry *left, TfKind access, const TfEntry *right, bool exact) {
    if (exact)
        return left->access == access && left->space == right->space &&
            atom_eq(left->atom, right->atom);
    return left->access == access && atom_alpha_eq(left->space_ref, right->space_ref) &&
           atom_alpha_eq(left->atom, right->atom);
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
    uint64_t hash;
    size_t count;
    size_t reads;         /* take and edit groups: read entries of the same atom */
    bool kept;            /* an all reads the atom: every copy that is stored */
    size_t edits;         /* edit groups: the occurrences their parts are in;
                           * take groups: those of the same atom */
    size_t stored;
    void *prepared;       /* first take only: retained live selection */
    SpaceReadToken validated; /* the read justifying this take's capacity */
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
    CettaTransformOutcome decision;
    bool publications_owned;
    bool protocol;
} TfReadyReceipt;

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
struct TfDestination {
    Atom *space_ref;
    Atom *count;
    TfTaken *taken;
    size_t taken_len;
    TfTaken taken_inline[TF_TAKEN_INLINE];
    bool split;
    CettaTransformMake *effects;
    size_t effect_count;
};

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
                .entry = e, .hash = hash, .count = 1u, .kept = kept,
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

/* A take of the atom READ reads counts, with its own copies, the copy the
 * read needs (tf_valid). */
static bool tf_read_taken(TfGroups *g, const TfEntry *read) {
    size_t *slot = NULL;
    return tf_group_find(g, TF_TAKE, read,
                         tf_entry_hash(TF_TAKE, read, g->exact), &slot) != NULL ||
           tf_group_find(g, TF_EDIT, read,
                         tf_entry_hash(TF_EDIT, read, g->exact), &slot) != NULL;
}

/* A retained decision still holds when nothing it read has changed: the
 * witnessed occurrences of a protocol decision, or the spaces of the takes
 * tf_valid validated, with no atom gone from any space since the walk read
 * the others; otherwise the firing is validated again. */
static bool tf_ready_current(const TfFire *f, const TfReadyReceipt *ready) {
    for (size_t i = 0u; i < ready->count; i++)
        if (!space_read_token_unmoved(ready->witnesses[i].view,
                                      ready->witnesses[i].space)) return false;
    if (!ready->protocol) {
        for (size_t i = 0u; i < ready->groups.len; i++) {
            const TfGroup *group = &ready->groups.groups[i];
            if ((group->entry->access == TF_TAKE || group->entry->access == TF_EDIT) &&
                !space_read_token_unmoved(group->validated, group->entry->space))
                return false;
        }
        if (space_prefix_epoch_clock() != f->read_clock)
            return false;
    }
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

static TfStatus tf_count_one(TfFire *f, void *data) {
    (void)f;
    (*(size_t *)data)++;
    return TF_CONTINUE;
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
        Atom *candidate = space_match_scan_occurrence_received(&scan, occurrence, f->scratch);
        if (candidate && (tf_exact_occurrences(f) ?
                atom_eq(candidate, atom) : atom_alpha_eq(candidate, atom)) &&
            !visit(f, &scan, occurrence, candidate, data))
            break;
    }
    space_match_scan_release(&scan);
    return status;
}

typedef struct {
    size_t limit, *count;
} TfCopyCount;

static bool tf_count_copy(TfFire *f, const SpaceMatchScan *scan,
                          SpaceMatchScanOccurrence occurrence, Atom *copy,
                          void *data) {
    (void)f, (void)scan, (void)occurrence, (void)copy;
    TfCopyCount *copies = data;
    return ++(*copies->count) != copies->limit;
}

/* Those counted: LIMIT at most, where it is not 0. */
static TfStatus tf_each_copy(TfFire *f, Space *space, Atom *atom,
                             size_t limit, size_t *count) {
    return tf_visit_copies(f, space, atom, tf_count_copy,
                           &(TfCopyCount){limit, count});
}

/* tf:stored: how many copies of the entry's atom are stored.  The PeTTa
 * library counts the stored atoms that are it (tf_each_copy), which is what
 * its takes remove; the HE library counts the atoms `match` finds for it.
 * LIMIT nonzero: a caller that asks only whether LIMIT are stored is
 * answered LIMIT at most, and the space is read no further. */
static bool tf_stored(TfFire *f, const TfEntry *entry, size_t limit,
                      size_t *out) {
    *out = 0u;
    if (f->host->dialect == CETTA_TRANSFORM_DIALECT_HE && !tf_exact_occurrences(f)) {
        /* An atom is itself whatever a space it holds would answer. */
        bool spaces_answer = g_match_spaces_custom;
        g_match_spaces_custom = false;
        TfStatus status = tf_each_match(f, entry->space, entry->atom, false,
                                        NULL, tf_count_one, out);
        g_match_spaces_custom = spaces_answer;
        return status == TF_CONTINUE;
    }
    return tf_each_copy(f, entry->space, entry->atom, limit, out) ==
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
static TfStatus tf_valid(TfFire *f, TfGroups *g, bool retain, bool *valid) {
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
            size_t needed = group->edits + (group->reads > 0u ? 1u : 0u);
            if (!tf_group_stored(f, g, i, needed))
                return f->effects ? TF_ERROR : TF_FAIL;
            *valid = group->stored >= needed;
            if (retain && *valid)
                group->validated = space_read_token(group->entry->space);
            continue;
        }
        if (group->entry->access != TF_TAKE) {
            if (group->entry->access == TF_READ && !reads_kept &&
                !tf_reads_kept(f, group->entry->space) &&
                !tf_read_taken(g, group->entry)) {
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
        size_t needed = take->count + take->edits + (take->reads > 0u ? 1u : 0u);
        if (!take->prepared && !tf_group_stored(f, g, i, needed))
            return f->effects ? TF_ERROR : TF_FAIL;
        *valid = take->stored >= needed;
        if (retain && *valid)
            take->validated = space_read_token(take->entry->space);
    }
    return TF_CONTINUE;
}

/* Condition entry E asked again of its SPACE now: *HOLD whether it answers
 * as it did when the walk asked it. */
static TfStatus tf_condition_again(TfFire *f, const TfEntry *e, Space *space,
                                   bool *hold) {
    TfConjunct asked = f->plan.items[e->conjunct];
    asked.space = space;
    asked.exact = false;
    Atom *expected = NULL;
    asked.pattern = e->atom;
    if (e->access == TF_COLLECT) {
        asked.pattern = e->atom->expr.elems[0];
        expected = e->atom->expr.elems[1];
    }
    TfFound found = {
        .limit = e->access == TF_ABSENT ? 1u : e->access == TF_UNIQUE ? 2u : 0u,
        .conjunct = &asked};
    uint32_t mark = bindings_builder_save(&f->builder);
    TfStatus status = tf_condition(f, &asked, &found);
    if (status == TF_CONTINUE && e->access == TF_COLLECT && asked.joint &&
        asked.access == TF_TAKE)
        status = tf_distinct_tuples(f, &asked, &found);
    if (status == TF_CONTINUE) {
        if (e->access == TF_ABSENT) {
            *hold = found.len == 0u;
        } else if (e->access == TF_UNIQUE) {
            *hold = found.len == 1u;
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

static bool tf_named_stands(const CettaTransformHost *host, const TfNamedRead *read) {
    const Registry *registry = host->named_registry();
    return registry == read->registry && read->revision != UINT64_MAX &&
        registry_state_revision(registry, read->name) == read->revision;
}

/* What a question has read, as E says, is so now. */
static bool tf_read_stands(TfFire *f, const TfEntry *e, bool inside) {
    if (e->access == TF_NAMED || e->access == TF_STATE)
        return *e->fate == TF_SET ||
            (*e->fate == TF_RESTS && (e->access == TF_NAMED ? tf_named_stands(f->host, e->named)
                                                            : tf_state_stands(e->cell, e->image)));
    /* Its question has the answers that it had: nothing has changed since it was asked. */
    if (tf_read_in_copy(e->observation))
        return tf_elsewhere_stands(f->host, f->elsewhere) || !tf_program_tells(f);
    size_t rank;
    bool stands = tf_probe_stands(f, e, inside, &rank);
    if (transform_trace() && !f->interrupted)
        fprintf(stderr, "[transform] %s service read %s\n",
                !e->space ? "empty" : e->observation->projected ? "projection" :
                e->observation->pattern ? "pattern" : "whole", stands ? "current" : "stale");
    return stands;
}

/* tf:conditions-hold: each condition the walk asked answers at the commit as
 * it answered the walk (an absence is still absent, a unique still has one
 * match, a collection still collects the same atoms), as the step asks
 * every condition of the state it happens at.  A condition is asked again
 * only where its space has changed since the walk asked it: a space at the
 * same revision answers the same, and a name that had none may have one now.
 * A view over a base space is asked again.
 * The walk keeps conditions where evaluation or admission can intervene. */
static TfStatus tf_conditions_hold(TfFire *f, const TfFootprint *fp,
                                   bool *hold) {
    *hold = true;
    if (!f->conditions_kept)
        return TF_CONTINUE;
    const bool inside = f->host->step_copy &&
        f->host->step_copy(f->host->context, NULL, NULL);
    for (size_t part = 0u; *hold && part <= fp->firing_len; part++) {
        const TfEntries *entries = part == 0u ? fp->kernel : &fp->firings[part - 1u].entries;
        for (size_t i = 0u; *hold && i < entries->len; i++) {
            const TfEntry *e = &entries->items[i];
            if (tf_from_question(e)) {
                space_look_question(true);
                *hold = tf_read_stands(f, e, inside);
                space_look_question(false);
                if (f->interrupted) return TF_INTERRUPTED;
                continue;
            }
            if (!tf_condition_kind(e->access))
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

/* The firing's edits, their versions built and every write they make
 * admitted, with TAKEN, the copies of its take groups G, as the takes the
 * makes are foreseen after.  FIRED holds its instances. */
static TfStatus tf_edits_prepare(TfFire *f, const TfFootprint *fp,
                                 const TfGroups *g, Atom **taken, Atom *fired,
                                 TfEdits *out) {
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
 *    space and its copies (tf_undo_incomplete). */
static TfStatus tf_commit(TfFire *f, const TfFootprint *fp, TfGroups *g, bool publications_owned) {
    /* Multiplicity groups omit conditions and can be empty for a
     * read-only premise. Publication depends on every visited space. */
    bool grouped = g->len != 0u && !f->conditions_kept;
    size_t capacity = grouped ? g->len :
        (f->conditions_kept || f->destination ||
         (f->host->logic && f->host->logic->selected_occurrence) ||
         (f->host->spend && !f->host->spend_poll_only))
            ? tf_footprint_len(fp) : 0u;
    SpaceReadToken noted_inline[8];
    SpaceReadToken *noted = capacity <= sizeof(noted_inline) / sizeof(noted_inline[0])
        ? noted_inline
        : arena_alloc(f->answer_arena, sizeof(*noted) * capacity);
    if (!noted)
        return f->effects ? TF_ERROR : TF_FAIL;
    size_t used = 0u;
    if (grouped) {
        for (size_t i = 0u; i < g->len; i++)
            if (g->groups[i].entry->space)
                noted[used++] = space_read_token(g->groups[i].entry->space);
    } else if (capacity) {
        for (size_t part = 0u; part <= fp->firing_len; part++) {
            const TfEntries *entries = part == 0u ? fp->kernel
                : &fp->firings[part - 1u].entries;
            for (size_t i = 0u; i < entries->len; i++)
                if (entries->items[i].space)
                    noted[used++] = space_read_token(entries->items[i].space);
        }
    }
    if (!tf_spend(f))
        return TF_INTERRUPTED;
    Atom *basis = fp->extension_basis;
    if (!basis && f->plan.has_all && f->host->extension_basis_out) {
        basis = bindings_capture_value(f->answer_arena, bindings_builder_bindings(&f->builder));
        if (!basis) return TF_ERROR;
    }
    f->committing = true;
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
        ? tf_edits_prepare(f, fp, g, taken, fired, &edits) : TF_CONTINUE;
    if (edits_prepared != TF_CONTINUE)
        return edits_prepared;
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
    if (!tf_note_selected(f, fp)) return TF_ERROR;
    /* Nothing since the validation may have written a space the firing
     * reads or takes from: an admission that did (code run to find a space,
     * say) leaves a store the firing was not validated on, and the firing
     * answers that instead of removing from it. */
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
    if (f->conditions_kept && used < capacity) {
        /* State images and empty locations have no token in noted. */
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
            while (done < take->count &&
                   !(error = f->host->remove_atom(f->host->context, space_ref, taken[i])))
                done++;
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
        if (!space_read_token_unmoved(ports[i].view, ports[i].space))
            return false;
    return true;
}

static bool tf_protocol_try(TfFire *f, const TfFootprint *fp, TfGroups *groups,
                             TfStatus *status, bool preparing, bool publish_read) {
    if (cetta_transform_engine() != CETTA_TRANSFORM_ENGINE_TCALC ||
        !f->host->decide_firing || (f->host->spend && !f->host->spend_poll_only) ||
        f->plan.has_all || fp->firing_len != 1u)
        return false;
    size_t capacity = f->plan.len ? f->plan.len : 1u;
    CettaTransformPort small_ports[8];
    CettaTransformEquation small_equations[8];
    CettaTransformCheck small_checks[8];
    bool allocated = capacity > 8u;
    CettaTransformPort *ports = allocated ? calloc(capacity, sizeof(*ports)) : small_ports;
    CettaTransformEquation *equations = allocated ? calloc(capacity, sizeof(*equations)) : small_equations;
    CettaTransformCheck *checks = allocated ? calloc(capacity, sizeof(*checks)) : small_checks;
    if (!ports || !equations || !checks) {
        if (allocated) { free(ports); free(equations); free(checks); }
        *status = f->effects ? TF_ERROR : TF_FAIL;
        return true;
    }
    size_t used = 0u, told = 0u, checked = 0u;
    bool matching_tells = true;
    bool eligible = fp->firings[0].entries.len == 0u;
    for (size_t i = 0u; eligible && i < f->plan.len; i++) {
        const TfConjunct *c = &f->plan.items[i];
        if (c->kind == TF_READ || c->kind == TF_TAKE) {
            /* A part is no port of the protocol's: the direct route decides it. */
            if (c->joint || c->part || used >= fp->kernel->len) { eligible = false; break; }
            const TfEntry *entry = &fp->kernel->items[used];
            ports[used++] = (CettaTransformPort){.space = entry->space,
                .view = space_read_token(entry->space), .space_ref = entry->space_ref,
                .pattern = c->pattern, .receipt = entry->atom, .take = c->kind == TF_TAKE,
                .exact = c->exact, .witness = preparing && entry->receipt &&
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
        } else if (c->kind == TF_LET && f->host->equation_check) {
            eligible = f->host->equation_check(f->host->context, c->pattern,
                                               c->expression, &checks[checked]);
            if (eligible)
                checked++;
        } else {
            eligible = false;
        }
    }
    eligible = eligible && used == fp->kernel->len;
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
        Atom *expected = fp->firings[0].instance;
        CettaTransformFiring firing = {.dialect = f->host->dialect,
            .checks_before_tells = checked != 0u && matching_tells,
            .ports = ports, .port_count = used,
            .equations = equations, .equation_count = told, .checks = checks,
            .check_count = checked, .publication = f->template_atom,
            .expected = &expected, .expected_count = 1u, .context = f,
            .spend = tf_protocol_spend};
        if (preparing)
            firing.principal = bindings_builder_bindings(&f->builder);
        outcome = f->host->decide_firing(f->host->context, f->scratch, &firing, &f->error);
        if (outcome == CETTA_TRANSFORM_FIRED && firing.checks_before_tells)
            f->used_early_checks = true;
        /* Checked execution (transform.tcalc): a footprint the protocol
         * answers no firing for is validated by the host as well. */
        if (outcome == CETTA_TRANSFORM_NONE && CETTA_CHECK_ACTIVE(CETTA_CHECK_TRANSFORM_TCALC)) {
            bool host_valid = false;
            TfStatus host_status = tf_valid(f, groups, false, &host_valid);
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
    if (outcome == CETTA_TRANSFORM_FIRED && (!preparing || publish_read)) {
        bool valid = false;
        bool current = tf_protocol_current(ports, used);
        if (current)
            *status = tf_conditions_hold(f, fp, &valid);
        if (current && *status == TF_CONTINUE && valid)
            *status = tf_valid(f, groups, false, &valid);
        if (!current || !tf_protocol_current(ports, used)) {
            f->error = atom_error(f->answer_arena, f->template_atom,
                atom_symbol(f->answer_arena, "TransformReadViewInvalidated"));
            *status = TF_ERROR;
        } else if (*status == TF_CONTINUE && valid) {
            *status = tf_commit(f, fp, groups, false);
        }
        if (*status == TF_STOP)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING);
    }
    if (allocated) { free(ports); free(equations); free(checks); }
    if (outcome == CETTA_TRANSFORM_DECLINED)
        return false;
    f->tcalc = true;
    return true;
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
    f->tcalc = false;
    TfStatus status = TF_CONTINUE;
    if (!tf_protocol_try(f, fp, &g, &status, false, false)) {
        if (cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_TCALC)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FALLBACK);
        bool valid = false;
        status = tf_conditions_hold(f, fp, &valid);
        if (status == TF_CONTINUE && valid)
            status = tf_valid(f, &g, false, &valid);
        if (status == TF_CONTINUE && valid)
            status = tf_commit(f, fp, &g, false);
        if (status == TF_STOP)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_DIRECT_FIRING);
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
        if (tf_from_question(&e)) {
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
                        .walked = kernel->len, .all = f->all};
    if (!tf_asking_keep(f, f->asking, &kept.asking)) return TF_ERROR;
    if (f->plan.has_all && f->host->extension_basis_out) {
        kept.extension_basis = bindings_capture_value(f->answer_arena, bindings_builder_bindings(&f->builder));
        if (!kept.extension_basis) return TF_ERROR;
    }
    Arena *copy_arena = f->ready && f->ready->publications_owned
        ? f->answer_arena : f->scratch;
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

/* All of these groups point into the kernel. Retain the admitted footprint
 * and move the groups onto its owned copy before the search unwinds. */
static TfStatus tf_hold_kernel(TfFire *f, TfEntries *kernel, TfFiring *firings,
                               TfGroups *groups, TfReadyReceipt *ready) {
    f->ready = ready;
    TfStatus status = tf_keep_candidate(f, kernel, firings, 1u);
    if (status != TF_CONTINUE) {
        f->ready = NULL;
        return status;
    }
    TfEntries *kept = &f->candidates[f->candidate_len - 1u].kernel;
    for (size_t i = 0u; i < groups->len; i++) {
        size_t entry = (size_t)(groups->groups[i].entry - kernel->items);
        groups->groups[i].entry = &kept->items[entry];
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
    if (f->checked_after)
        return tf_keep_candidate(f, kernel, firings, firing_len);
    /* The first candidate that validates stops the proposal; it commits
     * once the proposal has unwound, as the library commits after its
     * search, so no removal meets a reader the proposal still holds. */
    bool takes = tf_footprint_takes(&fp);
    bool direct = cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_DIRECT;
    TfGroups g = {0};
    if (direct && !takes && !f->host->spend) {
        /* With no takes or evaluator callbacks, owning the answer is the
         * entire decision. Destination writes still wait for reader release. */
        TfStatus status = tf_commit(f, &fp, &g, false);
        if (status == TF_STOP)
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_TRANSFORM_DIRECT_FIRING);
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
    bool retain = direct && !f->host->spend && !f->host->logic && takes &&
        firing_len == 1u && firings[0].entries.len == 0u &&
        !cetta_shared_transition_scope_active();
    TfStatus status = host_validated ? tf_valid(f, &g, retain, &valid)
                                    : TF_CONTINUE;
    if (retain && status == TF_CONTINUE && valid) {
        TfReadyReceipt *ready = cetta_malloc(sizeof(*ready));
        if (ready) {
            *ready = (TfReadyReceipt){.decision = CETTA_TRANSFORM_FIRED,
                .publications_owned = true};
            status = tf_hold_kernel(f, kernel, firings, &g, ready);
            if (status == TF_STOP)
                return status;
            free(ready);
            tf_groups_free(f, &g);
            return status;
        }
    }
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
            *ready = (TfReadyReceipt){.witnesses = witnesses, .count = kernel->len,
                .publications_owned = true, .protocol = true};
            TfStatus decided = TF_CONTINUE;
            if (tf_ready_current(f, ready) && tf_protocol_try(f, &fp, &g, &decided, true, false)) {
                if (decided == TF_STOP || decided == TF_CONTINUE) {
                    ready->decision = decided == TF_STOP ? CETTA_TRANSFORM_FIRED : CETTA_TRANSFORM_NONE;
                    status = tf_hold_kernel(f, kernel, firings, &g, ready);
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
        status = tf_valid(f, &g, false, &valid);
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
                if (!entry->space || entry->access == TF_PROBE ||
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
 * read is asked whether it stands, while the copies can still tell; and once all
 * is done, before anybody else can change it, the answers' entries name the
 * spaces, and their reads count from there. */
typedef struct TfLanded {
    Space *space;
    const SpaceEntry *since;
    struct TfLanded *next;
} TfLanded;

struct TfWaiting {
    TfFire fire;           /* as far as reading goes */
    TfPending *pending;
    TfLanded *landed;
    bool complete;         /* false: out of memory */
    bool knows;            /* the program is as the questions found it last */
};

typedef bool (*TfEntryVisit)(void *context, TfEntry *e);

static bool tf_entries_each(const TfEntries *entries, TfEntryVisit visit, void *context) {
    bool all = true;
    for (size_t i = 0u; all && i < entries->len; i++)
        all = visit(context, &entries->items[i]);
    return all;
}

/* Whether VISIT says so of all that the LEN ANSWERS rest on. */
static bool tf_answers_each(const TfCandidate *answers, size_t len,
                            TfEntryVisit visit, void *context) {
    bool all = true;
    for (size_t i = 0u; all && i < len; i++) {
        const TfCandidate *answer = &answers[i];
        all = tf_entries_each(&answer->kernel, visit, context);
        for (size_t r = 0u; all && r < answer->firing_len; r++)
            all = tf_entries_each(&answer->firings[r].entries, visit, context);
        for (const TfAsking *q = answer->asking; all && q; q = q->before)
            all = tf_entries_each(&q->reads, visit, context);
        for (const TfAsking *q = answer->all; all && q; q = q->beside)
            all = tf_entries_each(&q->reads, visit, context);
    }
    return all;
}

static bool tf_waiting_each(TfWaiting *w, TfEntryVisit visit) {
    const TfPending *pending = w->pending;
    return tf_answers_each(pending->items + pending->next, pending->len - pending->next,
                           visit, w);
}

/* The thread has left its step, or the step is done: a named state that E read
 * is one of the table that HOST, outside, has. */
static bool tf_named_outside(void *host, TfEntry *e) {
    TfNamedRead *read = e->access == TF_NAMED ? e->named : NULL;
    const Registry *names = read ? ((const CettaTransformHost *)host)->named_registry() : NULL;
    if (!read || read->registry == names)
        return true;
    if (read->revision != UINT64_MAX)
        read->revision = registry_state_revision(names, read->name);
    read->registry = names;
    return true;
}

/* What the legs before READ had found in ENDED, or, if that is NULL, in any copy of the
 * step's, is kept as rows. */
static bool tf_legs_keep(TfFire *f, const TfServiceRead *read, const Space *ended) {
    bool kept = true;
    space_look_question(true);
    for (size_t i = 0u; kept && read->legs && i < read->leg; i++) {
        TfLeg *leg = &read->legs->at[i];
        const Space *space = leg->rows || !leg->since ? NULL : leg->since->space;
        if (!space || !(ended ? space == ended : space->stands_for != NULL))
            continue;
        Atom **rows;
        CettaCount len;
        if (!space_entry_candidates(leg->since, read->legs->patterns->expr.elems[i], &rows, &len))
            continue;       /* nobody knows, then */
        leg->rows = arena_alloc(f->scratch, (len + 1u) * sizeof(*leg->rows));
        for (kept = leg->rows != NULL; kept && leg->row_len < len; leg->row_len++)
            kept = (leg->rows[leg->row_len] = atom_deep_copy(f->scratch, rows[leg->row_len]));
        free(rows);
    }
    space_look_question(false);
    return kept;
}

typedef struct {
    TfFire *fire;
    const Space *space;
    const TfOwn *own;   /* of the question in which it ends */
} TfEnded;

/* What E notes of a space that ends is judged for good. */
static bool tf_note_ends(void *context, TfEntry *e) {
    const TfEnded *end = context;
    TfServiceRead *read = e->access == TF_PROBE ? e->observation : NULL;
    if (!read) return true;
    if (!tf_legs_keep(end->fire, read, end->space)) read->fallen = true;
    for (size_t i = 0u; read->legs && i < read->legs->patterns->expr.len; i++)
        if (read->legs->at[i].space == end->space) read->legs->at[i].space = NULL;
    if (e->space == end->space) e->space = NULL;
    if (read->token.space == end->space) {
        *(read->own == end->own ? &read->over : &read->fallen) = true;
        read->token.space = NULL;
    }
    return true;
}

/* SPACE ends.  Only the code that runs had it, so that nobody changes it any more, and
 * what WALK's question has read there is no condition from now on.  For an answer that
 * a question before it gave, what it rests on is gone. */
static void tf_observe_ended(void *raw, const Space *space) {
    TfLetWalk *walk = raw;
    TfFire *f = walk->fire;
    TfOwn *own = walk->own;
    TfEnded end = {.fire = f, .space = space, .own = own};
    (void)tf_entries_each(&f->entries, tf_note_ends, &end);
    (void)tf_answers_each(f->candidates, f->candidate_len, tf_note_ends, &end);
    for (size_t i = 0u; own && i < own->row_len; i++)
        if (own->rows[i].space == space) own->rows[i].space = NULL;
    for (size_t i = 0u; own && i < own->take_len; i++)
        if (own->takes[i].space == space) own->takes[i].space = NULL;
    for (TfDirectRead *at = f->direct; at; at = at->next)
        if (at->entry.space == space) space_entry_end(&at->entry);
}

/* Inside the step, whose copies end with it: how many rows in them are its own. */
static void tf_own_ends(TfFire *f, TfOwn *own) {
    for (size_t i = 0u; !own->ended && i < own->row_len; i++) {
        TfOwnRow *its = &own->rows[i];
        CettaTransformCopy copy = {0};
        if (!f->host->step_copy(f->host->context, its->space, &copy) || !copy.space)
            continue;
        its->now = space_own_copies(copy.space, its->id, tf_own_steps(own, its->since),
                                    its->since, its->then, UINT64_MAX);
        its->since = 0u;
    }
    own->ended = true;
}

/* Inside the step.  What E read and what stands has been read in the step's copy
 * as it is now. */
static bool tf_waiting_asked(void *context, TfEntry *e) {
    TfWaiting *w = context;
    TfFire *f = &w->fire;
    if (e->access == TF_NAMED && !tf_named_stands(f->host, e->named))
        e->named->revision = UINT64_MAX;
    TfServiceRead *read = e->access == TF_PROBE ? e->observation : NULL;
    if (read && !tf_legs_keep(f, read, NULL))
        return false;
    if (read)
        tf_own_ends(f, read->own);
    if (read && tf_read_in_copy(read))
        return true;
    Space *space = read ? (Space *)read->token.space : NULL;
    CettaTransformCopy own = {0};
    if (!space || (space->stands_for
            ? space_read_token_unmoved(read->token, space)
            : !f->host->step_copy(f->host->context, space, &own)))
        return true;
    size_t rank;
    space_look_question(true);
    (void)tf_probe_stands(f, e, true, &rank);
    space_look_question(false);
    return !f->interrupted;
}

static TfLanded *tf_waiting_space(TfWaiting *w, Space *space) {
    TfLanded *at = w->landed;
    while (at && at->space != space)
        at = at->next;
    if (at)
        return at;
    at = arena_alloc(w->fire.scratch, sizeof(*at));
    if (!at || !space_retain_in_arena(space, w->fire.scratch))
        return NULL;
    *at = (TfLanded){.space = space, .next = w->landed};
    return w->landed = at;
}

/* SPACE, which has now what the step's copy had, is followed from here on.  NULL: out of
 * memory. */
static const TfLanded *tf_waiting_follows(TfWaiting *w, Space *space) {
    TfLanded *at = tf_waiting_space(w, space);
    if (at && !at->since)
        at->since = tf_direct_open(&w->pending->direct, w->fire.scratch, space);
    return at && at->since ? at : NULL;
}

/* A question has asked for a name that nothing had, which can lead to each of the spaces
 * where it has put something itself. */
static bool tf_own_lands(TfWaiting *w, TfOwn *own) {
    for (size_t i = 0u; i < own->row_len; i++) {
        TfOwnRow *its = &own->rows[i];
        if (its->since || !its->now || !its->space)
            continue;
        const TfLanded *at = tf_waiting_follows(w, its->space);
        if (!at)
            return false;
        its->since = at->since->serial;
        its->then = its->now;
    }
    return true;
}

/* The step is done, and E names what its copies stood for. */
static bool tf_waiting_lands_one(void *context, TfEntry *e) {
    TfWaiting *w = context;
    (void)tf_named_outside((void *)w->fire.host, e);
    if (e->space && e->space->stands_for) {
        TfLanded *at = tf_waiting_space(w, e->space->stands_for);
        if (!at)
            return false;
        e->space = at->space;
        e->revision = UINT64_MAX;  /* a condition is asked again */
    }
    TfServiceRead *read = e->access == TF_PROBE ? e->observation : NULL;
    if (!read || (read->token.space && !read->token.space->stands_for))
        return true;
    if (!read->token.space)
        return read->fallen || read->over || tf_own_lands(w, read->own);
    const TfLanded *at = tf_waiting_follows(w, read->token.space->stands_for);
    if (!at)
        return false;
    read->token = space_read_token(at->space);
    read->length = space_length64(at->space);
    read->edits = at->since;
    /* All that its question has changed itself is there. */
    read->passed = read->own->len;
    read->landed = read->landed ? read->landed : at->since->serial;
    return true;
}

static bool tf_waiting_lands(void *context) {
    TfWaiting *w = context;
    TfPending *pending = w->pending;
    CETTA_LOOK_COVER(asked_before);
    w->complete = w->complete && tf_waiting_each(w, tf_waiting_lands_one);
    /* The copies end; what else is held for the answers can go once nothing is. */
    for (TfDirectRead *read = pending->direct; read; read = read->next)
        if (read->entry.space && read->entry.space->stands_for)
            space_entry_close(&read->entry);
    if (!w->complete)
        return false;
    for (size_t i = 0u; i < pending->plan.len; i++) {
        TfConjunct *c = &pending->plan.items[i];
        c->space = c->space && c->space->stands_for ? c->space->stands_for : c->space;
    }
    /* What left a copy and came back never left its space. */
    pending->read_clock = 0u;
    pending->program = w->knows ? tf_knowledge(w->fire.host->program) : (TfKnowledge){0};
    for (TfElsewhere *at = pending->elsewhere; at; at = at->next)
        tf_elsewhere_now(at, w->knows ? at->space : NULL);
    return true;
}

static CettaTransformStepFate tf_waiting_commit(TfLook *look, Atom *source, Arena *a,
                                                TfPending *pending, Atom **error) {
    const CettaTransformSteps *steps = look->host->steps;
    TfWaiting w = {.fire = {.host = look->host, .scratch = a, .committing = true,
                            .direct = pending->direct},
                   .pending = pending};
    w.complete = steps->enter(look->step) && tf_waiting_each(&w, tf_waiting_asked);
    pending->direct = w.fire.direct;
    w.knows = w.complete && pending->program.theory.space == tf_program(look->host) &&
        tf_knowledge_current(&pending->program) &&
        tf_elsewhere_stands(look->host, pending->elsewhere);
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
    TfSection *run_step, TfLook *look, bool *lost, Atom **answer_out) {
    *answer_out = NULL;
    *lost = false;
    if (host && host->extension_basis_out) *host->extension_basis_out = NULL;
    if (!space || !sources || !template_atom || !host || !host->resolve_space ||
        !host->remove_atom || !host->add_atom || !host->evaluate)
        return CETTA_TRANSFORM_DECLINED;
    Arena scratch;
    arena_init_detached(&scratch);
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    TfDestination destination = {.space_ref = target,
        .split = target && tf_is_comma(template_atom)};
    TfFire f = {
        .host = host,
        .scratch = &scratch,
        .answer_arena = a,
        .template_atom = template_atom,
        .scope = &scope,
        .destination = target ? &destination : NULL,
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
    bool looks = false;
    if (held) {
        /* A run that holds them since its look has waited then. */
        TfHeld took = tf_plan_hold(step, &planner, &f.plan, false, target,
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
    f.checked_after = resuming || f.plan.has_let || looks || memory;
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
    f.borrow_match = !resuming && cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_TCALC &&
        host->decide_firing &&
        cetta_transform_tcalc_receipts() && !host->spend && !f.checked_after && !f.plan.has_all;
    for (size_t i = 0u; f.borrow_match && i < f.plan.len; i++)
        f.borrow_match = !f.plan.items[i].joint && !f.plan.items[i].part &&
            (f.plan.items[i].kind == TF_READ || f.plan.items[i].kind == TF_TAKE ||
             f.plan.items[i].kind == TF_AS);
    /* Keep conditions observed by a firing whose validation or admission
     * can call the host before publication. */
    f.conditions_asked_again = f.plan.has_let || memory || host->admit_take ||
        host->prepare_take || (target && (host->admit_add || host->admit_makes)) ||
        (host->logic && host->logic->selected_occurrence) ||
        (host->spend && !host->spend_poll_only);
    f.read_clock = space_prefix_epoch_clock();
    f.separate_branches = pending != NULL;
    size_t next = 0u;
    if (resuming) {
        f.plan = pending->plan;
        f.candidates = pending->items;
        f.candidate_len = pending->len;
        f.read_clock = pending->read_clock;
        f.conditions_kept = pending->conditions_kept;
        f.program = pending->program;
        f.elsewhere = pending->elsewhere;
        f.programs = pending->programs;
        f.direct = pending->direct;
        f.effects = true;
        next = pending->next;
        *pending = (TfPending){0};
    }
    /* Between the last question and the firing no code runs, unless answers
     * wait.  One that an (all ...) asks counts as several. */
    size_t questions = pending != NULL;
    for (size_t i = 0u; f.plan.has_let && i < f.plan.len; i++)
        if (f.plan.items[i].kind == TF_LET)
            questions += f.plan.has_all && i >= f.plan.kernel_len ? 2u : 1u;
    f.asks_again = f.plan.has_let && questions > 1u && host->program &&
        host->read_enter && host->read_leave;
    TfStatus status = resuming ? TF_CONTINUE : tf_walk(&f, 0u);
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
                (void)tf_answers_each(f.candidates, f.candidate_len, tf_named_outside,
                                      (void *)host);
        }
    }
    look->did = f.acts != 0u;
    if (f.interrupted)
        status = TF_INTERRUPTED;
    /* A let can have changed earlier matches. Check those saved candidates
     * in order. Otherwise reuse the selected footprint at its live revision. */
    bool decide = !f.answer && !*lost &&
        status == (f.checked_after ? TF_CONTINUE : TF_STOP);
    CettaLook *asked = looks ? tf_look_asked(look) : NULL;
    for (bool waits = decide && (looks || (resuming && shared)) &&
                      next < until, waited = false; waits;) {
        TfHeld took = tf_step_hold(&own_step, host, &scratch, NULL, false, asked,
                                   f.candidates + next, until - next, target);
        if (took == TF_HOLD_RENAMED && resuming) {
            tf_step_close(&own_step);
            continue;
        }
        if (took == TF_HELD && resuming && f.asks_again && !f.candidates[next].fallen &&
            f.candidates[next].program != tf_program_now(&f) && tf_program_tells(&f)) {
            /* Another branch has changed the program meanwhile. */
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
            if (f.candidates[i].error) {
                f.error = f.candidates[i].error;
                status = TF_ERROR;
                break;
            }
            if (!together) {
                size_t acts = f.acts;
                status = tf_candidates_asked(&f, i, i + 1u);
                if (f.acts != acts)
                    (void)tf_candidates_in_step(&f, i, i + 1u, false);
            }
            look->spoilt = look->spoilt || (look->did && f.candidates[i].fallen);
            if (status != TF_CONTINUE || f.candidates[i].fallen)
                continue;
            if (f.plan.has_let && host->program)
                f.knowledge = tf_knowledge(tf_program(host));
            bool is_new = true;
            if (f.plan.memory)
                status = tf_candidate_new(&f, &f.candidates[i], &is_new);
            if (status != TF_CONTINUE || !is_new)
                continue;
            look->spoilt = look->did;
            TfFootprint fp = {&f.candidates[i].kernel, f.candidates[i].firings,
                              f.candidates[i].firing_len, f.candidates[i].extension_basis};
            if (i == 0u && f.ready) {
                if (tf_ready_current(&f, f.ready)) {
                    f.tcalc = f.ready->protocol;
                    f.used_match_receipt = f.ready->protocol;
                    if (f.ready->decision == CETTA_TRANSFORM_FIRED) {
                        bool valid = false;
                        status = tf_conditions_hold(&f, &fp, &valid);
                        if (status == TF_CONTINUE && valid)
                            status = tf_commit(
                                &f, &fp, &f.ready->groups,
                                f.ready->publications_owned);
                    }
                    if (status == TF_STOP)
                        cetta_runtime_stats_inc(f.tcalc
                            ? CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING
                            : CETTA_RUNTIME_COUNTER_TRANSFORM_DIRECT_FIRING);
                    continue;
                }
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
    if (pending && next < f.candidate_len &&
        (outcome == CETTA_TRANSFORM_FIRED ||
         (outcome == CETTA_TRANSFORM_NONE && resuming) ||
         (outcome == CETTA_TRANSFORM_ERROR && host->dialect == CETTA_TRANSFORM_DIALECT_HE))) {
        *pending = (TfPending){f.plan, f.candidates, f.candidate_len, next,
                               f.read_clock, f.conditions_kept, f.program,
                               f.elsewhere, f.programs, f.direct};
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
        fprintf(stderr, " (engine %s) (requested-engine %s) (knowledge per-firing) (fast-path %s)\n",
                cetta_transform_engine_spellings[f.tcalc ? CETTA_TRANSFORM_ENGINE_TCALC : CETTA_TRANSFORM_ENGINE_DIRECT],
                cetta_transform_engine_spellings[cetta_transform_engine()],
                f.used_match_receipt ? "retained-match" :
                f.used_early_checks ? "early-checks" : "none");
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
    TfSection *run_step, TfLook *search, bool *withheld, bool *spoilt,
    Atom **answer_out) {
    TfLook look = {0};
    for (;;) {
        bool lost;
        CettaTransformOutcome outcome = tf_fire_attempt(
            a, space, sources, template_atom, target, host, prepared, selected,
            reader, pending, run_step, &look, &lost, answer_out);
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
                           NULL, NULL, NULL, NULL, NULL, NULL, NULL, NULL, answer_out);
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
            TfStatus status = tf_walk(&f, 0u);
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
    bool *protocol_used, Atom **collection_out, uint64_t *count_out) {
    if (protocol_used) *protocol_used = false;
    bool bag = mode != CETTA_STEP_READS_ORDERED;
    Arena scratch;
    arena_init_detached(&scratch);
    CETTA_FRAME_IDENTITY_SCOPE(scope);
    TfAnswers answers = {.count_only = count_only};
    TfFire f = {
        .host = host,
        .scratch = &scratch,
        .answer_arena = a,
        .template_atom = template_atom,
        .scope = &scope,
        .reads_answers = &answers,
        .bag = bag,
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
        TfStatus status = tf_walk(&f, 0u);
        /* An atom holding variables is renamed in this step's frame: an answer
         * holding one would outlive its names, so the caller reads it. */
        if (answers.open_result && status == TF_CONTINUE)
            status = TF_FAIL;
        for (size_t i = 0u; !count_only && status == TF_CONTINUE && i < answers.len; i++)
            if (atom_has_vars(answers.items[i]))
                status = TF_FAIL;
        if (f.interrupted) {
            outcome = CETTA_TRANSFORM_INTERRUPTED;
        } else if (status == TF_CONTINUE) {
            if (!count_only)
                *collection_out = atom_expr(a, answers.items, (CettaExprLen)answers.len);
            *count_out = answers.len;
            outcome = count_only || *collection_out ? CETTA_TRANSFORM_FIRED
                                      : CETTA_TRANSFORM_DECLINED;
        }
        bindings_builder_free(&f.builder);
    }
    free(answers.items);
    free(f.entries.items);
    free(f.plan.items);
    arena_free(&scratch);
    return outcome;
}

static CettaTransformOutcome tf_reads_only_collect(
    const CettaTransformHost *host, Arena *a, Atom *space, Atom *conjuncts,
    Atom *pattern, Atom *template_atom, CettaStepReads mode, bool count_only,
    bool request_protocol,
    bool *protocol_used, Atom **collection_out, uint64_t *count_out) {
    CettaClaim *claim = NULL;
    for (;;) {
        CettaLook look = {.claim = claim};
        CettaTransformOutcome outcome = tf_reads_only_attempt(
            host, a, space, conjuncts, pattern, template_atom, mode, count_only,
            request_protocol, &look, protocol_used, collection_out, count_out);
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
        pattern, template_atom, mode, count_only, false, NULL, collection_out, count_out);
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
    ArenaMark asked;      /* PROPOSALS as they stand before a look */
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
    CettaTransformRun *run = calloc(1u, sizeof(*run));
    if (!run)
        return NULL;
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
    run->asked = arena_mark(&run->proposals);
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
        TfHeld took = tf_plan_hold(step, &planner, &run->plan, false, run->target,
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
        /* This observer stops at the first successful destination count, so
         * its reader is done once a firing is about to write, and then keeps
         * no space from being written in place.  A declined firing writes
         * nothing, and the same reader goes on past it. */
        run->release_before_write = run->demand == CETTA_TRANSFORM_FIRST &&
            run->target && !run->host->spend && !cetta_shared_transition_scope_active();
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
    arena_reset(&run->proposals, run->asked);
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
            run->held ? step : NULL, search ? &run->look : NULL, &withheld,
            &run->spoilt, fired);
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
        pending, NULL, &run->look, lost, fired);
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
    for (;;) {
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
            arena_reset(&run->attempt, run->empty_attempt);
            outcome = run->stands ? CETTA_TRANSFORM_NONE
                                  : tf_run_candidate(run, &candidate);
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
            if (outcome == CETTA_TRANSFORM_ERROR &&
                run->host->dialect == CETTA_TRANSFORM_DIALECT_HE &&
                tf_run_goes_past_errors(run))
                return outcome;
            return tf_run_stop(run, outcome);
        }
        run->published = true;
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
        CettaTransformOutcome reads =
            tf_reads_only_collect(host, a, space, listed, NULL, template_atom,
                                  CETTA_STEP_READS_BAG, count_only,
                                  cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_TCALC &&
                                      host->decide_firing != NULL,
                                  &protocol_used, collection_out, count_out);
        if (reads != CETTA_TRANSFORM_DECLINED) {
            outcome = reads;
            if (reads == CETTA_TRANSFORM_FIRED) {
                cetta_runtime_stats_add(protocol_used
                        ? CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FIRING
                        : CETTA_RUNTIME_COUNTER_TRANSFORM_DIRECT_FIRING, *count_out);
                if (!protocol_used && cetta_transform_engine() == CETTA_TRANSFORM_ENGINE_TCALC)
                    cetta_runtime_stats_add(CETTA_RUNTIME_COUNTER_TRANSFORM_TCALC_FALLBACK,
                                             *count_out);
            }
            if (transform_trace()) {
                fprintf(stderr, "[transform] fired, reads only: %zu answers ",
                        (size_t)*count_out);
                atom_print(call, stderr);
                fprintf(stderr, " (engine %s) (requested-engine %s) (knowledge per-firing) (fast-path %s)\n",
                    protocol_used ? "tcalc" : "direct",
                    cetta_transform_engine_spellings[cetta_transform_engine()],
                    protocol_used ? "ground-read-batch" : "none");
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
