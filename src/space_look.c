#include "space_look.h"

#include "match.h"
#include "shared_transition.h"
#include "space.h"
#include "space_alias.h"
#include "term_equality.h"
#include "waiting_rules.h"
#include <inttypes.h>

#include <stdlib.h>
#include <string.h>

_Thread_local CettaLook *cetta_look;
_Thread_local uint32_t cetta_look_covered;
_Thread_local uint32_t cetta_look_checks;

/* ── Questions ──────────────────────────────────────────────────────────────
 *
 * A pattern, or an atom that comes or goes, as a writer compares the two: its
 * nodes in prefix order.  Whatever is not described may be anything, so a
 * question may be told too much and never too little. */

enum {
    QUESTION_NODES = 48u,  /* described of one pattern */
    SET_QUESTIONS = 64u,   /* kept apart in a set, then by head alone, and
                              then as everything; names are all kept */
    WATCH_PLACES = 256u,
};

/* ASK_VALUE: some value, which another kind may equal, and no expression. */
typedef enum {
    ASK_ANY, ASK_VALUE, ASK_SYMBOL, ASK_INTEGER, ASK_STRING, ASK_HANDLE, ASK_EXPR
} AskKind;

typedef struct {
    uint64_t value;  /* the symbol, the integer, the string's key, or what the
                        handle is of */
    uint32_t arity;  /* of an expression, 0 for any */
    uint16_t known;  /* ... how many of its elements follow, from the first */
    uint16_t end;    /* the node after all of this one's */
    uint8_t kind;
} AskNode;

/* When a pattern of a rule has asked it: moments are counted from 1 by the changes
 * that the rule's own questions had made till then (LookChanges); 0 is never. */
typedef struct {
    uint32_t last;
    uint32_t kept;   /* the last before the step that may yet be undone */
} AskedWhen;

typedef struct {
    uint64_t key;
    uint32_t len;
    AskedWhen when;
    AskNode nodes[QUESTION_NODES];
} Question;

static AskNode value_node(const Atom *value) {
    switch (value->ground.gkind) {
    case GV_INT:
        return (AskNode){.kind = ASK_INTEGER, .value = (uint64_t)value->ground.ival};
    case GV_STRING:
        return (AskNode){.kind = ASK_STRING,
            .value = cetta_term_key_bytes(value->ground.sval, value->ground.slen)};
    case GV_FLOAT:
    case GV_BOOL:
    case GV_BIGINT:
    case GV_RATIONAL:
        return (AskNode){.kind = ASK_VALUE};
    case GV_SPACE: {
        const Space *space = value->ground.ptr;
        if (g_match_spaces_custom)
            break;
        while (space && space->stands_for)
            space = space->stands_for;
        return (AskNode){.kind = ASK_HANDLE, .value = (uintptr_t)space};
    }
    case GV_FOREIGN:
        return (AskNode){.kind = ASK_HANDLE, .value = (uintptr_t)value->ground.ptr};
    default:
        break;
    }
    return (AskNode){.kind = ASK_ANY};
}

static void question_describe(Question *q, const Atom *pattern) {
    uint32_t at = q->len++;
    AskNode node = {.kind = ASK_ANY};
    SymbolId symbol;
    switch (pattern ? pattern->kind : ATOM_VAR) {
    case ATOM_SYMBOL:
        /* A symbol no table numbers yet may be numbered by a writer. */
        if ((symbol = atom_symbol_current_id(pattern)) != SYMBOL_ID_NONE) {
            node.kind = ASK_SYMBOL;
            node.value = symbol;
        }
        break;
    case ATOM_GROUNDED:
        node = value_node(pattern);
        break;
    case ATOM_EXPR:
        if (pattern->expr.len == 0u || pattern->expr.len > UINT32_MAX ||
            atom_is_carrier(pattern))
            break;
        node.kind = ASK_EXPR;
        node.arity = (uint32_t)pattern->expr.len;
        for (; node.known < pattern->expr.len && q->len < QUESTION_NODES;
             node.known++)
            question_describe(q, pattern->expr.elems[node.known]);
        break;
    case ATOM_VAR:
        break;
    }
    node.end = (uint16_t)q->len;
    q->nodes[at] = node;
}

/* The same for the stored atom ID of U; CETTA_ATOM_ID_NONE: anything.  What
 * holds a handle, or a name no table numbers, has no record and is read as the
 * atom it is. */
static void question_describe_stored(Question *q, const TermUniverse *u, AtomId id) {
    const CettaTermHdr *hdr = id != CETTA_ATOM_ID_NONE ? tu_hdr(u, id) : NULL;
    if (!hdr) {
        question_describe(q, u && id != CETTA_ATOM_ID_NONE
                                 ? term_universe_peek_atom(u, id) : NULL);
        return;
    }
    uint32_t at = q->len++;
    AskNode node = {.kind = ASK_ANY};
    if (hdr->tag == ATOM_SYMBOL) {
        node.kind = ASK_SYMBOL;
        node.value = hdr->sym_or_head;
    } else if (hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT) {
        node.kind = ASK_INTEGER;
        node.value = (uint64_t)tu_int(u, id);
    } else if (hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_STRING) {
        node.kind = ASK_STRING;
        node.value = cetta_term_key_bytes(tu_string_cstr(u, id), tu_string_len(u, id));
    } else if (hdr->tag == ATOM_GROUNDED &&
               (hdr->subtag == GV_FLOAT || hdr->subtag == GV_BOOL ||
                hdr->subtag == GV_BIGINT || hdr->subtag == GV_RATIONAL)) {
        node.kind = ASK_VALUE;
    } else if (hdr->tag == ATOM_EXPR && !tu_hdr_is_carrier(u, hdr) &&
               (hdr->aux32 & CETTA_TERM_HDR_DATA_MASK) != 0u) {
        node.kind = ASK_EXPR;
        node.arity = hdr->aux32 & CETTA_TERM_HDR_DATA_MASK;
        for (; node.known < node.arity && q->len < QUESTION_NODES; node.known++)
            question_describe_stored(q, u, tu_child_from_header(u, hdr, node.known));
    }
    node.end = (uint16_t)q->len;
    q->nodes[at] = node;
}

static void question_close(Question *q) {
    uint64_t key = UINT64_C(0x9E3779B97F4A7C15);
    for (uint32_t i = 0u; i < q->len; i++) {
        const AskNode *node = &q->nodes[i];
        key = (key ^ node->value) * UINT64_C(0xFF51AFD7ED558CCD);
        key = (key ^ (key >> 29u) ^ node->arity ^ ((uint64_t)node->kind << 40u) ^
               ((uint64_t)node->known << 48u)) * UINT64_C(0xC4CEB9FE1A85EC53);
    }
    q->key = key;
}

static bool question_same(const Question *left, const Question *right) {
    bool same = left->key == right->key && left->len == right->len;
    for (uint32_t i = 0u; same && i < left->len; i++) {
        const AskNode *a = &left->nodes[i], *b = &right->nodes[i];
        same = a->kind == b->kind && a->value == b->value &&
               a->arity == b->arity && a->known == b->known;
    }
    return same;
}

/* A question that is kept has room for no more nodes than it has. */
static size_t question_size(const Question *q) {
    return offsetof(Question, nodes) + q->len * sizeof(AskNode);
}

static Question *question_copy(const Question *q) {
    Question *copy = malloc(question_size(q));
    if (copy) {
        memcpy(copy, q, question_size(q));
        copy->when = (AskedWhen){0};
    }
    return copy;
}

/* The name with the symbol ID, as what is asked or changed of a table. */
static void question_name(Question *q, SymbolId id) {
    q->len = 1u;
    q->nodes[0] = (AskNode){.kind = id != SYMBOL_ID_NONE ? ASK_SYMBOL : ASK_ANY,
                            .value = id, .end = 1u};
    question_close(q);
}

/* Q forgets everything but what an atom it meets begins with. */
static void question_keep_head(Question *q) {
    if (q->nodes[0].kind == ASK_EXPR && q->nodes[0].known > 0u) {
        AskNode head = q->nodes[1];
        if (head.kind == ASK_EXPR)
            head = (AskNode){.kind = ASK_ANY};
        head.end = 2u;
        q->nodes[0].known = 1u;
        q->nodes[0].end = 2u;
        q->nodes[1] = head;
        q->len = 2u;
    }
    question_close(q);
}

/* Whether one atom may meet both the question A from its node I on and the
 * question B from its node J on. */
static bool nodes_meet(const Question *a, uint32_t i, const Question *b, uint32_t j) {
    const AskNode *x = &a->nodes[i], *y = &b->nodes[j];
    if (x->kind == ASK_ANY || y->kind == ASK_ANY)
        return true;
    if (x->kind == ASK_VALUE || y->kind == ASK_VALUE)
        return x->kind != ASK_EXPR && y->kind != ASK_EXPR;
    if (x->kind != y->kind)
        return (x->kind == ASK_SYMBOL && y->kind == ASK_STRING) ||
            (x->kind == ASK_STRING && y->kind == ASK_SYMBOL);
    if (x->kind != ASK_EXPR)
        return x->value == y->value;
    bool meet = x->arity == y->arity || x->arity == 0u || y->arity == 0u;
    for (uint32_t k = 0u, m = i + 1u, n = j + 1u;
         meet && k < x->known && k < y->known; k++) {
        meet = nodes_meet(a, m, b, n);
        m = a->nodes[m].end;
        n = b->nodes[n].end;
    }
    return meet;
}

/* Whether an atom that begins with the symbol HEAD, or is it, may meet Q. */
static bool question_begins(const Question *q, const Question *head) {
    bool inner = q->nodes[0].kind == ASK_EXPR && q->nodes[0].known > 0u;
    return q->nodes[0].kind == ASK_EXPR && !inner
        ? true : nodes_meet(q, inner ? 1u : 0u, head, 0u);
}

/* Some atoms of a space: all that meet one of its questions, those that make
 * its definitions, or everything.  Or some NAMES of a table. */
typedef struct {
    bool whole, definitions, names, checks;
    uint32_t len, cap;
    AskedWhen when;     /* where it is everything */
    Question **items;
    uint32_t *places;   /* 2 CAP of them, once it has many: the number of the
                           question whose key leads there, from 1 */
} QuestionSet;

static bool set_any(const QuestionSet *set) {
    return set->whole || set->definitions || set->len != 0u;
}

static void set_free(QuestionSet *set) {
    for (uint32_t i = 0u; i < set->len; i++)
        free(set->items[i]);
    free(set->items);
    free(set->places);
    *set = (QuestionSet){.names = set->names, .checks = set->checks};
}

/* The place of QUESTION, or the free one where it would be. */
static uint32_t *set_place(const QuestionSet *set, const Question *question) {
    uint32_t last = 2u * set->cap - 1u, at = (uint32_t)(question->key >> 32u) & last;
    while (set->places[at] && !question_same(set->items[set->places[at] - 1u], question))
        at = (at + 1u) & last;
    return &set->places[at];
}

static Question *set_find(const QuestionSet *set, const Question *question) {
    if (set->places) {
        uint32_t number = *set_place(set, question);
        return number ? set->items[number - 1u] : NULL;
    }
    for (uint32_t i = 0u; i < set->len; i++)
        if (question_same(set->items[i], question))
            return set->items[i];
    return NULL;
}

/* Room for one more question in SET. */
static bool set_grow(QuestionSet *set) {
    uint32_t cap = set->cap ? set->cap * 2u : 4u;
    Question **items = realloc(set->items, cap * sizeof(*items));
    if (!items)
        return false;
    set->items = items;
    uint32_t *places = cap > SET_QUESTIONS ? calloc(2u * (size_t)cap, sizeof(*places)) : NULL;
    if (!places && cap > SET_QUESTIONS)
        return false;
    free(set->places);
    set->places = places;
    set->cap = cap;
    for (uint32_t i = 0u; places && i < set->len; i++)
        *set_place(set, items[i]) = i + 1u;
    return true;
}

static bool set_has(const QuestionSet *set, const Question *question) {
    return set->whole || set_find(set, question);
}

typedef struct SpaceWatch SpaceWatch;
static void watch_joins(SpaceWatch *watch, const Question *question,
                        AskedWhen *when, AskedWhen other);

/* The questions of SET, by what an atom begins with alone, once each.  Where patterns
 * wait for them (SpaceWatch.waited), they do so at WAITS. */
static void set_keep_heads(QuestionSet *set, SpaceWatch *waits) {
    uint32_t len = set->len;
    set->len = 0u;
    for (uint32_t i = 0u; i < len; i++) {
        Question *q = set->items[i];
        question_keep_head(q);
        Question *same = set_find(set, q);
        if (!same) {
            set->items[set->len++] = q;
            continue;
        }
        if (waits)
            watch_joins(waits, same, &same->when, q->when);
        free(q);
    }
}

static Question *set_everything(QuestionSet *set, SpaceWatch *waits) {
    set->whole = true;
    for (uint32_t i = 0u; waits && i < set->len; i++)
        watch_joins(waits, NULL, &set->when, set->items[i]->when);
    return NULL;
}

/* QUESTION, which SET does not have, is in it from here on: as what is answered, or
 * with everything for NULL. */
static Question *set_add(QuestionSet *set, const Question *question,
                         SpaceWatch *waits) {
    if (set->len == SET_QUESTIONS && !set->names && !set->checks) {
        set_keep_heads(set, waits);
        Question head;
        memcpy(&head, question, question_size(question));
        question_keep_head(&head);
        Question *same = set_find(set, &head);
        if (same)
            return same;
        if (set->len > SET_QUESTIONS / 2u)
            return set_everything(set, waits);
    }
    Question *kept = set->len < set->cap || set_grow(set) ? question_copy(question) : NULL;
    if (!kept)
        return set_everything(set, waits);
    set->items[set->len++] = kept;
    if (set->places)
        *set_place(set, kept) = set->len;
    return kept;
}

/* ── Watches ────────────────────────────────────────────────────────────────
 *
 * One look at one space, or at one table of names, kept where its writers
 * find it: in one of a fixed number of places, chosen by its address.
 * A place outlives every space, so a look can take its watch away whatever
 * became of the space, holding nothing. */

/* DELTA copies of the atom ID, which WHAT describes, have come or gone. */
typedef struct {
    AtomId id;
    int64_t delta;
    Question *what;            /* NULL: any */
} LookChange;

/* What a rule's questions have changed at a watch, in the order in which it
 * happened. */
typedef struct {
    uint32_t len, cap;
    uint32_t seen;             /* those before were there when a pattern asked last, */
    uint32_t kept;             /* and those before when the step began */
    LookChange *items;
} LookChanges;

struct SpaceWatch {
    SpaceWatch *next, *before; /* at its place, while it stands there */
    SpaceWatch *older;         /* the look's */
    struct WatchPlace *place;
    const void *subject;       /* the space, NULL once it is gone, or the
                                * table of names */
    uint64_t hash;             /* of its address */
    void *pin;
    CettaLook *look;
    bool names;
    bool follows;              /* a copy answers for the space, as it was
                                * before PASSED (space_look_follow) */
    QuestionSet asked;
    QuestionSet waited;        /* what a rule's patterns have asked of that, */
    LookChanges changes;       /* and what its questions have changed of it since */
    QuestionSet passed;        /* atoms that have changed, and met nothing
                                * asked till then */
    _Atomic bool any_passed;
};

typedef struct WatchPlace {
    _Alignas(64) CettaLeafLock lock;
    SpaceWatch *_Atomic first; /* who has watched longest is told first */
    SpaceWatch *last;
    _Atomic uint32_t claims;   /* in the line, on spaces at this place */
} WatchPlace;

static WatchPlace g_watch_places[WATCH_PLACES];

static uint64_t subject_hash(const void *subject) {
    return (uint64_t)(uintptr_t)subject * UINT64_C(0x9E3779B97F4A7C15);
}

static WatchPlace *watch_place(const void *subject) {
    return &g_watch_places[(subject_hash(subject) >> 56u) % WATCH_PLACES];
}

static uint32_t look_slot(const CettaLook *look, uint64_t hash) {
    return (uint32_t)(hash >> 32u) & (look->slots - 1u);
}

#define WATCH_PLACE_SECTION(name, place)                                  \
    CETTA_SCOPED_LEAF(name, &(place)->lock, CETTA_LEAF_RANK_WATCH)

bool space_look_watched(const Space *s) {
    return atomic_load_explicit(&watch_place(s)->first, memory_order_relaxed) != NULL;
}

/* A change of a space as its watches are told of it: its definitions, the atom
 * WHAT that has come or gone, any that begins with it, or nobody knows what. */
typedef struct {
    const Question *what;
    bool definitions, begins;
} Told;

/* Whether what is TOLD may meet SET. */
static bool set_concerned(const QuestionSet *set, const Told *told) {
    if (set->whole)
        return true;
    if (told->definitions)
        return set->definitions;
    if (!told->what)
        return set->definitions || set->len != 0u;
    bool meets = false;
    for (uint32_t i = 0u; !meets && i < set->len; i++)
        meets = told->begins ? question_begins(set->items[i], told->what)
                             : nodes_meet(set->items[i], 0u, told->what, 0u);
    return meets;
}

/* Whether what is ASKED, or everything for NULL, may meet SET. */
static bool set_meets(const QuestionSet *set, const Question *asked,
                      bool definitions) {
    if (set->whole)
        return true;
    if (definitions)
        return set->definitions;
    if (!asked)
        return set->definitions || set->len != 0u;
    bool meets = false;
    for (uint32_t i = 0u; !meets && i < set->len; i++)
        meets = nodes_meet(set->items[i], 0u, asked, 0u);
    return meets;
}

/* A change that met nothing WATCH has asked: what it asks later may. */
static void watch_pass(SpaceWatch *watch, const Told *told) {
    QuestionSet *passed = &watch->passed;
    if (told->definitions)
        passed->definitions = true;
    else if (told->begins || !told->what)
        passed->whole = true;
    else if (!set_has(passed, told->what))
        (void)set_add(passed, told->what, NULL);
    atomic_store_explicit(&watch->any_passed, true, memory_order_relaxed);
}

static SpaceWatch *place_first(const WatchPlace *place) {
    return atomic_load_explicit(&place->first, memory_order_relaxed);
}

/* What of SUBJECT the look of WATCH is to be told of: all it has asked, unless it
 * is told already, or the change is its own.  A rule may be ready again through its
 * own firing; what its questions change of a space is noted elsewhere
 * (questions_change). */
static const QuestionSet *watch_waits(const SpaceWatch *watch, const void *subject) {
    const CettaLook *look = watch->look;
    if (watch->subject != subject ||
        atomic_load_explicit(&look->told, memory_order_relaxed))
        return NULL;
    if (look->thread == &cetta_look && (look->asks || look->settles))
        return watch->names ? &watch->waited : NULL;
    bool own = look->thread == &cetta_look && !look->rule &&
        (look->reads || look->apart);
    return own ? NULL : &watch->asked;
}

static void look_tell(CettaLook *look) {
    atomic_store_explicit(&look->told, true, memory_order_release);
    if (__builtin_expect(look->rule != NULL, 0))
        waiting_rule_wake(look->rule);
}

static void watches_tell(const Space *s, const Told *told) {
    WatchPlace *place = watch_place(s);
    WATCH_PLACE_SECTION(section, place);
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next) {
        const QuestionSet *asked = watch_waits(watch, s);
        if (asked && set_concerned(asked, told))
            look_tell(watch->look);
        else if (asked && watch->follows)
            watch_pass(watch, told);
    }
}

bool space_look_awaited(const Space *s, const Atom *pattern) {
    WatchPlace *place = watch_place(s);
    if (!place_first(place))
        return false;
    Question what;
    what.len = 0u;
    question_describe(&what, pattern);
    question_close(&what);
    const Told told = {.what = &what};
    WATCH_PLACE_SECTION(section, place);
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next)
        if (watch->subject == s && watch->look->rule &&
            set_concerned(&watch->asked, &told))
            return true;
    return false;
}

static void names_tell(const WatchPlace *place, const void *table, SymbolId id) {
    Question name;
    question_name(&name, id);
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next) {
        const QuestionSet *asked = watch_waits(watch, table);
        if (asked && (asked->whole || (id == SYMBOL_ID_NONE ? asked->len != 0u
                                                            : set_find(asked, &name) != NULL)))
            look_tell(watch->look);
    }
}

void space_look_name_changed(const void *table, SymbolId id) {
    WatchPlace *place = watch_place(table);
    if (!place_first(place))
        return;
    WATCH_PLACE_SECTION(section, place);
    names_tell(place, table, id);
}

void space_look_name_given(SharedNames *names, const SharedName *given) {
    WatchPlace *place = watch_place(names->subject);
    WATCH_PLACE_SECTION(section, place);
    names_tell(place, names->subject, atom_symbol_current_id(given->symbol));
    atomic_store_explicit(&names->latest, given, memory_order_release);
}

/* DELTA copies of the atom ID in S, which WHAT is to describe. */
static Told told_of(const Space *s, AtomId id, int64_t delta, Question *what) {
    Told told = {.begins = delta == 0};
    if (id != CETTA_ATOM_ID_NONE && s->native.universe) {
        what->len = 0u;
        question_describe_stored(what, s->native.universe, id);
        question_close(what);
        told.what = what;
    }
    return told;
}

static void questions_change(const Space *s, AtomId id, int64_t delta);

/* Each of the listeners of space_look_tell. */
bool space_look_heard(const Space *s, bool leaves) {
    return cetta_look != NULL || s->rules || (leaves && space_copies_counted()) ||
        space_look_watched(s);
}

void space_look_tell(Space *s, AtomId id, int64_t delta) {
    if (__builtin_expect(cetta_look != NULL, 0) && s)
        questions_change(s, id, delta);
    if (__builtin_expect(s && s->stands_for, 0)) {
        /* A step's own copy, and nobody else looks at it. */
        const CettaLook *look = cetta_look;
        while (look && !look->claim)
            look = look->enclosing;
        if (look)
            space_claim_change_stored(&(CettaClaim *){look->claim}, s,
                                      s->native.universe, id, delta <= 0);
        return;
    }
    const bool goes = !__builtin_expect(s && s->rules, 0) ||
        space_waiting_told(s, id, delta);
    if (__builtin_expect(delta < 0 && space_copies_counted(), 0) && s && goes &&
        id != CETTA_ATOM_ID_NONE)
        space_copies_left(s, id, (uint64_t)-delta);
    if (!s || !space_look_watched(s))
        return;
    Question what;
    const Told told = told_of(s, id, delta, &what);
    watches_tell(s, &told);
}

void space_look_tell_definitions(Space *s) {
    if (s && space_look_watched(s))
        watches_tell(s, &(Told){.definitions = true});
}

static void watch_unlink(SpaceWatch *watch) {
    if (!watch->subject)
        return;
    if (watch->next)
        watch->next->before = watch->before;
    else
        watch->place->last = watch->before;
    if (watch->before)
        watch->before->next = watch->next;
    else
        atomic_store_explicit(&watch->place->first, watch->next, memory_order_relaxed);
    __atomic_store_n(&watch->subject, (void *)NULL, __ATOMIC_RELEASE);
}

void space_look_forget(Space *s) {
    if (!s || !space_look_watched(s))
        return;
    WatchPlace *place = watch_place(s);
    WATCH_PLACE_SECTION(section, place);
    SpaceWatch *next;
    for (SpaceWatch *watch = place_first(place); watch; watch = next) {
        next = watch->next;
        if (watch->subject == s)
            watch_unlink(watch);
    }
}

/* ── Looks ──────────────────────────────────────────────────────────────── */

static uint64_t look_clock(void) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    return (uint64_t)now.tv_sec * UINT64_C(1000000000) + (uint64_t)now.tv_nsec;
}

static void *look_alloc(size_t size) {
    void *block = calloc(1u, size);
    if (!block) {
        fputs("fatal: CeTTa look exhausted memory\n", stderr);
        abort();
    }
    return block;
}

static int change_order(const void *x, const void *y) {
    const LookChange *a = x, *b = y;
    return (a->id > b->id) - (a->id < b->id);
}

/* Of the changes of one atom among the LEN ITEMS one is left, or none. */
static uint32_t changes_sum(LookChange *items, uint32_t len) {
    uint32_t left = 0u;
    if (len > 1u)
        qsort(items, len, sizeof(*items), change_order);
    for (uint32_t i = 0u, next; i < len; i = next) {
        LookChange sum = items[i];
        for (next = i + 1u; next < len && items[next].id == sum.id; next++) {
            sum.delta += items[next].delta;
            free(items[next].what);
        }
        if (sum.delta != 0)
            items[left++] = sum;
        else
            free(sum.what);
    }
    return left;
}

static void changes_cut(LookChanges *changes, uint32_t len) {
    while (changes->len > len)
        free(changes->items[--changes->len].what);
    changes->seen = len;
}

static void watch_changed(SpaceWatch *watch, AtomId id, int64_t delta,
                          const Question *what) {
    LookChanges *changes = &watch->changes;
    if (changes->len == changes->cap) {
        /* No pattern has asked between the last ones. */
        changes->len = changes->seen +
            changes_sum(changes->items + changes->seen, changes->len - changes->seen);
        if (changes->len >= changes->cap / 2u) {
            changes->cap = changes->cap ? changes->cap * 2u : 8u;
            LookChange *items = look_alloc(changes->cap * sizeof(*items));
            for (uint32_t i = 0u; i < changes->len; i++)
                items[i] = changes->items[i];
            free(changes->items);
            changes->items = items;
        }
    }
    changes->items[changes->len++] = (LookChange){id, delta, question_copy(what)};
}

/* Whether QUESTION, or everything for NULL, met the same atoms at the moments FROM
 * and TO. */
static bool watch_found_alike(const SpaceWatch *watch, const Question *question,
                              uint32_t from, uint32_t to) {
    LookChange few[16u];
    LookChange *some = to - from > 16u ? look_alloc((to - from) * sizeof(*some)) : few;
    uint32_t len = 0u;
    for (uint32_t i = from; i < to; i++) {
        const LookChange *change = &watch->changes.items[i - 1u];
        if (!question || !change->what || nodes_meet(question, 0u, change->what, 0u))
            some[len++] = (LookChange){.id = change->id, .delta = change->delta};
    }
    len = changes_sum(some, len);
    if (some != few)
        free(some);
    return len == 0u;
}

/* QUESTION has been asked at the moment *AT, and at ANOTHER: which of them is the
 * last, and whether it met the same atoms at both. */
static bool watch_asked_alike(const SpaceWatch *watch, const Question *question,
                              uint32_t *at, uint32_t another) {
    uint32_t from = *at < another ? *at : another;
    *at = *at < another ? another : *at;
    return from == 0u || from == *at ||
        watch_found_alike(watch, question, from, *at);
}

/* What patterns have asked at WHEN and at OTHER is QUESTION from here on. */
static void watch_joins(SpaceWatch *watch, const Question *question,
                        AskedWhen *when, AskedWhen other) {
    CettaLook *look = watch->look;
    if (!watch_asked_alike(watch, question, &when->last, other.last))
        look->differs = true;
    if (!watch_asked_alike(watch, question, &when->kept, other.kept))
        look->differed = true;
}

/* A pattern asks QUESTION, or everything for NULL, now, or would. */
static void watch_waits_for(SpaceWatch *watch, const Question *question) {
    QuestionSet *waited = &watch->waited;
    LookChanges *changes = &watch->changes;
    Question *kept = question ? set_find(waited, question) : NULL;
    if (question && !kept)
        kept = set_add(waited, question, watch);
    if (!kept)
        waited->whole = true;
    if (!watch_asked_alike(watch, kept, kept ? &kept->when.last : &waited->when.last,
                           changes->len + 1u))
        watch->look->differs = true;
    changes->seen = changes->len;
}

/* Whether what the patterns have asked at WATCH meets the atoms that it met. */
static bool watch_stands(SpaceWatch *watch) {
    QuestionSet *waited = &watch->waited;
    uint32_t now = watch->changes.len + 1u;
    bool stands = watch_asked_alike(watch, NULL, &waited->when.last, now);
    for (uint32_t i = 0u; stands && i < waited->len; i++)
        stands = watch_asked_alike(watch, waited->items[i],
                                   &waited->items[i]->when.last, now);
    return stands;
}

/* A step of the rule's begins to change something. */
static void look_keep(CettaLook *look) {
    look->acted = look->undoable = true;
    look->differed = look->differs;
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        QuestionSet *waited = &watch->waited;
        watch->changes.kept = watch->changes.seen = watch->changes.len;
        waited->when.kept = waited->when.last;
        for (uint32_t i = 0u; i < waited->len; i++)
            waited->items[i]->when.kept = waited->items[i]->when.last;
    }
}

/* Nothing that has been asked or done in it since then has been. */
static void look_undo(CettaLook *look) {
    look->differs = look->differed;
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        QuestionSet *waited = &watch->waited;
        changes_cut(&watch->changes, watch->changes.kept);
        waited->when.last = waited->when.kept;
        for (uint32_t i = 0u; i < waited->len; i++)
            waited->items[i]->when.last = waited->items[i]->when.kept;
    }
}

/* The rule has looked.  It does so again where a pattern would find something else
 * than it did. */
static void look_has_looked(CettaLook *look) {
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        if (watch->changes.len != 0u && !look->differs)
            look->differs = !watch_stands(watch);
        set_free(&watch->waited);
        changes_cut(&watch->changes, 0u);
        free(watch->changes.items);
        watch->changes = (LookChanges){0};
    }
    if (look->differs && !space_look_told(look))
        look_tell(look);
    look->acted = look->undoable = look->differs = look->differed = false;
}

void space_look_read(CettaLook *look) {
    look->enclosing = cetta_look;
    look->covered = cetta_look_covered;
    if (!look->thread) {
        look->thread = &cetta_look;
        look->began = look_clock();
    }
    look->reads = true;
    cetta_look = look;
    cetta_look_covered = 0u;
    cetta_look_checks += look->checks;
}

void space_look_rest(CettaLook *look) {
    if (!look->reads)
        return;
    if (cetta_look != look) {
        fputs("fatal: CeTTa look left out of order\n", stderr);
        abort();
    }
    cetta_look = look->enclosing;
    cetta_look_covered = look->covered;
    cetta_look_checks -= look->checks;
    look->enclosing = NULL;
    look->reads = false;
    if (__builtin_expect(look->rule != NULL, 0))
        look_has_looked(look);
}

static void look_rests_over(CettaLook *look);

void space_look_end(CettaLook *look) {
    if (__builtin_expect(!look->thread, 1))
        return;
    space_look_rest(look);
    if (__builtin_expect(look->rests != NULL, 0))
        look_rests_over(look);
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        WATCH_PLACE_SECTION(section, watch->place);
        watch_unlink(watch);
    }
    for (SpaceWatch *watch = look->watches, *older; watch; watch = older) {
        older = watch->older;
        set_free(&watch->asked);
        set_free(&watch->passed);
        if (watch->pin && space_lifetime_unpin)
            space_lifetime_unpin(watch->pin);
        free(watch);
    }
    free(look->by_space);
    memset(look, 0, sizeof(*look));
}

bool space_look_each_space(const CettaLook *look, SpaceLookVisit visit,
                           void *context) {
    bool go_on = true;
    for (const SpaceWatch *watch = look->watches; go_on && watch; watch = watch->older) {
        const void *subject = __atomic_load_n(&watch->subject, __ATOMIC_ACQUIRE);
        go_on = !subject || watch->names || visit(context, (Space *)subject);
    }
    return go_on;
}

static void look_file(CettaLook *look, SpaceWatch *watch) {
    if (!look->by_space)
        return;
    uint32_t slot = look_slot(look, watch->hash);
    while (look->by_space[slot])
        slot = (slot + 1u) & (look->slots - 1u);
    look->by_space[slot] = watch;
}

static SpaceWatch *look_find(const CettaLook *look, const void *subject) {
    if (look->by_space) {
        uint32_t slot = look_slot(look, subject_hash(subject));
        for (; look->by_space[slot]; slot = (slot + 1u) & (look->slots - 1u))
            if (__atomic_load_n(&look->by_space[slot]->subject, __ATOMIC_RELAXED) ==
                subject)
                return look->by_space[slot];
        return NULL;
    }
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older)
        if (__atomic_load_n(&watch->subject, __ATOMIC_RELAXED) == subject)
            return watch;
    return NULL;
}

static SpaceWatch *look_watch(CettaLook *look, const void *subject, bool names) {
    SpaceWatch *watch = look_find(look, subject);
    if (watch)
        return watch;
    watch = look_alloc(sizeof(*watch));
    watch->subject = subject;
    watch->hash = subject_hash(subject);
    watch->look = look;
    watch->place = watch_place(subject);
    watch->names = watch->asked.names = watch->waited.names = names;
    /* Each reported lookup must cover the question that was actually
     * asked. Combining many lookups by head would invent a broader one. */
    watch->asked.checks = look->checks;
    watch->pin = !names && !look->rule && space_lifetime_pin
        ? space_lifetime_pin((Space *)subject) : NULL;
    watch->older = look->watches;
    look->watches = watch;
    look->spaces++;
    if (look->spaces > 8u && look->spaces * 2u > look->slots) {
        free(look->by_space);
        look->slots = look->slots ? look->slots * 2u : 32u;
        look->by_space = look_alloc(look->slots * sizeof(*look->by_space));
        for (SpaceWatch *each = look->watches; each; each = each->older)
            look_file(look, each);
    } else {
        look_file(look, watch);
    }
    WATCH_PLACE_SECTION(section, watch->place);
    watch->before = watch->place->last;
    if (watch->before)
        watch->before->next = watch;
    else
        atomic_store_explicit(&watch->place->first, watch, memory_order_relaxed);
    watch->place->last = watch;
    return watch;
}

/* ── Asking ─────────────────────────────────────────────────────────────── */

typedef struct {
    const Question *question; /* NULL: all of the subject, or its definitions */
    bool names, definitions;
} Asked;

static bool set_asks(const QuestionSet *set, const Asked *asked) {
    return set->whole ||
        (asked->definitions ? set->definitions
                            : asked->question && set_has(set, asked->question));
}

static void set_ask(QuestionSet *set, const Asked *asked) {
    if (asked->definitions)
        set->definitions = true;
    else if (asked->question)
        (void)set_add(set, asked->question, NULL);
    else
        set->whole = true;
}

static void claim_ask(CettaClaim *claim, const void *subject, const Asked *asked);

/* Leave ASKED at WATCH; whether it had not been asked there before. */
static bool ask_at(SpaceWatch *watch, const Asked *asked) {
    const CettaLook *look = watch->look;
    /* No pattern reads definitions. */
    if (look->rule && !look->asks && !asked->definitions && !space_look_told(look))
        watch_waits_for(watch, asked->question);
    /* This thread alone changes what its watches ask. */
    if (set_asks(&watch->asked, asked))
        return false;
    {
        WATCH_PLACE_SECTION(section, watch->place);
        set_ask(&watch->asked, asked);
    }
    if (watch->look->claim)
        claim_ask(watch->look->claim, watch->subject, asked);
    return true;
}

/* The next of the looks that are asked what LOOK is. */
static CettaLook *look_around(const CettaLook *look) {
    return look->apart ? NULL : look->enclosing;
}

/* Leave ASKED at SUBJECT in every look that reads now; whether one of them had
 * not asked it before. */
static bool ask_here(const void *subject, const Asked *asked) {
    bool fresh = false;
    for (CettaLook *look = cetta_look; look; look = look_around(look))
        fresh = ask_at(look_watch(look, subject, asked->names), asked) || fresh;
    return fresh;
}

/* The same where a copy answers for SUBJECT, as it was when it was copied: a
 * look that asks what has changed since then is told at once.  A look that
 * began after the copy was made is part of the one that follows. */
static void ask_followed(const Space *subject, const Asked *asked) {
    for (CettaLook *look = cetta_look; look; look = look->enclosing) {
        SpaceWatch *watch = look_find(look, subject);
        if (!watch)
            continue;
        (void)ask_at(watch, asked);
        if (!watch->follows ||
            !atomic_load_explicit(&watch->any_passed, memory_order_relaxed))
            continue;
        WATCH_PLACE_SECTION(section, watch->place);
        if (set_meets(&watch->passed, asked->question, asked->definitions))
            look_tell(watch->look);
    }
}

/* A link made or cut later is told where it is made, so what was asked here
 * once was asked of every space its links reach. */
static void ask_reach(Space *s, const Asked *asked) {
    if (cetta_guard_alone(&s->guard)) {
        /* Nobody else changes a space that is this thread's alone. */
        const Space *of = s;
        while (of->stands_for)
            of = of->stands_for;
        if (of != s)
            ask_followed(of, asked);
    } else if (!ask_here(s, asked)) {
        return;
    }
    if (s->overlay_base)
        ask_reach((Space *)s->overlay_base, asked);
    if (!s->module_own_view)
        for (uint32_t i = 0u; i < s->dep_count; i++)
            ask_reach(s->deps[i], asked);
}

void space_look_count(const CettaLook *look) {
    for (const SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        const void *subject = __atomic_load_n(&watch->subject, __ATOMIC_ACQUIRE);
        const QuestionSet *asked = &watch->asked;
        if (!subject)
            continue;
        if (asked->whole)
            (void)ask_here(subject, &(Asked){.names = watch->names});
        if (asked->definitions)
            (void)ask_here(subject, &(Asked){.definitions = true});
        for (uint32_t i = 0u; !asked->whole && i < asked->len; i++)
            (void)ask_here(subject, &(Asked){.names = watch->names,
                                             .question = asked->items[i]});
    }
    /* What came before they were asked had told LOOK. */
    for (CettaLook *each = cetta_look; each && space_look_told(look);
         each = look_around(each))
        look_tell(each);
}

void space_look_follow(const Space *s) {
    for (CettaLook *look = cetta_look; look; look = look->enclosing) {
        SpaceWatch *watch = look_watch(look, s, false);
        WATCH_PLACE_SECTION(section, watch->place);
        watch->follows = true;
    }
}

void space_look_ask_all(const Space *s) {
    if (cetta_look && s)
        ask_reach((Space *)s, &(Asked){0});
}

static void ask_holding(const Space *s, const Asked *asked) {
    CETTA_LOOK_COVER(cover);
    CETTA_SCOPED_SPACE_OBSERVE(links, s);
    /* Beside equal terms a pattern meets what it does not spell. */
    bool spelled = asked->question && !space_may_have_equational_aliases(s);
    ask_reach((Space *)s, spelled || asked->definitions ? asked : &(Asked){0});
}

static void ask_question(const Space *s, Question *question) {
    question_close(question);
    /* An expression that begins with a variable may yet be a conjunction. */
    const AskNode *root = &question->nodes[0];
    bool plain = root->kind != ASK_ANY &&
        (root->kind != ASK_EXPR || root->known == 0u ||
         question->nodes[1].kind != ASK_ANY);
    ask_holding(s, &(Asked){.question = plain ? question : NULL});
}

void space_look_ask_matches(const Space *s, const Atom *pattern) {
    if (!cetta_look || cetta_look_covered || !s)
        return;
    if (pattern && pattern->kind == ATOM_EXPR && pattern->expr.len > 0u &&
        (atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.comma) ||
         atom_is_symbol_id(pattern->expr.elems[0], g_builtin_syms.pipe)))
        for (CettaExprIndex i = 1u; i < pattern->expr.len; i++)
            space_look_ask_matches(s, pattern->expr.elems[i]);
    Question question;
    question.len = 0u;
    question_describe(&question, pattern);
    ask_question(s, &question);
}

void space_look_ask_columns(const Space *s, const TermUniverse *universe,
                            const AtomId *columns, size_t len) {
    if (!cetta_look || cetta_look_covered || !s)
        return;
    Question question = {.len = 1u,
        .nodes = {{.kind = len != 0u && len <= UINT32_MAX ? ASK_EXPR : ASK_ANY,
                   .arity = (uint32_t)len}}};
    AskNode *root = &question.nodes[0];
    for (; root->kind == ASK_EXPR && root->known < len &&
           question.len < QUESTION_NODES; root->known++)
        question_describe_stored(&question, universe, columns[root->known]);
    root->end = (uint16_t)question.len;
    ask_question(s, &question);
}

void space_look_ask_head(const Space *s, SymbolId head) {
    if (!cetta_look || cetta_look_covered || !s)
        return;
    Question question = {.len = 2u, .nodes = {
        {.kind = ASK_EXPR, .known = 1u, .end = 2u},
        {.kind = head != SYMBOL_ID_NONE ? ASK_SYMBOL : ASK_ANY, .value = head,
         .end = 2u}}};
    ask_question(s, &question);
    if (head == SYMBOL_ID_NONE)
        return;
    question = (Question){.len = 1u, .nodes = {
        {.kind = ASK_SYMBOL, .value = head, .end = 1u}}};
    ask_question(s, &question);
}

void space_look_ask_definitions(const Space *s) {
    if (cetta_look && !cetta_look_covered && s)
        ask_holding(s, &(Asked){.definitions = true});
}

void space_look_ask_name(const void *table, SymbolId id) {
    if (!cetta_look)
        return;
    Question question;
    question_name(&question, id);
    (void)ask_here(table, &(Asked){.names = true,
        .question = id != SYMBOL_ID_NONE ? &question : NULL});
}

/* ── What a look has asked, for those who check it ──────────────────────── */

bool space_look_each_question(const CettaLook *look, SpaceLookQuestion visit, void *context) {
    for (const SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        const void *subject = __atomic_load_n(&watch->subject, __ATOMIC_ACQUIRE);
        const QuestionSet *asked = &watch->asked;
        if (!subject || watch->names)
            continue;
        if (asked->whole && !visit(context, subject, SPACE_LOOK_ALL, NULL))
            return false;
        if (asked->definitions && !visit(context, subject, SPACE_LOOK_DEFINITIONS, NULL))
            return false;
        for (uint32_t i = 0u; !asked->whole && i < asked->len; i++)
            if (!visit(context, subject, SPACE_LOOK_MATCHES, asked->items[i]))
                return false;
    }
    return true;
}

/* Whether the node AT of WIDE may meet all that the node OF of NARROW may meet. */
static bool nodes_within(const Question *narrow, uint32_t of, const Question *wide, uint32_t at) {
    const AskNode *n = &narrow->nodes[of], *w = &wide->nodes[at];
    if (w->kind == ASK_ANY)
        return true;
    if (w->kind != n->kind)
        return w->kind == ASK_VALUE &&
            (n->kind == ASK_INTEGER || n->kind == ASK_STRING || n->kind == ASK_HANDLE);
    if (w->kind != ASK_EXPR)
        return w->kind == ASK_VALUE || w->value == n->value;
    if (w->arity != 0u && w->arity != n->arity)
        return false;
    uint32_t left = of + 1u, right = at + 1u;
    for (uint32_t i = 0u; i < w->known; i++) {
        if (i < n->known) {
            if (!nodes_within(narrow, left, wide, right))
                return false;
            left = narrow->nodes[left].end;
        } else if (wide->nodes[right].kind != ASK_ANY) {
            return false;
        }
        right = wide->nodes[right].end;
    }
    return true;
}

bool space_look_question_within(const void *question, const Atom *pattern) {
    Question wide = {.len = 0u};
    question_describe(&wide, pattern);
    return nodes_within(question, 0u, &wide, 0u);
}

static uint32_t node_print(const Question *q, uint32_t at, FILE *out) {
    const AskNode *node = &q->nodes[at];
    switch ((AskKind)node->kind) {
    case ASK_ANY: fputs("_", out); break;
    case ASK_VALUE: fputs("VALUE", out); break;
    case ASK_SYMBOL: fputs(symbol_bytes(g_symbols, (SymbolId)node->value), out); break;
    case ASK_INTEGER: fprintf(out, "%" PRId64, (int64_t)node->value); break;
    case ASK_STRING: fputs("STRING", out); break;
    case ASK_HANDLE: fputs("HANDLE", out); break;
    case ASK_EXPR:
        fputc('(', out);
        for (uint32_t i = 0u, child = at + 1u; i < node->known; i++) {
            if (i) fputc(' ', out);
            child = node_print(q, child, out);
        }
        if (node->arity == 0u || node->known < node->arity) fputs(" ...", out);
        fputc(')', out);
        break;
    }
    return node->end;
}

void space_look_question_print(const void *question, FILE *out) {
    (void)node_print(question, 0u, out);
}

/* ── What a rule does itself ────────────────────────────────────────────── */

/* The look of the rule whose turn the thread has, or NULL. */
static CettaLook *look_of_rule(void) {
    CettaLook *look = cetta_look;
    while (look && !look->rule)
        look = look->enclosing;
    return look;
}

bool space_look_of_rule(void) {
    return look_of_rule() != NULL;
}

void space_look_question(bool runs) {
    CettaLook *look = look_of_rule();
    if (look)
        look->asks += runs ? 1u : -1u;
}

void space_look_asks_on(const Space *s, const Atom *pattern) {
    const CettaLook *look = look_of_rule();
    if (look && look->acted && !look->asks)
        space_look_ask_matches(s, pattern);
}

void space_look_settle(void) {
    CettaLook *look = look_of_rule();
    if (look && !look->asks)
        look->settles = true;
}

void space_look_settled(bool stands) {
    CettaLook *look = look_of_rule();
    if (!look || look->asks)
        return;
    look->settles = false;
    if (look->undoable && !stands)
        look_undo(look);
    look->undoable = false;
}

/* A question of the rule brings DELTA copies of the atom ID to S, or takes them
 * away.  S is a space, or the copy of one that the rule's step has.  What happens in
 * a copy of that one is said where the transaction around it ends. */
static void questions_change(const Space *s, AtomId id, int64_t delta) {
    const Space *of = s->stands_for ? s->stands_for : s;
    CettaLook *look = look_of_rule();
    if (!look || !look->asks || of->stands_for || space_look_told(look))
        return;
    if (!look->undoable)
        look_keep(look);
    SpaceWatch *watch = look_find(look, of);
    if (!watch)
        return;
    Question what;
    const Told told = told_of(s, id, delta, &what);
    if (!set_concerned(&watch->waited, &told))
        return;
    if (told.what && !told.begins)
        watch_changed(watch, id, delta, &what);
    else
        look->differs = true;
}

/* ── Claims ─────────────────────────────────────────────────────────────── */

/* A sleep and a wake cost this much, in nanoseconds: less than that is lost
 * sooner than waited for. */
static const uint64_t CLAIM_WORTH = UINT64_C(50000);
/* The shortest time a claim lasts: a thread that is waked has to run, and one
 * that has acted outside is to end what it does there, as far as somebody who
 * sits before the program would wait. */
static const uint64_t CLAIM_LASTS = UINT64_C(1000000);
static const uint64_t CLAIM_LASTS_ACTING = UINT64_C(1000000000);

/* What a claim is on, at one space or table of names.  What it takes it also asks and
 * changes, and what it keeps of that nobody else takes. */
typedef struct {
    const void *subject;
    bool names;                 /* space_look_ask_name */
    QuestionSet asked, changed, taken, kept;
} ClaimItem;

/* LOOK, a rule's, has found something that CLAIM keeps. */
typedef struct LookRest {
    CettaLook *look;
    struct LookRest *older;     /* of the look */
    CettaClaim *claim;          /* NULL: it is told */
    struct LookRest *next, *before; /* of the claim */
} LookRest;

static void set_storage_census(const QuestionSet *set, CettaStorageCensus *census) {
    cetta_storage_array(census, set->items, set->cap, sizeof(*set->items), 0u);
    cetta_storage_array(census, set->places, 2u * (size_t)set->cap, sizeof(*set->places), 0u);
    for (uint32_t i = 0u; i < set->len; i++)
        cetta_storage_object(census, set->items[i], question_size(set->items[i]), CETTA_STORAGE_BLOCK);
}

void space_look_storage_census(const CettaLook *look, CettaStorageCensus *census) {
    cetta_storage_array(census, look->by_space, look->slots, sizeof(*look->by_space), 0u);
    for (const LookRest *rest = look->rests; rest; rest = rest->older)
        cetta_storage_object(census, rest, sizeof(*rest), CETTA_STORAGE_BLOCK);
    for (const SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        if (!cetta_storage_object(census, watch, sizeof(*watch), CETTA_STORAGE_BLOCK)) continue;
        WATCH_PLACE_SECTION(section, watch->place);
        set_storage_census(&watch->asked, census);
        set_storage_census(&watch->waited, census);
        set_storage_census(&watch->passed, census);
        const LookChanges *changes = &watch->changes;
        cetta_storage_array(census, changes->items, changes->cap, sizeof(*changes->items), 0u);
        for (uint32_t i = 0u; i < changes->len; i++) {
            const Question *q = changes->items[i].what;
            if (q) cetta_storage_object(census, q, question_size(q), CETTA_STORAGE_BLOCK);
        }
    }
}

struct CettaClaim {
    CettaClaim *next, *before;  /* in the line, as they came */
    ClaimItem *items;           /* by the address of the subject */
    uint32_t len, cap;
    const void *thread;
    uint64_t lost;              /* the time its tries have cost in vain */
    uint64_t granted;           /* since when it is its turn, or 0 */
    const CettaClaim *turn;     /* whose it waits for */
    bool firmly;                /* ... since that one keeps what this takes */
    _Atomic uint32_t rung;
    bool stands;                /* in the line */
    bool waits;
    bool acts;                  /* its turn is one to act outside */
    bool aside;
    bool lacks;                 /* another keeps some of what it takes */
    bool settled;               /* its turn has come for all it is on */
    LookRest *rests, *rests_last; /* the rules that rest because of what it keeps: who has
                                 * found it first is told first */
};

static struct {
    CettaLeafLock lock;
    CettaClaim *first, *last;
    _Atomic uint32_t len;       /* asked for without the lock, too */
} g_claims;

#define CLAIMS_SECTION(name) \
    CETTA_SCOPED_LEAF(name, &g_claims.lock, CETTA_LEAF_RANK_CLAIM)

bool eval_native_interrupted(void) __attribute__((weak));

bool space_claimed(const void *subject) {
    return atomic_load_explicit(&watch_place(subject)->claims, memory_order_acquire) != 0u;
}

bool space_claims_any(void) {
    return CETTA_COORDINATION_ACTIVE() &&
        atomic_load_explicit(&g_claims.len, memory_order_acquire) != 0u;
}

/* Everything from here to space_claim_again needs the lock. */

static void claims_count(const void *subject, uint32_t change) {
    atomic_fetch_add_explicit(&watch_place(subject)->claims, change, memory_order_acq_rel);
}

static void rest_link(LookRest *rest, CettaClaim *claim) {
    rest->claim = claim;
    rest->next = NULL;
    rest->before = claim->rests_last;
    *(rest->before ? &rest->before->next : &claim->rests) = rest;
    claim->rests_last = rest;
}

static void rest_unlink(LookRest *rest) {
    if (!rest->claim)
        return;
    *(rest->before ? &rest->before->next : &rest->claim->rests) = rest->next;
    *(rest->next ? &rest->next->before : &rest->claim->rests_last) = rest->before;
    rest->claim = NULL;
}

/* LOOK is told once CLAIM keeps nothing any more. */
static void look_rests_on(CettaLook *look, CettaClaim *claim) {
    bool known = space_look_told(look);
    for (const LookRest *rest = look->rests; rest && !known; rest = rest->older)
        known = rest->claim == claim;
    if (known)
        return;
    LookRest *rest = look_alloc(sizeof(*rest));
    *rest = (LookRest){.look = look, .older = look->rests};
    look->rests = rest;
    rest_link(rest, claim);
}

static uint32_t claim_place(const CettaClaim *claim, const void *subject) {
    uint32_t low = 0u, high = claim->len;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if ((uintptr_t)claim->items[middle].subject < (uintptr_t)subject)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static ClaimItem *claim_find(const CettaClaim *claim, const void *subject) {
    uint32_t at = claim_place(claim, subject);
    return at < claim->len && claim->items[at].subject == subject ? &claim->items[at] : NULL;
}

static ClaimItem *claim_item(CettaClaim *claim, const void *subject, bool names) {
    ClaimItem *item = claim_find(claim, subject);
    if (item)
        return item;
    if (claim->len == claim->cap) {
        claim->cap = claim->cap ? claim->cap * 2u : 4u;
        ClaimItem *items = look_alloc(claim->cap * sizeof(*items));
        if (claim->len)
            memcpy(items, claim->items, claim->len * sizeof(*items));
        free(claim->items);
        claim->items = items;
    }
    uint32_t at = claim_place(claim, subject);
    memmove(&claim->items[at + 1u], &claim->items[at],
            (claim->len - at) * sizeof(*claim->items));
    claim->len++;
    claim->items[at] = (ClaimItem){.subject = subject, .names = names,
        .asked.names = names, .changed.names = names, .taken.names = names,
        .kept.names = names};
    if (claim->stands)
        claims_count(subject, 1u);
    return &claim->items[at];
}

/* CLAIM is on nothing any more but what it keeps. */
static void claim_clear(CettaClaim *claim) {
    uint32_t len = 0u;
    for (uint32_t i = 0u; i < claim->len; i++) {
        ClaimItem *item = &claim->items[i];
        set_free(&item->asked);
        set_free(&item->changed);
        set_free(&item->taken);
        if (set_any(&item->kept))
            claim->items[len++] = *item;
        else if (claim->stands)
            claims_count(item->subject, UINT32_MAX);
    }
    claim->len = len;
}

static void set_join(QuestionSet *set, const QuestionSet *more) {
    set->whole = set->whole || more->whole;
    set->definitions = set->definitions || more->definitions;
    for (uint32_t i = 0u; i < more->len; i++)
        if (!set_has(set, more->items[i]))
            (void)set_add(set, more->items[i], NULL);
}

static void claim_join(CettaClaim *claim, const CettaLook *look) {
    for (const SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        const void *subject = __atomic_load_n(&watch->subject, __ATOMIC_ACQUIRE);
        if (subject)
            set_join(&claim_item(claim, subject, watch->names)->asked, &watch->asked);
    }
    claim->settled = false;
}

static bool sets_meet(const QuestionSet *a, const QuestionSet *b) {
    bool meet = (a->whole && set_any(b)) || (b->whole && set_any(a)) ||
        (a->definitions && b->definitions);
    if (a->names && a->len > b->len)
        return meet || sets_meet(b, a);
    for (uint32_t i = 0u; !meet && i < a->len; i++) {
        meet = a->names && set_find(b, a->items[i]);
        for (uint32_t j = 0u; !meet && !a->names && j < b->len; j++)
            meet = nodes_meet(a->items[i], 0u, b->items[j], 0u);
    }
    return meet;
}

/* Whether CLAIM and OTHER can both have their turn, or one of them has to come
 * first, since it asks what the other changes, or since CLAIM would take what OTHER
 * keeps: the same atom, or, by setting it, a name that OTHER has asked and sets. */
typedef enum { CLAIMS_GO_ALONG, CLAIMS_MEET, CLAIMS_TAKE_WHAT_IS_KEPT } ClaimMeeting;

static ClaimMeeting claims_meet(const CettaClaim *claim, const CettaClaim *other) {
    ClaimMeeting meeting = CLAIMS_GO_ALONG;
    for (uint32_t i = 0u; i < claim->len && meeting != CLAIMS_TAKE_WHAT_IS_KEPT; i++) {
        const ClaimItem *mine = &claim->items[i], *item = claim_find(other, mine->subject);
        if (!item)
            continue;
        if (sets_meet(mine->names ? &mine->changed : &mine->taken, &item->kept))
            meeting = CLAIMS_TAKE_WHAT_IS_KEPT;
        else if (sets_meet(&mine->asked, &item->changed) ||
                 sets_meet(&mine->changed, &item->asked))
            meeting = CLAIMS_MEET;
    }
    return meeting;
}

/* CLAIM keeps from now on what it takes at ITEM as QUESTION, or everything for NULL,
 * unless another does. */
static void claim_keep(CettaClaim *claim, ClaimItem *item, Question *question) {
    const Asked asked = {.names = item->names, .question = question};
    if (set_asks(&item->kept, &asked))
        return;
    const QuestionSet taken = {.whole = !question, .names = item->names,
                               .len = question != NULL, .items = &question};
    bool lacks = false;
    for (const CettaClaim *other = g_claims.first; other && !lacks; other = other->next) {
        const ClaimItem *its = other != claim ? claim_find(other, item->subject) : NULL;
        lacks = its && sets_meet(&taken, &its->kept);
    }
    if (!lacks)
        set_ask(&item->kept, &asked);
    else if (claim->settled)
        claim->settled = false;
    claim->lacks = claim->lacks || lacks;
}

/* The same of all that it takes, if its step has acted and goes on. */
static void claim_keeps(CettaClaim *claim) {
    claim->lacks = false;
    for (uint32_t i = 0u; claim->acts && !claim->aside && i < claim->len; i++) {
        ClaimItem *item = &claim->items[i];
        if (item->taken.whole)
            claim_keep(claim, item, NULL);
        for (uint32_t k = 0u; !item->taken.whole && k < item->taken.len; k++)
            claim_keep(claim, item, item->taken.items[k]);
    }
}

/* CLAIM keeps nothing any more.  What it kept another keeps now that has taken it, too,
 * the first in the line, or, unless TO is NULL, that one. */
static void claim_lets_go(CettaClaim *claim, CettaClaim *to) {
    for (uint32_t i = 0u; i < claim->len; i++) {
        ClaimItem *item = &claim->items[i];
        if (to && set_any(&item->kept))
            set_join(&claim_item(to, item->subject, item->names)->kept, &item->kept);
        set_free(&item->kept);
    }
    for (CettaClaim *other = g_claims.first; other && !to; other = other->next)
        if (other->lacks && other != claim)
            claim_keeps(other);
    for (LookRest *rest; (rest = claim->rests);) {
        rest_unlink(rest);
        if (to)
            rest_link(rest, to);
        else
            look_tell(rest->look);
    }
}

/* Until when CLAIM, whose turn it is, is waited for by one that so meets it. */
static uint64_t claim_over(const CettaClaim *claim, ClaimMeeting meeting) {
    if (meeting == CLAIMS_TAKE_WHAT_IS_KEPT)
        return UINT64_MAX;
    uint64_t least = claim->acts ? CLAIM_LASTS_ACTING : CLAIM_LASTS;
    uint64_t lasts = claim->lost * 2u;
    return claim->granted + (lasts > least ? lasts : least);
}

/* Whether the thread of CLAIM waits, over others perhaps, for THREAD, and in *GOES_ON
 * whether one of those would go on were it a circle: whoever waits, but not for
 * what another keeps. */
static bool claim_waits_for(const CettaClaim *claim, const void *thread,
                            bool *goes_on) {
    const void *at = claim->thread;
    *goes_on = false;
    /* There can be a circle beside THREAD, until one of it has looked again. */
    for (uint32_t left = g_claims.len; at != thread && left; left--) {
        const CettaClaim *each = g_claims.first;
        while (each && !(each->thread == at && each->turn))
            each = each->next;
        if (!each)
            return false;
        *goes_on = *goes_on || !each->firmly;
        at = each->turn->thread;
    }
    return at == thread;
}

/* What stands in the way of a claim: one that keeps what it takes, FIRMLY, or else the
 * first that it has to wait for, and until when.  CIRCLE: one stands there that it does
 * not wait for, since that one waits for it. */
typedef struct {
    CettaClaim *claim;
    uint64_t over;
    bool firmly, circle;
} ClaimWay;

/* In the way of CLAIM is whoever was in the line before it, and whose turn it is, unless
 * that one waits for what CLAIM keeps.  A thread whose turn it is for one claim waits for
 * nobody that is still in line.  ACTING: only those that act outside are in its way. */
static ClaimWay claim_way(const CettaClaim *claim, bool acting) {
    ClaimWay way = {0};
    uint64_t now = look_clock();
    bool served = false, before = true;
    for (const CettaClaim *other = g_claims.first; other && !served; other = other->next)
        served = other->thread == claim->thread && other->granted;
    for (CettaClaim *other = g_claims.first; other && !way.firmly; other = other->next) {
        before = before && other != claim;
        if (other->thread == claim->thread || (acting && !other->acts) ||
            !(other->granted || (other->waits && before && !served)))
            continue;
        ClaimMeeting meeting = claims_meet(claim, other);
        uint64_t over = other->granted ? claim_over(other, meeting) : UINT64_MAX;
        if (meeting == CLAIMS_GO_ALONG || over <= now)
            continue;
        bool firmly = meeting == CLAIMS_TAKE_WHAT_IS_KEPT, goes_on;
        if (!firmly && claims_meet(other, claim) == CLAIMS_TAKE_WHAT_IS_KEPT)
            continue;
        if (claim_waits_for(other, claim->thread, &goes_on) && !(firmly && goes_on)) {
            way.circle = true;
            continue;
        }
        if (firmly || !way.claim) {
            way.claim = other;
            way.over = over;
            way.firmly = firmly;
        }
    }
    return way;
}

/* Nobody tells LOOK of a claim any more, or is still about to. */
static void look_rests_over(CettaLook *look) {
    CLAIMS_SECTION(section);
    for (LookRest *rest = look->rests, *older; rest; rest = older) {
        older = rest->older;
        rest_unlink(rest);
        free(rest);
    }
}

/* CLAIM leaves the line, and who waits for it looks again. */
static void claim_leaves(CettaClaim *claim) {
    claim_lets_go(claim, NULL);
    claim_clear(claim);
    if (claim->stands) {
        *(claim->before ? &claim->before->next : &g_claims.first) = claim->next;
        *(claim->next ? &claim->next->before : &g_claims.last) = claim->before;
        g_claims.len--;
    }
    for (CettaClaim *each = g_claims.first; each; each = each->next)
        if (each->turn == claim) {
            each->turn = NULL;
            cetta_outside_ring(&each->rung);
        }
}

static CettaClaim *claim_of(CettaClaim **claim) {
    if (!*claim) {
        *claim = look_alloc(sizeof(**claim));
        (*claim)->thread = &cetta_look;
    }
    return *claim;
}

static void claim_ask(CettaClaim *claim, const void *subject, const Asked *asked) {
    /* Its own thread alone changes what a claim is on. */
    const ClaimItem *item = claim_find(claim, subject);
    if (item && set_asks(&item->asked, asked))
        return;
    CLAIMS_SECTION(section);
    set_ask(&claim_item(claim, subject, asked->names)->asked, asked);
    claim->settled = false;
}

bool space_claim_again(CettaClaim **claim, CettaLook *look, bool acted) {
    if (!CETTA_COORDINATION_ACTIVE() || !look->began)
        return false;
    CettaClaim *mine = claim_of(claim);
    uint64_t lost = mine->lost + (look_clock() - look->began);
    look->began = 0u;
    if (!mine->stands && lost < CLAIM_WORTH) {
        /* Nobody else sees it yet. */
        mine->lost = lost;
        return false;
    }
    CLAIMS_SECTION(section);
    mine->lost = lost;
    if (!acted)
        claim_lets_go(mine, NULL);
    /* What it keeps it keeps at every moment. */
    claim_clear(mine);
    claim_join(mine, look);
    mine->granted = mine->granted ? look_clock() : 0u;
    mine->acts = mine->acts && acted;
    return true;
}

void space_claim_look(CettaClaim **claim, CettaLook *look) {
    CettaClaim *mine = claim_of(claim);
    if (look->claim == mine)
        return;
    look->claim = mine;
    CLAIMS_SECTION(section);
    claim_join(mine, look);
}

/* Whether an atom that Q describes may define something. */
static bool question_defines(const Question *q) {
    const AskNode *node = &q->nodes[0];
    return node->kind == ASK_ANY ||
        (node->kind == ASK_EXPR &&
         (node->arity == 0u || node->known == 0u || q->nodes[1].kind != ASK_SYMBOL ||
          space_theory_classify_head_arity((SymbolId)q->nodes[1].value, node->arity) !=
              SPACE_THEORY_ATOM_DATA));
}

bool space_look_question_defines(const void *question) {
    const Question *q = question;
    return q->nodes[0].kind == ASK_EXPR && q->nodes[0].known != 0u &&
        q->nodes[1].kind == ASK_SYMBOL && question_defines(q);
}

static void claim_change_at(CettaClaim **claim, const void *subject, bool names,
                            Question *changed, bool takes) {
    question_close(changed);
    CettaClaim *mine = claim_of(claim);
    bool any = changed->nodes[0].kind == ASK_ANY;
    const Asked asked = {.names = names, .question = any ? NULL : changed};
    if (takes)
        claim_ask(mine, subject, &asked);
    ClaimItem *item = claim_find(mine, subject);
    bool defines = !names && question_defines(changed);
    if (item && set_asks(&item->changed, &asked) &&
        (item->changed.definitions || !defines) &&
        (!takes || set_asks(&item->taken, &asked)))
        return;
    CLAIMS_SECTION(section);
    item = claim_item(mine, subject, names);
    if (!set_asks(&item->changed, &asked))
        set_ask(&item->changed, &asked);
    if (takes && !set_asks(&item->taken, &asked))
        set_ask(&item->taken, &asked);
    if (takes && mine->acts && !mine->aside)
        claim_keep(mine, item, any ? NULL : changed);
    item->changed.definitions = item->changed.definitions || defines;
    mine->settled = false;
}

static void claim_change(CettaClaim **claim, const Space *s, Question *changed,
                         bool takes) {
    while (s->stands_for)
        s = s->stands_for;
    claim_change_at(claim, s, false, changed, takes);
}

void space_claim_change_name(CettaClaim **claim, const void *table, SymbolId id) {
    Question name;
    question_name(&name, id);
    const ClaimItem *item = claim_find(claim_of(claim), table);
    claim_change_at(claim, table, true, &name, item &&
        set_asks(&item->asked, &(Asked){.question = id != SYMBOL_ID_NONE ? &name : NULL}));
}

void space_claim_change(CettaClaim **claim, const Space *s, const Atom *atom,
                        bool takes) {
    Question changed = {.len = 0u};
    question_describe(&changed, atom);
    claim_change(claim, s, &changed, takes);
}

void space_claim_change_stored(CettaClaim **claim, const Space *s,
                               const TermUniverse *u, AtomId id, bool takes) {
    Question changed = {.len = 0u};
    question_describe_stored(&changed, u, id);
    claim_change(claim, s, &changed, takes);
}

bool space_claim_settled(const CettaClaim *claim) {
    return claim->settled && look_clock() < claim_over(claim, CLAIMS_MEET);
}

CettaMatchStands space_claim_match(const CettaClaim *claim, bool waited, CettaLook *rule) {
    if (!claim || !CETTA_COORDINATION_ACTIVE())
        return CETTA_MATCH_FREE;
    CLAIMS_SECTION(section);
    waited = waited || claim->acts || space_claim_settled(claim);
    ClaimWay way = claim_way(claim, waited);
    if (way.firmly && rule)
        look_rests_on(rule, way.claim);
    return way.firmly ? CETTA_MATCH_KEPT
        : way.claim || (way.circle && !waited) ? CETTA_MATCH_CLAIMED : CETTA_MATCH_FREE;
}

bool space_claim_waits(const CettaClaim *claim, bool waited) {
    return space_claim_match(claim, waited, NULL) != CETTA_MATCH_FREE;
}

typedef enum {
    CLAIM_WAITS,
    CLAIM_ACTS,                 /* for a turn to act outside */
    CLAIM_STAYS,                /* whatever the look is told */
    CLAIM_RESTS,                /* until another keeps what it is on, too */
} ClaimWait;

static bool claim_wait(CettaClaim *claim, CettaLook *look, ClaimWait how) {
    const bool heeds = look && how != CLAIM_STAYS, acts = how == CLAIM_ACTS;
    bool told = heeds && space_look_told(look);
    if (!claim || cetta_guard_any_held() || !CETTA_COORDINATION_ACTIVE() ||
        (space_claim_settled(claim) && (claim->acts || !acts)))
        return !told;
    uint64_t since = look_clock(), now;
    for (;;) {
        bool stop = !told && eval_native_interrupted && eval_native_interrupted();
        bool kept = false;
        ClaimWay way = {0};
        uint32_t rung;
        {
            CLAIMS_SECTION(section);
            if (!claim->stands) {
                claim->stands = true;
                claim->before = g_claims.last;
                *(g_claims.last ? &g_claims.last->next : &g_claims.first) = claim;
                g_claims.last = claim;
                g_claims.len++;
                for (uint32_t i = 0u; i < claim->len; i++)
                    claims_count(claim->items[i].subject, 1u);
            }
            told = heeds && space_look_told(look);
            if (!told && !stop)
                way = claim_way(claim, claim->acts);
            kept = how == CLAIM_RESTS && way.firmly;
            claim->turn = kept ? NULL : way.claim;
            claim->firmly = way.firmly;
            claim->waits = claim->turn != NULL;
            rung = atomic_load_explicit(&claim->rung, memory_order_relaxed);
            bool goes_on = !claim->waits && !told && !stop && !kept;
            claim->settled = goes_on && !way.circle;
            now = look_clock();
            /* One that acts has no new turn for what it asks later: only the time
             * that it stood in line does not count. */
            if (goes_on) {
                claim->granted = claim->acts ? claim->granted + (now - since) : now;
                claim->acts = claim->acts || acts;
                claim_keeps(claim);
            }
        }
        if (!claim->waits) {
            if (look)
                look->began += now - since;
            return !told && !stop;
        }
        /* It can take long, and a rule whose questions wait steps aside. */
        if (way.firmly)
            waiting_turn_aside();
        /* Now and then it looks whether it is to stop. */
        uint64_t left = way.over > now ? (way.over - now) / UINT64_C(1000000) + 1u : 1u;
        cetta_outside_sleep(&claim->rung, rung, left < 10u ? (int)left : 10);
    }
}

bool space_claim_wait(CettaClaim *claim, CettaLook *look) {
    return claim_wait(claim, look, CLAIM_WAITS);
}

bool space_claim_act(CettaClaim *claim, CettaLook *look) {
    return claim_wait(claim, look, CLAIM_ACTS);
}

bool space_claim_name(CettaClaim **claim, const void *table, SymbolId id, bool keeps) {
    Question name;
    question_name(&name, id);
    claim_change_at(claim, table, true, &name, true);
    return claim_wait(*claim, cetta_look, CLAIM_STAYS) &&
        (!keeps || claim_wait(*claim, NULL, CLAIM_ACTS));
}

CettaSearchWait space_claim_search(CettaClaim *claim, CettaLook *look, bool rests) {
    if (claim_wait(claim, look, rests ? CLAIM_RESTS
                   : look && look->goes_on ? CLAIM_STAYS : CLAIM_WAITS))
        return CETTA_SEARCH_GOES_ON;
    return eval_native_interrupted && eval_native_interrupted() ? CETTA_SEARCH_STOPS
                                                                : CETTA_SEARCH_ENDS;
}

void space_claim_aside(CettaClaim *claim, bool aside) {
    if (!claim)
        return;
    CLAIMS_SECTION(section);
    claim->aside = aside;
    if (aside) {
        claim_lets_go(claim, NULL);
    } else {
        claim->thread = &cetta_look;
        claim_keeps(claim);
    }
}

void space_claim_take_over(CettaClaim **to, CettaClaim **from) {
    CettaClaim *gone = *from, *mine = *to;
    if (!gone)
        return;
    if (!mine || !mine->stands) {
        /* Nobody else has seen MINE. */
        *to = gone;
        *from = mine;
        return;
    }
    *from = NULL;
    {
        CLAIMS_SECTION(section);
        for (uint32_t i = 0u; i < gone->len; i++) {
            const ClaimItem *more = &gone->items[i];
            ClaimItem *item = claim_item(mine, more->subject, more->names);
            set_join(&item->asked, &more->asked);
            set_join(&item->changed, &more->changed);
            set_join(&item->taken, &more->taken);
        }
        if (gone->acts) {
            mine->acts = true;
            mine->granted = gone->granted;
            claim_lets_go(gone, mine);
        }
        claim_keeps(mine);
        mine->settled = false;
        claim_leaves(gone);
    }
    free(gone->items);
    free(gone);
}

void space_claim_end(CettaClaim **claim) {
    CettaClaim *mine = *claim;
    if (!mine)
        return;
    *claim = NULL;
    {
        CLAIMS_SECTION(section);
        claim_leaves(mine);
    }
    free(mine->items);
    free(mine);
}

/* TURN changes what SECTION holds: S and INTO, or the world for neither. */
static bool claim_pass(CettaClaim *turn, CettaGuardSection *section, Space *s, Space *into) {
    bool goes_on = true;
    for (bool waited = false; goes_on && space_claim_waits(turn, waited); waited = true) {
        cetta_guard_section_close(section);
        goes_on = space_claim_wait(turn, NULL);
        if (s)
            space_guard_section_open2(section, s, CETTA_GUARD_WRITE, into, CETTA_GUARD_WRITE);
        else
            cetta_world_section_open(section);
    }
    space_claim_end(&turn);
    return goes_on;
}

bool space_claim_pass(CettaGuardSection *section, Space *s, Space *into,
                      const Atom *atom, bool takes) {
    if (s->stands_for || !cetta_guard_section_alone(section))
        return true;
    CettaClaim *turn = NULL;
    space_claim_change(&turn, s, atom, takes);
    if (into)
        space_claim_change(&turn, into, atom, takes);
    return claim_pass(turn, section, s, into);
}

bool space_claim_pass_name(CettaGuardSection *section, const void *table, SymbolId id) {
    if (!space_claimed(table) || !cetta_guard_section_alone(section))
        return true;
    CettaClaim *turn = NULL;
    space_claim_change_name(&turn, table, id);
    return claim_pass(turn, section, NULL, NULL);
}
