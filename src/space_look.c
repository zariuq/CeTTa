#include "space_look.h"

#include "match.h"
#include "shared_transition.h"
#include "space.h"
#include "space_alias.h"
#include "term_equality.h"
#include "waiting_rules.h"

#include <stdlib.h>
#include <string.h>

_Thread_local CettaLook *cetta_look;
_Thread_local uint32_t cetta_look_covered;

/* ── Questions ──────────────────────────────────────────────────────────────
 *
 * A pattern, or an atom that comes or goes, as a writer compares the two: its
 * nodes in prefix order.  Whatever is not described may be anything, so a
 * question may be told too much and never too little. */

enum {
    QUESTION_NODES = 48u,  /* described of one pattern */
    SET_QUESTIONS = 64u,   /* kept apart in a set, then by head alone, and
                              then as everything */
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

typedef struct {
    uint64_t key;
    uint32_t len;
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
 * its definitions, or everything. */
typedef struct {
    bool whole, definitions;
    uint32_t len, cap;
    Question **items;
} QuestionSet;

static void set_free(QuestionSet *set) {
    for (uint32_t i = 0u; i < set->len; i++)
        free(set->items[i]);
    free(set->items);
    *set = (QuestionSet){0};
}

static bool set_has(const QuestionSet *set, const Question *question) {
    bool has = set->whole;
    for (uint32_t i = 0u; !has && i < set->len; i++)
        has = question_same(set->items[i], question);
    return has;
}

/* The questions of SET, by what an atom begins with alone, once each. */
static void set_keep_heads(QuestionSet *set) {
    uint32_t kept = 0u;
    for (uint32_t i = 0u; i < set->len; i++) {
        Question *q = set->items[i];
        question_keep_head(q);
        bool again = false;
        for (uint32_t k = 0u; !again && k < kept; k++)
            again = question_same(set->items[k], q);
        if (again)
            free(q);
        else
            set->items[kept++] = q;
    }
    set->len = kept;
}

static void set_add(QuestionSet *set, const Question *question) {
    /* A question that is kept has room for no more nodes than it has. */
    size_t size = offsetof(Question, nodes) + question->len * sizeof(AskNode);
    if (set->len == SET_QUESTIONS) {
        set_keep_heads(set);
        Question head;
        memcpy(&head, question, size);
        question_keep_head(&head);
        if (set_has(set, &head))
            return;
        if (set->len > SET_QUESTIONS / 2u) {
            set->whole = true;
            return;
        }
    }
    if (set->len == set->cap) {
        uint32_t cap = set->cap ? set->cap * 2u : 4u;
        Question **grown = realloc(set->items, cap * sizeof(*grown));
        if (!grown) {
            set->whole = true;
            return;
        }
        set->items = grown;
        set->cap = cap;
    }
    Question *kept = malloc(size);
    if (!kept) {
        set->whole = true;
        return;
    }
    memcpy(kept, question, size);
    set->items[set->len++] = kept;
}

/* ── Watches ────────────────────────────────────────────────────────────────
 *
 * One look at one space, or at one table of names, kept where its writers
 * find it: in one of a fixed number of places, chosen by its address.
 * A place outlives every space, so a look can take its watch away whatever
 * became of the space, holding nothing. */

typedef struct SpaceWatch SpaceWatch;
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
        set_add(passed, told->what);
    atomic_store_explicit(&watch->any_passed, true, memory_order_relaxed);
}

static SpaceWatch *place_first(const WatchPlace *place) {
    return atomic_load_explicit(&place->first, memory_order_relaxed);
}

/* Whether WATCH is at SUBJECT, and its look has yet to be told of a change that
 * is not its own.  A rule may be ready again through its own firing. */
static bool watch_waits(const SpaceWatch *watch, const void *subject) {
    const CettaLook *look = watch->look;
    return watch->subject == subject &&
        (look->thread != &cetta_look || !(look->reads || look->apart) || look->rule) &&
        !atomic_load_explicit(&look->told, memory_order_relaxed);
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
        if (!watch_waits(watch, s))
            continue;
        if (set_concerned(&watch->asked, told))
            look_tell(watch->look);
        else if (watch->follows)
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
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next) {
        if (!watch_waits(watch, table))
            continue;
        const QuestionSet *asked = &watch->asked;
        bool concerns = asked->whole || id == SYMBOL_ID_NONE;
        for (uint32_t i = 0u; !concerns && i < asked->len; i++)
            concerns = asked->items[i]->nodes[0].kind != ASK_SYMBOL ||
                asked->items[i]->nodes[0].value == id;
        if (concerns)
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

void space_look_tell(Space *s, AtomId id, int64_t delta) {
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
    if (__builtin_expect(s && s->rules, 0))
        space_waiting_told(s, id, delta);
    if (__builtin_expect(delta < 0 && space_copies_counted(), 0) && s &&
        id != CETTA_ATOM_ID_NONE)
        space_copies_left(s, id, (uint64_t)-delta);
    if (!s || !space_look_watched(s))
        return;
    Told told = {.begins = delta == 0};
    Question what;
    if (id != CETTA_ATOM_ID_NONE && s->native.universe) {
        what.len = 0u;
        question_describe_stored(&what, s->native.universe, id);
        question_close(&what);
        told.what = &what;
    }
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
        if (watch->subject != s)
            continue;
        if (watch->look->rule)
            look_tell(watch->look);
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
    look->enclosing = NULL;
    look->reads = false;
}

void space_look_end(CettaLook *look) {
    if (__builtin_expect(!look->thread, 1))
        return;
    space_look_rest(look);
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
    watch->names = names;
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
        set_add(set, asked->question);
    else
        set->whole = true;
}

static void claim_ask(CettaClaim *claim, const Space *s, const Asked *asked);

/* Leave ASKED at WATCH; whether it had not been asked there before. */
static bool ask_at(SpaceWatch *watch, const Asked *asked) {
    /* This thread alone changes what its watches ask. */
    if (set_asks(&watch->asked, asked))
        return false;
    {
        WATCH_PLACE_SECTION(section, watch->place);
        set_ask(&watch->asked, asked);
    }
    if (watch->look->claim && !watch->names)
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
        if (!watch || !watch->follows)
            continue;
        (void)ask_at(watch, asked);
        if (!atomic_load_explicit(&watch->any_passed, memory_order_relaxed))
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
    Question question = {.len = 1u,
        .nodes = {{.kind = ASK_SYMBOL, .value = id, .end = 1u}}};
    question_close(&question);
    (void)ask_here(table, &(Asked){.names = true,
        .question = id != SYMBOL_ID_NONE ? &question : NULL});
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

/* What a claim is on, at one space.  What it takes it also asks and changes. */
typedef struct {
    const Space *space;
    QuestionSet asked, changed, taken;
} ClaimItem;

struct CettaClaim {
    CettaClaim *next, *before;  /* in the line, as they came */
    ClaimItem *items;           /* by the address of the space */
    uint32_t len, cap;
    const void *thread;
    uint64_t lost;              /* the time its tries have cost in vain */
    uint64_t granted;           /* since when it is its turn, or 0 */
    const CettaClaim *turn;     /* whose it waits for */
    bool firmly;                /* ... since that one keeps what this takes */
    _Atomic uint32_t rung;
    bool stands;                /* in the line */
    bool waits;
    bool acts;
    bool aside;
    bool settled;               /* its turn has come for all it is on */
};

static struct {
    CettaLeafLock lock;
    CettaClaim *first, *last;
    uint32_t len;
} g_claims;

#define CLAIMS_SECTION(name) \
    CETTA_SCOPED_LEAF(name, &g_claims.lock, CETTA_LEAF_RANK_CLAIM)

bool eval_native_interrupted(void) __attribute__((weak));

bool space_claimed(const Space *s) {
    return atomic_load_explicit(&watch_place(s)->claims, memory_order_acquire) != 0u;
}

bool space_claims_any(void) {
    return CETTA_COORDINATION_ACTIVE() && __atomic_load_n(&g_claims.first, __ATOMIC_ACQUIRE);
}

/* Everything from here to space_claim_again needs the lock. */

static void claim_counts(const CettaClaim *claim, uint32_t from, uint32_t change) {
    for (uint32_t i = from; claim->stands && i < claim->len; i++)
        atomic_fetch_add_explicit(&watch_place(claim->items[i].space)->claims, change,
                                  memory_order_acq_rel);
}

static uint32_t claim_place(const CettaClaim *claim, const Space *s) {
    uint32_t low = 0u, high = claim->len;
    while (low < high) {
        uint32_t middle = low + (high - low) / 2u;
        if ((uintptr_t)claim->items[middle].space < (uintptr_t)s)
            low = middle + 1u;
        else
            high = middle;
    }
    return low;
}

static ClaimItem *claim_find(const CettaClaim *claim, const Space *s) {
    uint32_t at = claim_place(claim, s);
    return at < claim->len && claim->items[at].space == s ? &claim->items[at] : NULL;
}

static ClaimItem *claim_item(CettaClaim *claim, const Space *s) {
    ClaimItem *item = claim_find(claim, s);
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
    uint32_t at = claim_place(claim, s);
    memmove(&claim->items[at + 1u], &claim->items[at],
            (claim->len - at) * sizeof(*claim->items));
    claim->len++;
    claim->items[at] = (ClaimItem){.space = s};
    if (claim->stands)
        atomic_fetch_add_explicit(&watch_place(s)->claims, 1u, memory_order_acq_rel);
    return &claim->items[at];
}

static void claim_clear(CettaClaim *claim) {
    claim_counts(claim, 0u, UINT32_MAX);
    for (uint32_t i = 0u; i < claim->len; i++) {
        set_free(&claim->items[i].asked);
        set_free(&claim->items[i].changed);
        set_free(&claim->items[i].taken);
    }
    claim->len = 0u;
}

static void claim_join(CettaClaim *claim, const CettaLook *look) {
    for (const SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        const Space *space = __atomic_load_n(&watch->subject, __ATOMIC_ACQUIRE);
        if (watch->names || !space)
            continue;
        QuestionSet *asked = &claim_item(claim, space)->asked;
        asked->whole = asked->whole || watch->asked.whole;
        asked->definitions = asked->definitions || watch->asked.definitions;
        for (uint32_t i = 0u; i < watch->asked.len; i++)
            if (!set_has(asked, watch->asked.items[i]))
                set_add(asked, watch->asked.items[i]);
    }
    claim->settled = false;
}

static bool sets_meet(const QuestionSet *a, const QuestionSet *b) {
    bool any_a = a->whole || a->definitions || a->len, any_b = b->whole || b->definitions || b->len;
    bool meet = (a->whole && any_b) || (b->whole && any_a) ||
        (a->definitions && b->definitions);
    for (uint32_t i = 0u; !meet && i < a->len; i++)
        for (uint32_t j = 0u; !meet && j < b->len; j++)
            meet = nodes_meet(a->items[i], 0u, b->items[j], 0u);
    return meet;
}

/* Whether two claims can both have their turn, or one of them has to come
 * first, since it asks what the other changes, or both take the same. */
typedef enum { CLAIMS_GO_ALONG, CLAIMS_MEET, CLAIMS_TAKE_THE_SAME } ClaimMeeting;

static ClaimMeeting claims_meet(const CettaClaim *one, const CettaClaim *other) {
    ClaimMeeting meeting = CLAIMS_GO_ALONG;
    for (uint32_t i = 0u; i < one->len && meeting != CLAIMS_TAKE_THE_SAME; i++) {
        const ClaimItem *mine = &one->items[i], *item = claim_find(other, mine->space);
        if (!item)
            continue;
        if (sets_meet(&mine->taken, &item->taken))
            meeting = CLAIMS_TAKE_THE_SAME;
        else if (sets_meet(&mine->asked, &item->changed) ||
                 sets_meet(&mine->changed, &item->asked))
            meeting = CLAIMS_MEET;
    }
    return meeting;
}

/* Whether CLAIM keeps what it is on from one that so meets it until its step is
 * decided. */
static bool claim_keeps(const CettaClaim *claim, ClaimMeeting meeting) {
    return claim->granted && claim->acts && !claim->aside &&
        meeting == CLAIMS_TAKE_THE_SAME;
}

/* Until when CLAIM, whose turn it is, is waited for by one that so meets it. */
static uint64_t claim_over(const CettaClaim *claim, ClaimMeeting meeting) {
    if (claim_keeps(claim, meeting))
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

/* What stands in the way of a claim: the first that it has to wait for, until
 * when, and whether that one keeps what it takes.  CIRCLE: one stands there that it
 * does not wait for, since that one waits for it. */
typedef struct {
    const CettaClaim *claim;
    uint64_t over;
    bool firmly, circle;
} ClaimWay;

/* In the way of CLAIM is whoever was in the line before it, and whose turn it is.  A
 * thread whose turn it is for one claim waits for nobody that is still in line. */
static ClaimWay claim_way(const CettaClaim *claim) {
    ClaimWay way = {0};
    uint64_t now = look_clock();
    bool served = false, before = true;
    for (const CettaClaim *other = g_claims.first; other && !served; other = other->next)
        served = other->thread == claim->thread && other->granted;
    for (const CettaClaim *other = g_claims.first; other; other = other->next) {
        before = before && other != claim;
        if (other->thread == claim->thread ||
            !(other->granted || (other->waits && before && !served)))
            continue;
        ClaimMeeting meeting = claims_meet(claim, other);
        uint64_t over = other->granted ? claim_over(other, meeting) : UINT64_MAX;
        if (meeting == CLAIMS_GO_ALONG || over <= now)
            continue;
        bool firmly = claim_keeps(other, meeting), goes_on;
        if (claim_waits_for(other, claim->thread, &goes_on) && !(firmly && goes_on)) {
            way.circle = true;
            continue;
        }
        way.claim = other;
        way.over = over;
        way.firmly = firmly;
        break;
    }
    return way;
}

static CettaClaim *claim_of(CettaClaim **claim) {
    if (!*claim) {
        *claim = look_alloc(sizeof(**claim));
        (*claim)->thread = &cetta_look;
    }
    return *claim;
}

static void claim_ask(CettaClaim *claim, const Space *s, const Asked *asked) {
    /* Its own thread alone changes what a claim is on. */
    const ClaimItem *item = claim_find(claim, s);
    if (item && set_asks(&item->asked, asked))
        return;
    CLAIMS_SECTION(section);
    set_ask(&claim_item(claim, s)->asked, asked);
    claim->settled = false;
}

bool space_claim_again(CettaClaim **claim, CettaLook *look) {
    if (!CETTA_COORDINATION_ACTIVE() || !look->began)
        return false;
    CettaClaim *mine = claim_of(claim);
    mine->lost += look_clock() - look->began;
    look->began = 0u;
    if (!mine->stands && mine->lost < CLAIM_WORTH)
        return false;
    CLAIMS_SECTION(section);
    claim_clear(mine);
    claim_join(mine, look);
    mine->granted = mine->granted ? look_clock() : 0u;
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

void space_claim_act(CettaClaim *claim) {
    if (claim->acts)
        return;
    CLAIMS_SECTION(section);
    claim->acts = true;
    claim->granted = claim->granted ? look_clock() : 0u;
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

static void claim_change(CettaClaim **claim, const Space *s, Question *changed,
                         bool takes) {
    while (s->stands_for)
        s = s->stands_for;
    question_close(changed);
    CettaClaim *mine = claim_of(claim);
    bool any = changed->nodes[0].kind == ASK_ANY;
    const Asked asked = {.question = any ? NULL : changed};
    if (takes)
        claim_ask(mine, s, &asked);
    ClaimItem *item = claim_find(mine, s);
    bool defines = question_defines(changed);
    if (item && set_asks(&item->changed, &asked) &&
        (item->changed.definitions || !defines) &&
        (!takes || set_asks(&item->taken, &asked)))
        return;
    CLAIMS_SECTION(section);
    item = claim_item(mine, s);
    if (!set_asks(&item->changed, &asked))
        set_ask(&item->changed, &asked);
    if (takes && !set_asks(&item->taken, &asked))
        set_ask(&item->taken, &asked);
    item->changed.definitions = item->changed.definitions || defines;
    mine->settled = false;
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

bool space_claim_waits(const CettaClaim *claim) {
    if (!claim || !CETTA_COORDINATION_ACTIVE() || space_claim_settled(claim))
        return false;
    CLAIMS_SECTION(section);
    ClaimWay way = claim_way(claim);
    return way.claim || way.circle;
}

bool space_claim_wait(CettaClaim *claim, CettaLook *look) {
    bool told = look && space_look_told(look);
    if (!claim || cetta_guard_any_held() || !CETTA_COORDINATION_ACTIVE() ||
        space_claim_settled(claim))
        return !told;
    uint64_t since = look_clock(), now;
    for (;;) {
        bool stop = eval_native_interrupted && eval_native_interrupted();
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
                claim_counts(claim, 0u, 1u);
            }
            told = look && space_look_told(look);
            if (!told && !stop)
                way = claim_way(claim);
            claim->turn = way.claim;
            claim->firmly = way.firmly;
            claim->waits = claim->turn != NULL;
            rung = atomic_load_explicit(&claim->rung, memory_order_relaxed);
            bool goes_on = !claim->waits && !told && !stop;
            claim->settled = goes_on && !way.circle;
            now = look_clock();
            /* One that has acted has no new turn for what it asks later: only the
             * time that it stood in line does not count. */
            if (goes_on)
                claim->granted = claim->acts && claim->granted
                    ? claim->granted + (now - since) : now;
        }
        if (!claim->waits) {
            if (look)
                look->began += now - since;
            return !told;
        }
        /* Now and then it looks whether it is to stop. */
        uint64_t left = way.over > now ? (way.over - now) / UINT64_C(1000000) + 1u : 1u;
        cetta_outside_sleep(&claim->rung, rung, left < 10u ? (int)left : 10);
    }
}

void space_claim_aside(CettaClaim *claim, bool aside) {
    if (!claim)
        return;
    CLAIMS_SECTION(section);
    claim->aside = aside;
    if (!aside)
        claim->thread = &cetta_look;
}

void space_claim_end(CettaClaim **claim) {
    CettaClaim *mine = *claim;
    if (!mine)
        return;
    *claim = NULL;
    {
        CLAIMS_SECTION(section);
        claim_clear(mine);
        if (mine->stands) {
            *(mine->before ? &mine->before->next : &g_claims.first) = mine->next;
            *(mine->next ? &mine->next->before : &g_claims.last) = mine->before;
            g_claims.len--;
        }
        for (CettaClaim *each = g_claims.first; each; each = each->next)
            if (each->turn == mine) {
                each->turn = NULL;
                cetta_outside_ring(&each->rung);
            }
    }
    free(mine->items);
    free(mine);
}

void space_claim_pass(CettaGuardSection *section, Space *s, Space *into,
                      const Atom *atom, bool takes) {
    if (s->stands_for || !cetta_guard_section_alone(section))
        return;
    CettaClaim *turn = NULL;
    space_claim_change(&turn, s, atom, takes);
    if (into)
        space_claim_change(&turn, into, atom, takes);
    if (space_claim_waits(turn)) {
        cetta_guard_section_close(section);
        (void)space_claim_wait(turn, NULL);
        space_guard_section_open2(section, s, CETTA_GUARD_WRITE, into, CETTA_GUARD_WRITE);
    }
    space_claim_end(&turn);
}
