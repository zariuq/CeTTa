#include "space_look.h"

#include "shared_transition.h"
#include "space.h"
#include "space_alias.h"
#include "term_equality.h"

#include <stdlib.h>
#include <string.h>

_Thread_local CettaLook *cetta_look;
_Thread_local uint32_t cetta_look_covered;

/* ── Questions ──────────────────────────────────────────────────────────────
 *
 * A pattern as a writer compares it with an atom that comes or goes: its nodes
 * in prefix order.  Whatever is not described may be anything, so a question
 * may be told too much and never too little. */

enum {
    QUESTION_NODES = 48u,  /* described of one pattern */
    WATCH_QUESTIONS = 64u, /* kept apart at one space, then by head alone, and
                              then as the whole space */
    WATCH_PLACES = 256u,
};

typedef enum { ASK_ANY, ASK_SYMBOL, ASK_INTEGER, ASK_STRING, ASK_EXPR } AskKind;

typedef struct {
    uint64_t value;  /* the symbol, the integer, or the string's key */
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
        if (pattern->ground.gkind == GV_INT) {
            node.kind = ASK_INTEGER;
            node.value = (uint64_t)pattern->ground.ival;
        } else if (pattern->ground.gkind == GV_STRING) {
            node.kind = ASK_STRING;
            node.value = cetta_term_key_bytes(pattern->ground.sval,
                                              pattern->ground.slen);
        }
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

/* The same for the stored atom ID of U; CETTA_ATOM_ID_NONE: anything. */
static void question_describe_stored(Question *q, const TermUniverse *u, AtomId id) {
    uint32_t at = q->len++;
    AskNode node = {.kind = ASK_ANY};
    const CettaTermHdr *hdr = id != CETTA_ATOM_ID_NONE ? tu_hdr(u, id) : NULL;
    if (hdr && hdr->tag == ATOM_SYMBOL) {
        node.kind = ASK_SYMBOL;
        node.value = hdr->sym_or_head;
    } else if (hdr && hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_INT) {
        node.kind = ASK_INTEGER;
        node.value = (uint64_t)tu_int(u, id);
    } else if (hdr && hdr->tag == ATOM_GROUNDED && hdr->subtag == GV_STRING) {
        node.kind = ASK_STRING;
        node.value = cetta_term_key_bytes(tu_string_cstr(u, id), tu_string_len(u, id));
    } else if (hdr && hdr->tag == ATOM_EXPR && !tu_hdr_is_carrier(u, hdr) &&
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

/* Whether a leaf or an expression of KIND is never the stored atom of HDR,
 * whose kind is another. */
static bool kinds_apart(AskKind kind, const CettaTermHdr *hdr) {
    if (hdr->tag == ATOM_EXPR)
        return true;
    if (hdr->tag == ATOM_SYMBOL)
        return kind == ASK_INTEGER || kind == ASK_EXPR;
    if (hdr->tag != ATOM_GROUNDED)
        return false;
    switch ((GroundedKind)hdr->subtag) {
    case GV_INT:
        return true;
    case GV_STRING:
        return kind != ASK_SYMBOL;
    case GV_FLOAT:
    case GV_BOOL:
    case GV_BIGINT:
    case GV_RATIONAL:
        return kind == ASK_EXPR;
    default:
        return false;
    }
}

/* Whether the atom ID of U may meet the question Q from its node AT on. */
static bool node_meets(const Question *q, uint32_t at, const TermUniverse *u,
                       AtomId id) {
    const AskNode *node = &q->nodes[at];
    const CettaTermHdr *hdr = node->kind == ASK_ANY ? NULL : tu_hdr(u, id);
    if (!hdr || hdr->tag == ATOM_VAR)
        return true;
    uint32_t arity = hdr->tag == ATOM_EXPR
        ? hdr->aux32 & CETTA_TERM_HDR_DATA_MASK : 0u;
    if (hdr->tag == ATOM_EXPR && (arity == 0u || tu_hdr_is_carrier(u, hdr)))
        return true;
    if (node->kind == ASK_EXPR && hdr->tag == ATOM_EXPR) {
        bool meets = node->arity == arity || node->arity == 0u;
        uint32_t child = at + 1u;
        for (uint32_t i = 0u; meets && i < node->known; i++) {
            meets = node_meets(q, child, u, tu_child_from_header(u, hdr, i));
            child = q->nodes[child].end;
        }
        return meets;
    }
    if (node->kind == ASK_SYMBOL && hdr->tag == ATOM_SYMBOL)
        return hdr->sym_or_head == node->value;
    if (hdr->tag == ATOM_GROUNDED && node->kind == ASK_INTEGER &&
        hdr->subtag == GV_INT)
        return (uint64_t)tu_int(u, id) == node->value;
    if (hdr->tag == ATOM_GROUNDED && node->kind == ASK_STRING &&
        hdr->subtag == GV_STRING)
        return cetta_term_key_bytes(tu_string_cstr(u, id), tu_string_len(u, id)) ==
               node->value;
    return !kinds_apart((AskKind)node->kind, hdr);
}

/* Whether an atom that begins with the symbol HEAD, or is it, may meet Q. */
static bool question_begins(const Question *q, const TermUniverse *u,
                            AtomId head) {
    bool inner = q->nodes[0].kind == ASK_EXPR && q->nodes[0].known > 0u;
    return q->nodes[0].kind == ASK_EXPR && !inner
        ? true : node_meets(q, inner ? 1u : 0u, u, head);
}

/* ── Watches ────────────────────────────────────────────────────────────────
 *
 * One look at one space, or at the names branches share, kept where its
 * writers find it: in one of a fixed number of places, chosen by its address.
 * A place outlives every space, so a look can take its watch away whatever
 * became of the space, holding nothing. */

typedef struct SpaceWatch SpaceWatch;

struct SpaceWatch {
    SpaceWatch *next, *before; /* at its place, while it stands there */
    SpaceWatch *older;         /* the look's */
    struct WatchPlace *place;
    const void *subject;       /* the space, NULL once it is gone, or the
                                * names */
    uint64_t hash;             /* of its address */
    void *pin;
    CettaLook *look;
    bool names, whole, definitions;
    uint32_t len, cap;
    Question **questions;
};

typedef struct WatchPlace {
    _Alignas(64) CettaLeafLock lock;
    SpaceWatch *_Atomic first;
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
    return CETTA_COORDINATION_ACTIVE() &&
        atomic_load_explicit(&watch_place(s)->first, memory_order_relaxed);
}

static bool watch_concerns(const SpaceWatch *watch, const TermUniverse *u,
                           AtomId id, int64_t delta) {
    if (watch->whole || id == CETTA_ATOM_ID_NONE || !u)
        return true;
    bool meets = false;
    for (uint32_t i = 0u; !meets && i < watch->len; i++)
        meets = delta == 0 ? question_begins(watch->questions[i], u, id)
                           : node_meets(watch->questions[i], 0u, u, id);
    return meets;
}

static SpaceWatch *place_first(const WatchPlace *place) {
    return atomic_load_explicit(&place->first, memory_order_relaxed);
}

/* Whether WATCH is another thread's, at SUBJECT, whose look has yet to be told
 * of a change. */
static bool watch_waits(const SpaceWatch *watch, const void *subject) {
    return watch->subject == subject && watch->look->thread != &cetta_look &&
        !atomic_load_explicit(&watch->look->told, memory_order_relaxed);
}

static void watch_tell(SpaceWatch *watch) {
    atomic_store_explicit(&watch->look->told, true, memory_order_release);
}

static void watches_tell(Space *s, bool definitions, AtomId id, int64_t delta) {
    WatchPlace *place = watch_place(s);
    WATCH_PLACE_SECTION(section, place);
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next)
        if (watch_waits(watch, s) &&
            (definitions ? watch->definitions || watch->whole
                         : watch_concerns(watch, s->native.universe, id, delta)))
            watch_tell(watch);
}

void space_look_name_given(SharedNames *names, const SharedName *given) {
    WatchPlace *place = watch_place(names);
    SymbolId id = atom_symbol_current_id(given->name);
    WATCH_PLACE_SECTION(section, place);
    for (SpaceWatch *watch = place_first(place); watch; watch = watch->next) {
        bool concerns = watch_waits(watch, names) &&
            (watch->whole || id == SYMBOL_ID_NONE);
        for (uint32_t i = 0u; !concerns && watch->names && i < watch->len; i++)
            concerns = watch_waits(watch, names) &&
                (watch->questions[i]->nodes[0].kind != ASK_SYMBOL ||
                 watch->questions[i]->nodes[0].value == id);
        if (concerns)
            watch_tell(watch);
    }
    atomic_store_explicit(&names->latest, given, memory_order_release);
}

void space_look_tell(Space *s, AtomId id, int64_t delta) {
    if (s && space_look_watched(s))
        watches_tell(s, false, id, delta);
}

void space_look_tell_definitions(Space *s) {
    if (s && space_look_watched(s))
        watches_tell(s, true, CETTA_ATOM_ID_NONE, 0);
}

static void watch_unlink(SpaceWatch *watch) {
    if (!watch->subject)
        return;
    if (watch->next)
        watch->next->before = watch->before;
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
    if (!look->thread)
        look->thread = &cetta_look;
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
    space_look_rest(look);
    for (SpaceWatch *watch = look->watches; watch; watch = watch->older) {
        WATCH_PLACE_SECTION(section, watch->place);
        watch_unlink(watch);
    }
    for (SpaceWatch *watch = look->watches, *older; watch; watch = older) {
        older = watch->older;
        for (uint32_t i = 0u; i < watch->len; i++)
            free(watch->questions[i]);
        free(watch->questions);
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
    watch->pin = !names && space_lifetime_pin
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
    SpaceWatch *first = place_first(watch->place);
    watch->next = first;
    if (first)
        first->before = watch;
    atomic_store_explicit(&watch->place->first, watch, memory_order_relaxed);
    return watch;
}

static bool watch_asks(const SpaceWatch *watch, const Question *question) {
    bool asks = watch->whole;
    for (uint32_t i = 0u; !asks && i < watch->len; i++)
        asks = question_same(watch->questions[i], question);
    return asks;
}

/* The questions of WATCH, by what an atom begins with alone, once each. */
static void watch_keep_heads(SpaceWatch *watch) {
    uint32_t kept = 0u;
    for (uint32_t i = 0u; i < watch->len; i++) {
        Question *q = watch->questions[i];
        question_keep_head(q);
        bool again = false;
        for (uint32_t k = 0u; !again && k < kept; k++)
            again = question_same(watch->questions[k], q);
        if (again)
            free(q);
        else
            watch->questions[kept++] = q;
    }
    watch->len = kept;
}

static void watch_add(SpaceWatch *watch, const Question *question) {
    if (watch->len == WATCH_QUESTIONS) {
        watch_keep_heads(watch);
        Question head = *question;
        question_keep_head(&head);
        if (watch_asks(watch, &head))
            return;
        if (watch->len > WATCH_QUESTIONS / 2u) {
            watch->whole = true;
            return;
        }
    }
    if (watch->len == watch->cap) {
        uint32_t cap = watch->cap ? watch->cap * 2u : 4u;
        Question **grown = realloc(watch->questions, cap * sizeof(*grown));
        if (!grown) {
            watch->whole = true;
            return;
        }
        watch->questions = grown;
        watch->cap = cap;
    }
    size_t size = offsetof(Question, nodes) + question->len * sizeof(AskNode);
    Question *kept = malloc(size);
    if (!kept) {
        watch->whole = true;
        return;
    }
    memcpy(kept, question, size);
    watch->questions[watch->len++] = kept;
}

/* ── Asking ─────────────────────────────────────────────────────────────── */

typedef struct {
    const Question *question; /* NULL: all of the subject, or its definitions */
    bool names, definitions;
} Asked;

/* Leave ASKED at SUBJECT in every look that reads now; whether one of them had
 * not asked it before. */
static bool ask_here(const void *subject, const Asked *asked) {
    bool fresh = false;
    for (CettaLook *look = cetta_look; look; look = look->enclosing) {
        SpaceWatch *watch = look_watch(look, subject, asked->names);
        /* This thread alone changes what its watches ask. */
        if (watch->whole ||
            (asked->definitions ? watch->definitions
                                : asked->question && watch_asks(watch, asked->question)))
            continue;
        fresh = true;
        WATCH_PLACE_SECTION(section, watch->place);
        if (asked->definitions)
            watch->definitions = true;
        else if (asked->question)
            watch_add(watch, asked->question);
        else
            watch->whole = true;
    }
    return fresh;
}

/* A link made or cut later is told where it is made, so what was asked here
 * once was asked of every space its links reach. */
static void ask_reach(Space *s, const Asked *asked) {
    /* Nobody else changes a space that is this thread's alone. */
    if (!cetta_guard_alone(&s->guard) && !ask_here(s, asked))
        return;
    if (s->overlay_base)
        ask_reach((Space *)s->overlay_base, asked);
    if (!s->module_own_view)
        for (uint32_t i = 0u; i < s->dep_count; i++)
            ask_reach(s->deps[i], asked);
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

void space_look_ask_name(const SharedNames *names, SymbolId id) {
    if (!cetta_look)
        return;
    Question question = {.len = 1u,
        .nodes = {{.kind = ASK_SYMBOL, .value = id, .end = 1u}}};
    question_close(&question);
    (void)ask_here(names, &(Asked){.names = true,
        .question = id != SYMBOL_ID_NONE ? &question : NULL});
}
