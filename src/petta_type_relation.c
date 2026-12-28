#include "petta_type_policy.h"

#include "eval.h"
#include "petta_semantics.h"
#include "search_machine.h"
#include "shared_transition.h"
#include "space.h"
#include "stats.h"
#include "symbol.h"
#include "term_canon.h"

#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

/* Intrinsic PeTTa candidate order: literal/variable, application, list,
 * declaration; Undefined only when the subject has no candidate.
 * Values are inspected, never executed.  The explicit stack handles deeply
 * nested data independently of the evaluator stack. */

typedef struct {
    Atom **items;
    uint32_t length;
    uint32_t capacity;
} PeTTaTypeList;

typedef struct PettaTypeResourceScope {
    CettaEvalCStackBoundary stack;
    CettaEvalCompletion completion;
    struct PettaTypeResourceScope *parent;
    /* PeTTa's ai profile (sealed sorts): a function's atoms type the answers
     * of its calls and never an application of it, which has its tuple
     * type.  Read once per query. */
    bool sealed;
    /* This question's number, and how many of its subject's parts it has
     * asked without a fact that outlives it (petta_type_fact_question). */
    uint64_t question;
    uint32_t parts;
} PettaTypeResourceScope;

static _Thread_local PettaTypeResourceScope *g_petta_type_resource_scope;
static _Thread_local uint64_t g_petta_type_questions;

static bool petta_type_stack_available(void) {
    PettaTypeResourceScope *scope = g_petta_type_resource_scope;
    if (!scope)
        return true;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    uintptr_t delta = here > scope->stack.anchor
        ? here - scope->stack.anchor : scope->stack.anchor - here;
    if (scope->stack.budget_bytes != 0u &&
        (uint64_t)delta <= scope->stack.budget_bytes)
        return true;
    if (scope->completion == CETTA_EVAL_COMPLETE)
        scope->completion = CETTA_EVAL_INCOMPLETE_STACK;
    return false;
}

static bool petta_type_list_push(PeTTaTypeList *list, Atom *type);

static bool petta_type_sealed(void) {
    return g_petta_type_resource_scope && g_petta_type_resource_scope->sealed;
}

/* Whether the application headed by HEAD is typed by no atom of HEAD: under
 * sealed sorts, HEAD names a function, whose atoms type its calls' answers
 * only. */
static bool petta_type_head_sealed(Space *space, const Atom *head) {
    return head && head->kind == ATOM_SYMBOL && petta_type_sealed() &&
        eval_petta_head_is_function &&
        eval_petta_head_is_function(space, atom_symbol_current_id(head));
}

enum {
    PETTA_TYPE_FACT_ENTRIES = 4096u, /* A power of two, which can grow. */
    PETTA_TYPE_FACT_BYTES = 8u * 1024u * 1024u,
    PETTA_TYPE_FACT_PAYLOAD_BYTES = 64u * 1024u,
};

typedef struct {
    Atom *subject;
    Atom *required;
    Atom *answers;
    /* NULL and a root output variable are distinct query modes. */
    uint8_t mode;
    bool borrows_request_payload;
    uint64_t generation;
    /* The one question that may read the fact; zero for every question. */
    uint64_t question;
} PeTTaTypeFact;

/* The intrinsic service has one PeTTa authority in every profile but ai,
 * whose sealed sorts type no application of a function by its atoms; the
 * facts are kept apart by that mode.  They are private to the executing
 * thread and the request arena's allocation epoch. Source pointers come
 * from that arena or hash-cons storage; any hash-cons reclamation
 * invalidates the pointer keys before their next use. A fact may borrow a
 * ground answer graph already closed in that request arena: resetting it
 * invalidates the whole fact generation before lookup can read the graph.
 * This does not retain or delay reset of the arena. Other schemes are owned
 * by the bounded fact arena. The vector shell always belongs to that arena
 * and never escapes to an answer consumer.
 *
 * The subject of a question can have far more paths to its parts than parts.
 * So a question keeps every fact that it has found: the table grows while
 * one runs and is emptied between two of them.  A part stored elsewhere
 * lives as long as the question that reads it, and so do the types that the
 * question makes: a question longer than a small value's keeps facts about
 * such parts for itself.
 *
 * Before a question the table holds PETTA_TYPE_FACT_BYTES at most, or twice
 * what one question has added to it: a large value that a program asks about
 * in every step is then read anew only after as much new work. */
static _Thread_local struct {
    PeTTaTypeFact *entries;
    size_t capacity;
    size_t used;
    size_t limit;  /* The bytes that it holds before a question. */
    size_t begun;  /* What it held when the present question began. */
    size_t needed; /* The most that one question has added. */
    bool full;     /* Whether a fact found no room for later questions. */
    Arena payloads;
    SpaceTheoryToken program;
    uint32_t arena_identity;
    uint64_t arena_epoch;
    uint64_t hashcons_epoch;
    uint64_t generation;
    HashConsTable *hashcons;
    bool enabled;
    bool configured;
    bool ready;
    bool sealed;
} petta_type_facts;

void petta_type_facts_free_for_current_thread(void) {
    if (petta_type_facts.ready)
        arena_free(&petta_type_facts.payloads);
    free(petta_type_facts.entries);
    petta_type_facts.entries = NULL;
    petta_type_facts.capacity = 0u;
    petta_type_facts.ready = false;
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_RETAINED_BYTES, 0u);
}

static size_t petta_type_fact_retained_bytes(void) {
    return petta_type_facts.payloads.reserved_bytes +
           (size_t)petta_type_facts.payloads.block_count * offsetof(ArenaBlock, data) +
           petta_type_facts.payloads.external_bytes +
           petta_type_facts.payloads.persistent_bytes +
           sizeof(*petta_type_facts.entries) * petta_type_facts.capacity;
}

/* False when there is no memory for an empty table. */
static bool petta_type_facts_clear(void) {
    if (petta_type_facts.ready)
        arena_free(&petta_type_facts.payloads);
    petta_type_facts.ready = false;
    if (petta_type_facts.capacity != PETTA_TYPE_FACT_ENTRIES) {
        free(petta_type_facts.entries);
        petta_type_facts.entries = calloc(
            PETTA_TYPE_FACT_ENTRIES, sizeof(*petta_type_facts.entries));
        petta_type_facts.capacity =
            petta_type_facts.entries ? PETTA_TYPE_FACT_ENTRIES : 0u;
        if (!petta_type_facts.entries)
            return false;
    }
    /* Rollback invalidates the whole index without walking it. The stamp
     * is checked before touching a payload from the released arena. */
    if (++petta_type_facts.generation == 0u) {
        memset(petta_type_facts.entries, 0,
               sizeof(*petta_type_facts.entries) * PETTA_TYPE_FACT_ENTRIES);
        petta_type_facts.generation = 1u;
    }
    petta_type_facts.used = 0u;
    petta_type_facts.begun = 0u;
    petta_type_facts.full = false;
    arena_init_detached(&petta_type_facts.payloads);
    arena_set_block_capacity(&petta_type_facts.payloads, 4096u);
    petta_type_facts.ready = true;
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_RETAINED_BYTES,
        sizeof(*petta_type_facts.entries) * PETTA_TYPE_FACT_ENTRIES);
    return true;
}

/* Between two questions, the only place where the facts of values that still
 * live are lost for want of room. */
static void petta_type_facts_before_question(void) {
    if (!petta_type_facts.ready)
        return;
    size_t held = petta_type_fact_retained_bytes();
    if (held - petta_type_facts.begun > petta_type_facts.needed)
        petta_type_facts.needed = held - petta_type_facts.begun;
    petta_type_facts.limit =
        petta_type_facts.needed > PETTA_TYPE_FACT_BYTES / 2u
            ? petta_type_facts.needed * 2u : PETTA_TYPE_FACT_BYTES;
    if ((petta_type_facts.full || held > petta_type_facts.limit) &&
        petta_type_facts_clear())
        held = petta_type_fact_retained_bytes();
    petta_type_facts.begun = held;
}

/* The place of KEY's fact, or the empty one where it belongs. */
static PeTTaTypeFact *petta_type_fact_place(const PeTTaTypeFact *key) {
    uint64_t hash = (uint64_t)(uintptr_t)key->subject *
        UINT64_C(0x9e3779b97f4a7c15);
    hash = ((hash ^ (hash >> 32u)) + (uint64_t)(uintptr_t)key->required +
            key->mode) * UINT64_C(0x9e3779b97f4a7c15);
    size_t mask = petta_type_facts.capacity - 1u;
    for (size_t slot = (size_t)(hash ^ (hash >> 32u)) & mask;;
         slot = (slot + 1u) & mask) {
        PeTTaTypeFact *entry = &petta_type_facts.entries[slot];
        if (entry->generation != petta_type_facts.generation ||
            (entry->subject == key->subject &&
             entry->required == key->required && entry->mode == key->mode))
            return entry;
    }
}

/* Room for one fact more: at most three quarters of the places are taken. */
static bool petta_type_facts_reserve(void) {
    size_t capacity = petta_type_facts.capacity;
    if (petta_type_facts.used < capacity / 4u * 3u)
        return true;
    if (capacity > SIZE_MAX / sizeof(PeTTaTypeFact) / 2u)
        return false;
    PeTTaTypeFact *grown = calloc(capacity * 2u, sizeof(*grown));
    if (!grown)
        return false;
    PeTTaTypeFact *entries = petta_type_facts.entries;
    petta_type_facts.entries = grown;
    petta_type_facts.capacity = capacity * 2u;
    for (size_t i = 0u; i < capacity; i++) {
        if (entries[i].generation == petta_type_facts.generation)
            *petta_type_fact_place(&entries[i]) = entries[i];
    }
    free(entries);
    return true;
}

static bool petta_type_fact_operand(Arena *arena, Atom *atom) {
    const uint32_t required = ATOM_FLAG_TERM_STABLE | ATOM_FLAG_ARENA_CLOSED;
    return atom && !atom_has_vars(atom) &&
           (atom->flags & required) == required &&
           !atom_has_registry_refs(atom) &&
           !(atom->flags & ATOM_FLAG_HAS_IDENTITY_GROUNDED) &&
           (atom->arena_id == 0u || atom->arena_id == arena->identity);
}

/* The question that keeps a fact for itself about SUBJECT; zero for none. */
static uint64_t petta_type_fact_question(const Atom *subject, const Atom *target) {
    enum { SMALL = 64u };
    PettaTypeResourceScope *scope = g_petta_type_resource_scope;
    if (!scope || subject->kind != ATOM_EXPR || atom_has_vars(subject) ||
        (target && target->kind != ATOM_VAR && atom_has_vars(target)))
        return 0u;
    if (scope->parts < SMALL) {
        scope->parts++;
        return 0u;
    }
    return scope->question;
}

static bool petta_type_fact_key(Space *space, Arena *arena, Atom *subject,
                                Atom *target, PeTTaTypeFact *key) {
    if (!petta_type_facts.configured) {
        const char *reference = getenv("CETTA_PETTA_TYPE_FACTS_REFERENCE");
        petta_type_facts.enabled = !reference || strcmp(reference, "1") != 0;
        petta_type_facts.configured = true;
    }
    uint64_t question = 0u;
    if (!petta_type_facts.enabled ||
        !petta_type_fact_operand(arena, subject) ||
        (target && target->kind != ATOM_VAR &&
         !petta_type_fact_operand(arena, target)) ||
        !space_type_subjects_are_symbols(space)) {
        question = petta_type_fact_question(subject, target);
        if (!question)
            return false;
    }
    uint64_t hashcons_epoch = hashcons_reclamation_epoch();
    if (hashcons_epoch == UINT64_MAX) {
        petta_type_facts_free_for_current_thread();
        return false;
    }
    SpaceTheoryToken program = space_theory_token(space);
    bool sealed = petta_type_sealed();
    if (!petta_type_facts.ready ||
        !space_theory_token_eq(petta_type_facts.program, program) ||
        petta_type_facts.arena_identity != arena->identity ||
        petta_type_facts.arena_epoch != arena->reset_epoch ||
        petta_type_facts.hashcons_epoch != hashcons_epoch ||
        petta_type_facts.hashcons != arena->hashcons ||
        petta_type_facts.sealed != sealed) {
        if (!petta_type_facts_clear())
            return false;
        petta_type_facts.needed = 0u;
        petta_type_facts.limit = PETTA_TYPE_FACT_BYTES;
        petta_type_facts.program = program;
        petta_type_facts.arena_identity = arena->identity;
        petta_type_facts.arena_epoch = arena->reset_epoch;
        petta_type_facts.hashcons_epoch = hashcons_epoch;
        petta_type_facts.hashcons = arena->hashcons;
        petta_type_facts.sealed = sealed;
    }
    uint8_t mode = !target ? 0u : target->kind == ATOM_VAR ? 1u : 2u;
    Atom *required = mode == 2u ? target : NULL;
    *key = (PeTTaTypeFact){.subject = subject, .required = required, .mode = mode,
                           .question = question};
    return true;
}

static bool petta_type_fact_lookup(Space *space, Arena *arena, Atom *subject,
                                   Atom *target, PeTTaTypeList *out,
                                   bool *found) {
    *found = false;
    PeTTaTypeFact key;
    if (!petta_type_fact_key(space, arena, subject, target, &key))
        return true;
    const PettaTypeResourceScope *scope = g_petta_type_resource_scope;
    const PeTTaTypeFact *entry = petta_type_fact_place(&key);
    if (entry->generation != petta_type_facts.generation ||
        (entry->question && (!scope || entry->question != scope->question))) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_MISS);
        return true;
    }
    *found = true;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_HIT);
    if (entry->answers->expr.len == 0u)
        return true;
    /* One activation of the entire ordered vector retains sharing between
     * its answers while giving every invocation fresh type variables. */
    Atom *answers = entry->answers;
    if (atom_has_vars(answers)) {
        answers = cetta_instantiate_frame_syntax(arena, answers);
        /* Instantiation usually materializes the entire scheme in the
           receiver. Do not copy that owned graph a second time. */
        if (answers && !atom_graph_is_closed_for_arena(arena, answers))
            answers = atom_deep_copy(arena, answers);
    } else if (!entry->borrows_request_payload) {
        answers = atom_deep_copy(arena, answers);
    }
    if (!answers)
        return false;
    for (CettaExprIndex i = 0u; i < answers->expr.len; i++) {
        if (!petta_type_list_push(out, answers->expr.elems[i]))
            return false;
    }
    return true;
}

/* The parts a walk of one value has met.  Parts of a value can be shared,
 * and there can be far more paths to them than parts: a walk longer than a
 * small value's asks each part once. */
enum { PETTA_TYPE_SMALL_WALK = 64u };

typedef struct {
    AtomVisitSet seen;
    uint32_t steps;
    uint32_t small; /* The steps that such a walk takes without a record. */
    bool fault;
} PettaTypeParts;

static bool petta_type_part_is_new(PettaTypeParts *parts, const Atom *part) {
    if (parts->steps < parts->small) {
        parts->steps++;
        return true;
    }
    return parts->fault ||
        atom_visit_set_add(&parts->seen, part, &parts->fault) || parts->fault;
}

/* A bounded walk before copying rejects an oversized or resource-bearing
 * answer scheme: the copy keeps shared parts shared. This is store work on
 * a miss, never hit/key work. */
static bool petta_type_fact_payload_size(Atom *const *items, uint32_t count,
                                        size_t *bytes) {
    enum { STACK = PETTA_TYPE_FACT_PAYLOAD_BYTES / sizeof(Atom) };
    Atom *pending[STACK];
    size_t length = 0u;
    /* The owning arena keeps the temporary vector shell as well as the
     * copied scheme. Neither shell belongs to the caller's arena. */
    *bytes = 2u * (sizeof(Atom) + (size_t)count * sizeof(Atom *));
    if (*bytes > PETTA_TYPE_FACT_PAYLOAD_BYTES || count > STACK)
        return false;
    for (uint32_t i = 0u; i < count; i++)
        pending[length++] = items[i];
    PettaTypeParts parts = {.small = PETTA_TYPE_SMALL_WALK};
    bool fits = true;
    while (fits && length > 0u) {
        Atom *atom = pending[--length];
        if (!atom || (atom->kind != ATOM_VAR && atom->kind != ATOM_SYMBOL &&
                      atom->kind != ATOM_EXPR)) {
            fits = false;
            break;
        }
        size_t shell = sizeof(Atom);
        if (atom->kind == ATOM_EXPR) {
            if (!petta_type_part_is_new(&parts, atom))
                continue;
            if (atom->expr.len > STACK - length) {
                fits = false;
                break;
            }
            shell += (size_t)atom->expr.len * sizeof(Atom *);
            for (CettaExprIndex i = 0u; i < atom->expr.len; i++)
                pending[length++] = atom->expr.elems[i];
        } else if (atom->kind == ATOM_VAR && atom->name_key) {
            fits = false;
            break;
        }
        fits = shell <= PETTA_TYPE_FACT_PAYLOAD_BYTES - *bytes;
        *bytes += shell;
    }
    atom_visit_set_free(&parts.seen);
    return fits;
}

static void petta_type_fact_store(Space *space, Arena *arena, Atom *subject,
                                  Atom *target, const PeTTaTypeList *answers) {
    PeTTaTypeFact key;
    size_t bytes;
    if (!petta_type_fact_key(space, arena, subject, target, &key))
        return;
    bool borrow = true;
    for (uint32_t i = 0u; !key.question && i < answers->length; i++) {
        if (atom_has_vars(answers->items[i]) ||
            !atom_graph_is_closed_for_arena(arena, answers->items[i])) {
            borrow = false;
            break;
        }
    }
    /* What later questions are not to have, or find no room for, stays with
     * the question that has made it. */
    if (!borrow) {
        bool fits = petta_type_fact_payload_size(
            answers->items, answers->length, &bytes);
        if (!fits || petta_type_fact_retained_bytes() + bytes + 4096u >
                         petta_type_facts.limit) {
            if (!g_petta_type_resource_scope)
                return;
            petta_type_facts.full |= fits;
            key.question = g_petta_type_resource_scope->question;
            borrow = true;
        }
    }
    if (!petta_type_facts_reserve())
        return;
    Atom *vector = atom_expr(&petta_type_facts.payloads,
                             answers->items, answers->length);
    Atom *payload = vector && !borrow
        ? atom_deep_copy(&petta_type_facts.payloads, vector) : vector;
    if (!payload)
        return;
    key.answers = payload;
    key.borrows_request_payload = borrow;
    key.generation = petta_type_facts.generation;
    PeTTaTypeFact *entry = petta_type_fact_place(&key);
    petta_type_facts.used += entry->generation != key.generation;
    *entry = key;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_STORE);
    cetta_runtime_stats_set(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_RETAINED_BYTES,
        petta_type_fact_retained_bytes());
    cetta_runtime_stats_update_max(CETTA_RUNTIME_COUNTER_PETTA_TYPE_FACT_PEAK_BYTES,
        petta_type_fact_retained_bytes());
}

typedef struct {
    Atom *atom;
    Atom *const *elements;
    CettaExprLen length;
    CettaExprIndex next;
    PeTTaTypeList function_types;
    PeTTaTypeList *element_types;
} PeTTaTypeFrame;

/* Whether the type ANSWER meets the type REQUIRED under BINDINGS.  A closed
 * type meets itself, and its parts, which can be many, need not be read. */
static bool petta_type_meets(Atom *answer, Atom *required, Bindings *bindings,
                             Arena *arena) {
    return (answer == required && !atom_has_vars(answer)) ||
        match_atoms(answer, required, bindings, arena);
}

static bool petta_type_list_push(PeTTaTypeList *list, Atom *type) {
    if (!list || !type)
        return false;
    if (list->length == list->capacity) {
        if (list->capacity > UINT32_MAX / 2u)
            return false;
        uint32_t capacity = list->capacity ? list->capacity * 2u : 2u;
        Atom **items = realloc(list->items, sizeof(*items) * capacity);
        if (!items)
            return false;
        list->items = items;
        list->capacity = capacity;
    }
    list->items[list->length++] = type;
    return true;
}

/* The literal types' names, read once per symbol table. */
typedef struct {
    const SymbolTable *table;
    uint64_t table_instance_id;
    SymbolId number;
    SymbolId string;
    SymbolId boolean;
    SymbolId tensor;
} PettaLiteralTypeIds;

static _Thread_local PettaLiteralTypeIds g_petta_literal_type_ids;

/* The literal type names of the current symbol table. */
static const PettaLiteralTypeIds *petta_literal_type_ids(void) {
    PettaLiteralTypeIds *ids = &g_petta_literal_type_ids;
    uint64_t instance = symbol_table_instance_id(g_symbols);
    if (ids->table != g_symbols || ids->table_instance_id != instance)
        *ids = (PettaLiteralTypeIds){
            .table = g_symbols,
            .table_instance_id = instance,
            .number = symbol_intern_cstr(g_symbols, "Number"),
            .string = symbol_intern_cstr(g_symbols, "String"),
            .boolean = symbol_intern_cstr(g_symbols, "Bool"),
            .tensor = symbol_intern_cstr(g_symbols, "Tensor"),
        };
    return ids;
}

/* The name of the type a number, a string or a truth value has, which no
 * declaration overrides, under `ids`; SYMBOL_ID_NONE for every other atom. */
static SymbolId petta_type_literal_id_in(const Atom *atom,
                                         const PettaLiteralTypeIds *ids) {
    if (atom->kind != ATOM_GROUNDED && atom->kind != ATOM_SYMBOL)
        return SYMBOL_ID_NONE;
    if (atom_is_structural(atom)) {
        const char *name = atom_structural_type_name(atom);
        return name ? symbol_intern_cstr(g_symbols, name) : SYMBOL_ID_NONE;
    }
    if (atom->kind == ATOM_GROUNDED) {
        switch (atom->ground.gkind) {
        case GV_INT:
        case GV_BIGINT:
        case GV_RATIONAL:
        case GV_FLOAT:
            return ids->number;
        case GV_STRING:
            return ids->string;
        case GV_TENSOR:
            return ids->tensor;
        default:
            break;
        }
    }
    bool truth = false;
    return petta_semantics_truth_value(atom, &truth) ? ids->boolean
                                                     : SYMBOL_ID_NONE;
}

/* The name of the type a number, a string or a truth value has, which no
 * declaration overrides; SYMBOL_ID_NONE for every other atom. */
static SymbolId petta_type_literal_id(const Atom *atom) {
    if (atom->kind != ATOM_GROUNDED && atom->kind != ATOM_SYMBOL)
        return SYMBOL_ID_NONE;
    return petta_type_literal_id_in(atom, petta_literal_type_ids());
}

/* A number's, a string's or a truth value's type, which no declaration
 * overrides; NULL for every other atom. */
static Atom *petta_type_of_literal(Arena *arena, const Atom *atom) {
    SymbolId type = petta_type_literal_id(atom);
    return type != SYMBOL_ID_NONE ? atom_symbol_id(arena, type) : NULL;
}

/* The elements of X when is_list(X) holds: an expression or a list value,
 * or open cells whose last tail is one.  A list pattern, a cell with an
 * open tail, a Prolog compound and every non-expression are not lists. */
static bool petta_type_list_elements(
    Arena *arena, Atom *atom, Atom *const **elements, CettaExprLen *length) {
    if (!petta_semantics_is_open_cons_value(atom))
        return atom_sequence_view(atom, elements, length);
    size_t cells = 0u;
    Atom *end = atom;
    while (petta_semantics_is_open_cons_value(end)) {
        cells++;
        end = end->expr.elems[2];
    }
    Atom *const *tail = NULL;
    CettaExprLen tail_length = 0u;
    if (!atom_sequence_view(end, &tail, &tail_length) ||
        (uint64_t)tail_length > (uint64_t)(SIZE_MAX / sizeof(Atom *)) - cells)
        return false;
    size_t total = cells + (size_t)tail_length;
    Atom **items = total
        ? arena_alloc(arena, sizeof(*items) * total) : NULL;
    if (total && !items)
        return false;
    size_t index = 0u;
    for (Atom *cell = atom; petta_semantics_is_open_cons_value(cell);
         cell = cell->expr.elems[2])
        items[index++] = cell->expr.elems[1];
    for (CettaExprIndex i = 0u; i < tail_length; i++)
        items[index++] = tail[i];
    *elements = items;
    *length = (CettaExprLen)total;
    return true;
}

/* get-type's own candidates: the declarations of the subject, a pattern
 * subject among them when the subject is ground (space.h). */
static bool petta_type_push_declared(
    Space *space, Arena *arena, Atom *subject, PeTTaTypeList *out) {
    Atom **declared = NULL;
    /* An open subject can bind its own variables only in a relational query. */
    SpaceTypeReading reading = subject && !atom_has_vars(subject)
        ? SPACE_TYPES_SCHEMATIC_DISTINCT : SPACE_TYPES_WRITTEN_DISTINCT;
    uint32_t count = space_declared_types(space, reading, arena, subject, &declared);
    bool ok = true;
    for (uint32_t i = 0u; ok && i < count; i++)
        ok = petta_type_list_push(out, declared[i]);
    free(declared);
    return ok;
}

static bool petta_type_answers_bound(
    Space *space, Arena *arena, Atom *subject, Atom *target, PeTTaTypeList *out);
static bool petta_type_answers_bound_uncached(
    Space *space, Arena *arena, Atom *subject, Atom *target, PeTTaTypeList *out);

/* get-type(Argument, Formal) under `bindings`, for each solution the rest
 * of the arguments, then the declaration's result type. Only alternatives
 * need a nested trial; deterministic positions use the current store. */
static bool petta_type_check_arguments(
    Space *space, Arena *arena, Atom *const *arguments,
    Atom *declaration,
    CettaExprIndex index, Bindings *bindings, PeTTaTypeList *out) {
    CettaExprLen arity = declaration->expr.len - 2u;
    while (index < arity) {
        Atom *formal = declaration->expr.elems[index + 1u];
        /* Literal wildcards are selected before result matching or another
         * argument refines a declaration variable to the same spelling. */
        if (petta_type_demand(formal) == PETTA_TYPE_TRANSLATE) {
            index++;
            continue;
        }
        /* Matching the result requirement may already have bound a variable
         * appearing in this argument. Only a still-free subject skips its check. */
        Atom *resolved_argument = bindings_apply_if_vars(
            bindings, arena, arguments[index]);
        if (!resolved_argument)
            return false;
        if (resolved_argument->kind == ATOM_VAR) {
            index++;
            continue;
        }

        PeTTaTypeList candidates = {0};
        Atom *resolved_formal = bindings_apply_if_vars(bindings, arena, formal);
        if (!resolved_formal || !petta_type_answers_bound(
                space, arena, resolved_argument, resolved_formal, &candidates)) {
            free(candidates.items);
            return false;
        }
        /* This store belongs to the selected declaration trial. A complete
         * singleton can refine it in place; only alternatives need copies. */
        if (candidates.length == 1u) {
            bool matched = petta_type_meets(candidates.items[0], formal, bindings, arena);
            free(candidates.items);
            if (!matched)
                return true;
            index++;
            continue;
        }
        bool ok = true;
        for (uint32_t i = 0u; ok && i < candidates.length; i++) {
            Bindings trial;
            bindings_init(&trial);
            if (!bindings_clone(&trial, bindings))
                ok = false;
            else if (petta_type_meets(candidates.items[i], formal, &trial, arena)) {
                ok = petta_type_check_arguments(
                    space, arena, arguments, declaration,
                    index + 1u, &trial, out);
            }
            bindings_free(&trial);
        }
        free(candidates.items);
        return ok;
    }
    return petta_type_list_push(
        out, bindings_apply_if_vars(
                 bindings, arena, declaration->expr.elems[arity + 1u]));
}

/* Function candidates precede structural element queries. */
static bool petta_type_function_answers(
    Space *space, Arena *arena, const PeTTaTypeFrame *frame,
    PeTTaTypeList *out) {
    Atom *head = frame->length > 0u ? frame->elements[0] : NULL;
    if (head && head->kind != ATOM_VAR && !petta_type_head_sealed(space, head)) {
        Atom **declared = NULL;
        uint32_t count = space_declared_types(
            space, SPACE_TYPES_WRITTEN_DISTINCT, arena, head, &declared);
        bool ok = true;
        for (uint32_t i = 0u; ok && i < count; i++) {
            Atom *type = declared[i];
            if (!type || type->kind != ATOM_EXPR || type->expr.len < 2u ||
                type->expr.len - 2u != frame->length - 1u ||
                !atom_is_symbol_id(type->expr.elems[0], g_builtin_syms.arrow))
                continue;
            Bindings bindings;
            bindings_init(&bindings);
            ok = petta_type_check_arguments(
                space, arena, frame->elements + 1u, type, 0u, &bindings, out);
            bindings_free(&bindings);
        }
        free(declared);
        if (!ok)
            return false;
    }
    return true;
}

/* Complete a list after its function trial: structural atoms only when that
 * trial was answerless, followed by the subject's declarations. */
static bool petta_type_list_answers(
    Space *space, Arena *arena, const PeTTaTypeFrame *frame,
    PeTTaTypeList *out) {
    if (out->length == 0u) {
        /* maplist(get-type, X, T): every combination of the elements'
         * answers, the last element varying fastest. */
        CettaExprLen length = frame->length;
        uint64_t total = 1u;
        for (CettaExprIndex i = 0u; i < length; i++) {
            total *= frame->element_types[i].length;
            if (total > UINT32_MAX)
                return false;
        }
        uint32_t *indices = length ? calloc((size_t)length, sizeof(*indices))
                                   : NULL;
        Atom **atoms = length ? malloc(sizeof(*atoms) * (size_t)length) : NULL;
        if (length && (!indices || !atoms)) {
            free(indices);
            free(atoms);
            return false;
        }
        bool ok = true;
        for (uint64_t produced = 0u; ok && produced < total; produced++) {
            for (CettaExprIndex i = 0u; i < length; i++)
                atoms[i] = frame->element_types[i].items[indices[i]];
            ok = petta_type_list_push(out, atom_expr(arena, atoms, length));
            for (CettaExprIndex i = length; i > 0u; i--) {
                if (++indices[i - 1u] < frame->element_types[i - 1u].length)
                    break;
                indices[i - 1u] = 0u;
            }
        }
        free(indices);
        free(atoms);
        if (!ok)
            return false;
    }
    return petta_type_push_declared(space, arena, frame->atom, out);
}

/* The answers of a variable, a literal or an atom that is not a list. */
static bool petta_type_leaf_answers(
    Space *space, Arena *arena, Atom *atom, PeTTaTypeList *out) {
    if (atom->kind == ATOM_VAR)
        return petta_type_list_push(
            out, atom_var_with_id(arena, "__petta_type", fresh_var_id()));
    Atom *literal = petta_type_of_literal(arena, atom);
    if (literal)
        return petta_type_list_push(out, literal);
    return petta_type_push_declared(space, arena, atom, out);
}

static void petta_type_frame_free(PeTTaTypeFrame *frame) {
    free(frame->function_types.items);
    if (frame->element_types) {
        for (CettaExprIndex i = 0u; i < frame->length; i++)
            free(frame->element_types[i].items);
        free(frame->element_types);
    }
}

static bool petta_type_frame_open(
    Space *space, Arena *arena, Atom *atom, PeTTaTypeFrame *frame, bool *is_list) {
    *frame = (PeTTaTypeFrame){.atom = atom};
    *is_list = petta_type_list_elements(
        arena, atom, &frame->elements, &frame->length);
    if (!*is_list)
        return true;
    if (!petta_type_function_answers(space, arena, frame, &frame->function_types)) {
        petta_type_frame_free(frame);
        return false;
    }
    if (frame->function_types.length > 0u || frame->length == 0u)
        return true;
    if ((uint64_t)frame->length > (uint64_t)(SIZE_MAX / sizeof(PeTTaTypeList)))
        return false;
    frame->element_types = calloc(
        (size_t)frame->length, sizeof(*frame->element_types));
    return frame->element_types != NULL;
}

/* get-type(Subject, T) for a fresh T. */
static bool petta_type_answers_fresh(
    Space *space, Arena *arena, Atom *subject, PeTTaTypeList *out) {
    /* Function-headed inference is mutually recursive through
     * frame_open -> function_answers -> check_arguments.  Check at this
     * actual recursive entry as well as at the bound-query entry: optimized
     * builds may inline the intervening bound wrapper. */
    if (!petta_type_stack_available())
        return false;
    Atom *arrows = petta_semantics_result_arrows(subject);
    if (arrows) {
        for (CettaExprIndex i = 0; i < arrows->expr.len; ++i)
            if (!petta_type_list_push(out, arrows->expr.elems[i]))
                return false;
        return true;
    }
    bool found = false;
    if (!petta_type_fact_lookup(space, arena, subject, NULL, out, &found))
        return false;
    if (found)
        return true;
    cetta_runtime_stats_inc(atom_has_vars(subject)
        ? CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT
        : CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT);
    PeTTaTypeFrame *stack = NULL;
    size_t depth = 0u;
    size_t capacity = 0u;
    bool is_list = false;
    PeTTaTypeFrame root;
    if (!petta_type_frame_open(space, arena, subject, &root, &is_list))
        return false;
    if (!is_list) {
        bool ok = petta_type_leaf_answers(space, arena, subject, out);
        if (ok && out->length == 0u)
            ok = petta_type_list_push(out, atom_undefined_type(arena));
        if (ok)
            petta_type_fact_store(space, arena, subject, NULL, out);
        return ok;
    }
    bool ok = true;
    stack = malloc(sizeof(*stack) * 8u);
    capacity = 8u;
    if (!stack) {
        petta_type_frame_free(&root);
        return false;
    }
    stack[depth++] = root;
    while (ok && depth > 0u) {
        PeTTaTypeFrame *frame = &stack[depth - 1u];
        if (frame->function_types.length == 0u && frame->next < frame->length) {
            Atom *element = frame->elements[frame->next];
            PeTTaTypeList *slot = &frame->element_types[frame->next];
            bool child_found = false;
            if (!petta_type_fact_lookup(
                    space, arena, element, NULL, slot, &child_found)) {
                ok = false;
                break;
            }
            if (child_found) {
                frame->next++;
                continue;
            }
            cetta_runtime_stats_inc(atom_has_vars(element)
                ? CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT
                : CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT);
            PeTTaTypeFrame child;
            bool child_is_list = false;
            if (!petta_type_frame_open(space, arena, element, &child, &child_is_list)) {
                ok = false;
                break;
            }
            if (child_is_list) {
                if (depth == capacity) {
                    PeTTaTypeFrame *grown = capacity <= SIZE_MAX / (2u * sizeof(*stack))
                        ? realloc(stack, sizeof(*stack) * capacity * 2u) : NULL;
                    if (!grown) {
                        petta_type_frame_free(&child);
                        ok = false;
                        break;
                    }
                    stack = grown;
                    capacity *= 2u;
                }
                stack[depth++] = child;
                continue;
            }
            ok = petta_type_leaf_answers(space, arena, element, slot) &&
                 (slot->length > 0u ||
                 petta_type_list_push(slot, atom_undefined_type(arena)));
            if (ok)
                petta_type_fact_store(space, arena, element, NULL, slot);
            frame->next++;
            continue;
        }
        PeTTaTypeList answers = frame->function_types;
        frame->function_types = (PeTTaTypeList){0};
        ok = petta_type_list_answers(space, arena, frame, &answers) &&
             (answers.length > 0u ||
              petta_type_list_push(&answers, atom_undefined_type(arena)));
        if (ok)
            petta_type_fact_store(space, arena, frame->atom, NULL, &answers);
        petta_type_frame_free(frame);
        depth--;
        if (!ok) {
            free(answers.items);
            break;
        }
        if (depth == 0u) {
            *out = answers;
            break;
        }
        PeTTaTypeFrame *parent = &stack[depth - 1u];
        parent->element_types[parent->next++] = answers;
    }
    while (depth > 0u)
        petta_type_frame_free(&stack[--depth]);
    free(stack);
    return ok;
}

/* A supplied closed atom already fixes its spine. Query its elements with
 * their actual requirements, keeping deterministic positions iterative. */
static bool petta_type_bound_elements(
    Space *space, Arena *arena, Atom *const *elements, CettaExprLen length,
    Atom *atom, CettaExprIndex index, Bindings *bindings, PeTTaTypeList *out) {
    while (index < length) {
        Atom *subject = bindings_apply_if_vars(bindings, arena, elements[index]);
        if (!subject)
            return false;
        /* The variable candidate has an anonymous type operand and commits
         * once. Its private match leaves the incoming requirement untouched. */
        if (subject->kind == ATOM_VAR) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT);
            index++;
            continue;
        }
        Atom *formal = bindings_apply_if_vars(bindings, arena, atom->expr.elems[index]);
        PeTTaTypeList answers = {0};
        if (!formal || !petta_type_answers_bound(
                space, arena, subject, formal, &answers)) {
            free(answers.items);
            return false;
        }
        /* The atom trial is private to this branch. Keep its refined store
         * for a singleton; each of several answers still gets its own copy. */
        if (answers.length == 1u) {
            bool matched = petta_type_meets(answers.items[0], formal, bindings, arena);
            free(answers.items);
            if (!matched)
                return true;
            index++;
            continue;
        }
        bool ok = true;
        for (uint32_t i = 0u; ok && i < answers.length; i++) {
            Bindings trial;
            bindings_init(&trial);
            if (!bindings_clone(&trial, bindings))
                ok = false;
            else if (petta_type_meets(answers.items[i], formal, &trial, arena))
                ok = petta_type_bound_elements(
                    space, arena, elements, length, atom, index + 1u, &trial, out);
            bindings_free(&trial);
        }
        free(answers.items);
        return ok;
    }
    return petta_type_list_push(out, bindings_apply_if_vars(bindings, arena, atom));
}

/* maplist constructs one output cell before querying that element. An
 * input sharing the output must observe the still-open tail, rather than
 * a complete tuple of fresh fields. Each branch owns its refined spine. */
static bool petta_type_bound_spine(
    Space *space, Arena *arena, Atom *const *elements, CettaExprLen length,
    Atom *result, Atom *tail, CettaExprIndex tail_index, CettaExprIndex index,
    Bindings *bindings, PeTTaTypeList *out) {
    while (index < length) {
        /* Only the root decides the next cell. Resolve its children when
         * visited, so an ordinary tuple tail needs neither substitution of
         * every remaining field nor allocation of a copied suffix. */
        if (tail && tail->kind == ATOM_VAR) {
            BindingValue resolved;
            tail = bindings_resolve_value_exact(
                bindings, binding_value_from_atom(tail), &resolved)
                ? binding_value_materialize(arena, resolved) : NULL;
        }
        if (!tail)
            return false;
        Atom *formal = NULL;
        Atom *rest = NULL;
        CettaExprIndex rest_index = 0u;
        if (tail->kind == ATOM_VAR) {
            formal = atom_var_with_id(arena, "__petta_type", fresh_var_id());
            rest = atom_var_with_id(arena, "__petta_tail", fresh_var_id());
            Atom *cell = petta_semantics_open_cons_value(arena, formal, rest);
            if (!formal || !rest || !cell)
                return false;
            if (!match_atoms(tail, cell, bindings, arena))
                return true;
        } else if (petta_semantics_is_open_cons_value(tail)) {
            formal = tail->expr.elems[1];
            rest = tail->expr.elems[2];
        } else {
            Atom *const *fields = NULL;
            CettaExprLen count = 0u;
            if (!atom_sequence_view(tail, &fields, &count) || tail_index >= count)
                return true;
            formal = fields[tail_index];
            rest = tail;
            rest_index = tail_index + 1u;
        }
        Atom *subject = bindings_apply_if_vars(bindings, arena, elements[index]);
        formal = bindings_apply_if_vars(bindings, arena, formal);
        if (!subject || !formal)
            return false;
        if (subject->kind == ATOM_VAR) {
            cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT);
            tail = rest;
            tail_index = rest_index;
            index++;
            continue;
        }
        PeTTaTypeList answers = {0};
        if (!petta_type_answers_bound(space, arena, subject, formal, &answers)) {
            free(answers.items);
            return false;
        }
        if (answers.length == 1u) {
            bool matched = petta_type_meets(answers.items[0], formal, bindings, arena);
            free(answers.items);
            if (!matched)
                return true;
            tail = rest;
            tail_index = rest_index;
            index++;
            continue;
        }
        bool ok = true;
        for (uint32_t i = 0u; ok && i < answers.length; i++) {
            Bindings trial;
            bindings_init(&trial);
            if (!bindings_clone(&trial, bindings))
                ok = false;
            else if (petta_type_meets(answers.items[i], formal, &trial, arena))
                ok = petta_type_bound_spine(
                    space, arena, elements, length, result, rest,
                    rest_index, index + 1u, &trial, out);
            bindings_free(&trial);
        }
        free(answers.items);
        return ok;
    }
    if (tail_index > 0u) {
        Atom *const *fields = NULL;
        CettaExprLen count = 0u;
        /* An indexed ordinary tail is empty exactly at the tuple's end.
         * Its fields have already been checked in the same shared store. */
        return !atom_sequence_view(tail, &fields, &count) || tail_index != count ||
            petta_type_list_push(out, bindings_apply_if_vars(bindings, arena, result));
    }
    Atom *empty = atom_unit(arena);
    if (!empty)
        return false;
    return !match_atoms(tail, empty, bindings, arena) ||
        petta_type_list_push(out, bindings_apply_if_vars(bindings, arena, result));
}

static bool petta_type_append_matching(
    Arena *arena, const PeTTaTypeList *candidates, Atom *target, PeTTaTypeList *out) {
    for (uint32_t i = 0u; i < candidates->length; i++) {
        Atom *candidate = candidates->items[i];
        /* A root output variable acquires this candidate at the caller's
         * existing unification boundary; no temporary binding store is
         * needed here. Rigid symbol equality likewise learns no bindings.
         * Structured targets keep the full refining match below. */
        if (target->kind == ATOM_VAR ||
            (target->kind == ATOM_SYMBOL && candidate->kind == ATOM_SYMBOL &&
             atom_symbols_equal(target, candidate))) {
            if (!petta_type_list_push(out, candidate))
                return false;
            continue;
        }
        Bindings trial;
        bindings_init(&trial);
        bool matched = petta_type_meets(candidate, target, &trial, arena);
        bool ok = !matched || petta_type_list_push(
            out, bindings_apply_if_vars(&trial, arena, target));
        bindings_free(&trial);
        if (!ok)
            return false;
    }
    return true;
}

/* The one-way match of a declaration's PATTERN against a closed TARGET,
 * its variables bound in MAP to subterms of the target. */
enum { PETTA_TYPE_WALK_VARS = 8u, PETTA_TYPE_WALK_HEADS = 8u,
       PETTA_TYPE_WALK_ARITY = 64u };
typedef struct {
    VarId var;
    Atom *value;
} PettaTypeWalkBinding;

static bool petta_type_walk_match(Atom *pattern, Atom *target,
                                  PettaTypeWalkBinding *map, uint32_t *len,
                                  uint32_t depth) {
    if (depth > 32u)
        return false;
    if (pattern->kind == ATOM_VAR) {
        for (uint32_t i = 0u; i < *len; i++) {
            if (var_id_eq(map[i].var, pattern->var_id))
                return atom_eq(map[i].value, target);
        }
        if (*len == PETTA_TYPE_WALK_VARS)
            return false;
        map[*len].var = pattern->var_id;
        map[(*len)++].value = target;
        return true;
    }
    if (pattern->kind != ATOM_EXPR)
        return atom_eq(pattern, target);
    if (target->kind != ATOM_EXPR || target->expr.len != pattern->expr.len)
        return false;
    for (CettaExprIndex i = 0u; i < pattern->expr.len; i++) {
        if (!petta_type_walk_match(pattern->expr.elems[i], target->expr.elems[i],
                                   map, len, depth + 1u))
            return false;
    }
    return true;
}

/* The one declaration of SUBJECT's head, read once a walk: NULL when the
 * head has none or several. */
typedef struct {
    Atom *head;
    Atom *declaration;
} PettaTypeWalkHead;

static Atom *petta_type_walk_declaration(Space *space, Arena *arena,
                                         Atom *head, PettaTypeWalkHead *heads,
                                         uint32_t *count) {
    for (uint32_t i = 0u; i < *count; i++) {
        if (heads[i].head == head || atom_eq(heads[i].head, head))
            return heads[i].declaration;
    }
    Atom **declared = NULL;
    uint32_t found = space_declared_types(
        space, SPACE_TYPES_WRITTEN_DISTINCT, arena, head, &declared);
    Atom *declaration = found == 1u ? declared[0] : NULL;
    free(declared);
    if (*count < PETTA_TYPE_WALK_HEADS) {
        heads[*count].head = head;
        heads[(*count)++].declaration = declaration;
    }
    return declaration;
}

/* The parts met with the type each was asked at, once the walk is longer
 * than a small value's. */
typedef struct {
    const Atom **slots;
    size_t cap;
    size_t len;
    uint32_t steps;
} PettaTypeWalkMet;

static size_t petta_type_walk_met_slot(const PettaTypeWalkMet *met,
                                       const Atom *node, const Atom *type) {
    uint64_t key = (uint64_t)(uintptr_t)node * UINT64_C(0x9e3779b97f4a7c15) ^
        (uint64_t)(uintptr_t)type * UINT64_C(0xc2b2ae3d27d4eb4f);
    size_t slot = (size_t)(key ^ key >> 32) & (met->cap - 1u);
    while (met->slots[2u * slot] && (met->slots[2u * slot] != node ||
                                     met->slots[2u * slot + 1u] != type))
        slot = (slot + 1u) & (met->cap - 1u);
    return slot;
}

/* Whether NODE has not been asked at TYPE yet.  Without memory for the
 * record it is asked again. */
static bool petta_type_walk_is_new(PettaTypeWalkMet *met, const Atom *node,
                                   const Atom *type) {
    if (met->steps < PETTA_TYPE_SMALL_WALK) {
        met->steps++;
        return true;
    }
    if (2u * (met->len + 1u) > met->cap) {
        PettaTypeWalkMet grown = {.cap = met->cap ? 2u * met->cap : 64u,
                                  .len = met->len, .steps = met->steps};
        grown.slots = calloc(grown.cap, 2u * sizeof(*grown.slots));
        if (!grown.slots)
            return true;
        for (size_t i = 0u; i < met->cap; i++) {
            if (!met->slots[2u * i])
                continue;
            size_t slot = petta_type_walk_met_slot(
                &grown, met->slots[2u * i], met->slots[2u * i + 1u]);
            grown.slots[2u * slot] = met->slots[2u * i];
            grown.slots[2u * slot + 1u] = met->slots[2u * i + 1u];
        }
        free((void *)met->slots);
        *met = grown;
    }
    size_t slot = petta_type_walk_met_slot(met, node, type);
    if (met->slots[2u * slot])
        return false;
    met->slots[2u * slot] = node;
    met->slots[2u * slot + 1u] = type;
    met->len++;
    return true;
}

/* Whether the ground SUBJECT, a tree of applications and constants, has
 * the closed type TARGET exactly once by the service's own rules, read
 * without its general machinery.  Each node's head has one declaration;
 * an application's range, matched one way against the node's type, fixes
 * every parameter, which is a variable it binds, a closed type, or the
 * range itself; a literal child has its class as its one type, since no
 * value subject is annotated; a constant's one declaration matches its
 * type.  Then each node, and so the subject, has the type once: the
 * tuple candidate of an application, headed by an arrow, meets no type
 * headed by a range's symbol.  False sends the query to the general path,
 * which decides every other case, failures included. */
static bool petta_type_walk_once(Space *space, Arena *arena, Atom *subject,
                                 Atom *target) {
    if (!subject || subject->kind != ATOM_EXPR || atom_has_vars(subject) ||
        !target || atom_has_vars(target) || target->kind == ATOM_VAR ||
        !space_type_subjects_are_symbols(space))
        return false;
    PettaTypeWalkHead heads[PETTA_TYPE_WALK_HEADS];
    uint32_t head_count = 0u;
    /* The last application's head, type and arity, and the formals its
     * parameters had there. */
    SymbolId kept_head = SYMBOL_ID_NONE;
    const Atom *kept_type = NULL;
    CettaExprLen kept_len = 0u;
    Atom *kept_formals[PETTA_TYPE_WALK_ARITY];
    size_t cap = 16u, len = 0u;
    Atom **pending = malloc(cap * 2u * sizeof(*pending));
    if (!pending)
        return false;
    pending[len++] = subject;
    pending[len++] = target;
    const PettaLiteralTypeIds *literal_ids = petta_literal_type_ids();
    /* The last field of the node just walked, walked next. */
    Atom *next_node = NULL;
    Atom *next_type = NULL;
    PettaTypeWalkMet met = {0};
    bool ok = true;
    while (ok && (next_node || len > 0u)) {
        Atom *type = next_type;
        Atom *node = next_node;
        if (node)
            next_node = NULL;
        else {
            type = pending[--len];
            node = pending[--len];
        }
        SymbolId literal = petta_type_literal_id_in(node, literal_ids);
        if (literal != SYMBOL_ID_NONE) {
            ok = type->kind == ATOM_SYMBOL && atom_symbol_current_id(type) == literal;
            continue;
        }
        if (node->kind == ATOM_SYMBOL) {
            Atom *declaration = petta_type_walk_declaration(
                space, arena, node, heads, &head_count);
            PettaTypeWalkBinding map[PETTA_TYPE_WALK_VARS];
            uint32_t bound = 0u;
            ok = declaration && !(declaration->kind == ATOM_EXPR &&
                    declaration->expr.len > 0u &&
                    atom_is_symbol_id(declaration->expr.elems[0],
                                      g_builtin_syms.arrow)) &&
                petta_type_walk_match(declaration, type, map, &bound, 0u);
            continue;
        }
        if (node->kind != ATOM_EXPR || node->expr.len < 2u ||
            node->expr.elems[0]->kind != ATOM_SYMBOL) {
            ok = false;
            continue;
        }
        if (!petta_type_walk_is_new(&met, node, type))
            continue;
        SymbolId head = atom_symbol_current_id(node->expr.elems[0]);
        CettaExprLen arity = node->expr.len - 1u;
        if (head != kept_head || type != kept_type || node->expr.len != kept_len) {
            kept_head = SYMBOL_ID_NONE;
            /* An application of a function under sealed sorts has its tuple
             * type: the general path decides it. */
            if (petta_type_head_sealed(space, node->expr.elems[0])) {
                ok = false;
                continue;
            }
            Atom *declaration = petta_type_walk_declaration(
                space, arena, node->expr.elems[0], heads, &head_count);
            if (arity > PETTA_TYPE_WALK_ARITY || !declaration ||
                declaration->kind != ATOM_EXPR ||
                declaration->expr.len != node->expr.len + 1u ||
                !atom_is_symbol_id(declaration->expr.elems[0],
                                   g_builtin_syms.arrow)) {
                ok = false;
                continue;
            }
            Atom *range = declaration->expr.elems[declaration->expr.len - 1u];
            PettaTypeWalkBinding map[PETTA_TYPE_WALK_VARS];
            uint32_t bound = 0u;
            if (!petta_type_walk_match(range, type, map, &bound, 0u)) {
                ok = false;
                continue;
            }
            for (CettaExprIndex i = 1u; ok && i < node->expr.len; i++) {
                Atom *parameter = declaration->expr.elems[i];
                Atom *formal = NULL;
                if (parameter->kind == ATOM_VAR) {
                    for (uint32_t b = 0u; b < bound && !formal; b++) {
                        if (var_id_eq(map[b].var, parameter->var_id))
                            formal = map[b].value;
                    }
                } else if (!atom_has_vars(parameter)) {
                    formal = parameter;
                } else if (atom_eq(parameter, range)) {
                    formal = type;
                }
                ok = formal != NULL;
                kept_formals[i - 1u] = formal;
            }
            if (!ok)
                continue;
            kept_head = head;
            kept_type = type;
            kept_len = node->expr.len;
        }
        if (len + 2u * arity > cap * 2u) {
            size_t grown_cap = cap;
            while (len + 2u * arity > grown_cap * 2u)
                grown_cap *= 2u;
            Atom **grown = realloc(pending, grown_cap * 2u * sizeof(*pending));
            if (!grown) {
                ok = false;
                continue;
            }
            pending = grown;
            cap = grown_cap;
        }
        for (CettaExprIndex i = 1u; ok && i < node->expr.len; i++) {
            Atom *field = node->expr.elems[i];
            Atom *formal = kept_formals[i - 1u];
            if (field->kind == ATOM_GROUNDED) {
                SymbolId field_literal =
                    petta_type_literal_id_in(field, literal_ids);
                if (field_literal != SYMBOL_ID_NONE) {
                    ok = formal->kind == ATOM_SYMBOL &&
                        atom_symbol_current_id(formal) == field_literal;
                    continue;
                }
            }
            if (i + 1u == node->expr.len) {
                next_node = field;
                next_type = formal;
            } else {
                pending[len++] = field;
                pending[len++] = formal;
            }
        }
    }
    free(pending);
    free((void *)met.slots);
    return ok;
}

static bool petta_type_answers_bound(
    Space *space, Arena *arena, Atom *subject, Atom *target, PeTTaTypeList *out) {
    if (!petta_type_stack_available())
        return false;
    Atom *arrows = petta_semantics_result_arrows(subject);
    if (arrows) {
        PeTTaTypeList types = {.items = arrows->expr.elems, .length = (uint32_t)arrows->expr.len};
        return petta_type_append_matching(arena, &types, target, out);
    }
    /* A ground tree of constructors read at a closed type: one walk instead
     * of a query a node (petta_type_walk_once). */
    if (target->kind != ATOM_VAR && petta_type_walk_once(space, arena, subject,
                                                         target))
        return petta_type_list_push(out, target);
    /* A fresh request receives a candidate before it is unified with that
     * request, including when the request occurs in the subject. */
    if (target->kind == ATOM_VAR)
        return petta_type_answers_fresh(space, arena, subject, out);
    if (atom_is_symbol_id(target, g_builtin_syms.undefined_type)) {
        bool ok = petta_type_answers_bound_uncached(space, arena, subject, target, out);
        if (!ok || out->length)
            return ok;
        /* A literal or a structural list has an intrinsic candidate. The
         * pure service need not materialize a list's entire type product
         * merely to establish that positive existence fact. */
        Atom *tail = subject;
        while (petta_semantics_is_open_cons_value(tail))
            tail = tail->expr.elems[2];
        Atom *const *elements = NULL;
        CettaExprLen length = 0u;
        if (petta_type_of_literal(arena, subject) ||
            atom_sequence_view(tail, &elements, &length))
            return true;
        PeTTaTypeList declared = {0};
        ok = petta_type_push_declared(space, arena, subject, &declared);
        if (ok && declared.length == 0u)
            ok = petta_type_list_push(out, target);
        free(declared.items);
        return ok;
    }
    bool found = false;
    if (!petta_type_fact_lookup(space, arena, subject, target, out, &found))
        return false;
    if (found)
        return true;
    cetta_runtime_stats_inc(atom_has_vars(subject)
        ? CETTA_RUNTIME_COUNTER_PETTA_TYPE_OPEN_VISIT
        : CETTA_RUNTIME_COUNTER_PETTA_TYPE_CLOSED_VISIT);
    bool ok = petta_type_answers_bound_uncached(space, arena, subject, target, out);
    if (ok)
        petta_type_fact_store(space, arena, subject, target, out);
    return ok;
}

static bool petta_type_answers_bound_uncached(
    Space *space, Arena *arena, Atom *subject, Atom *target, PeTTaTypeList *out) {
    /* Unlike fresh inference, the variable clause's bound query publishes
     * the existing requirement, without a caller-visible refinement. */
    if (subject->kind == ATOM_VAR)
        return petta_type_list_push(out, target);
    PeTTaTypeList candidates = {0};
    Atom *literal = petta_type_of_literal(arena, subject);
    bool primitive = literal != NULL;
    bool ok = true;
    if (primitive) {
        ok = petta_type_leaf_answers(space, arena, subject, &candidates) &&
             petta_type_append_matching(arena, &candidates, target, out);
        free(candidates.items);
        return ok;
    } else {
        Atom *const *elements = NULL;
        CettaExprLen length = 0u;
        if (petta_type_list_elements(arena, subject, &elements, &length)) {
            PeTTaTypeFrame frame = {.elements = elements, .length = length};
            /* An element-type tuple cannot unify with a rigid scalar.  In
             * that case neither its fields nor its negative function probe
             * are needed; function and declaration answers still matter. */
            bool tuple_possible = target->kind == ATOM_VAR ||
                                  target->kind == ATOM_EXPR;
            bool function_present = false;
            if (length > 0u && elements[0]->kind != ATOM_VAR &&
                !petta_type_head_sealed(space, elements[0])) {
                Atom **declared = NULL;
                uint32_t count = space_declared_types(
                    space, SPACE_TYPES_WRITTEN_DISTINCT, arena, elements[0], &declared);
                for (uint32_t i = 0u; ok && i < count; i++) {
                    PettaTypeCall call;
                    if (!petta_type_call_open(declared[i], length - 1u, &call))
                        continue;
                    Bindings bindings;
                    bindings_init(&bindings);
                    if (match_atoms(call.result_type, target, &bindings, arena))
                        ok = petta_type_check_arguments(
                            space, arena, elements + 1u,
                            declared[i], 0u, &bindings, &candidates);
                    bindings_free(&bindings);
                }
                function_present = candidates.length > 0u;
                /* The list alternative tests absence of ANY function
                 * type, not absence of a function type matching target. */
                for (uint32_t i = 0u;
                     ok && tuple_possible && !function_present && i < count; i++) {
                    if (!petta_type_call_open(declared[i], length - 1u, NULL))
                        continue;
                    Bindings bindings;
                    bindings_init(&bindings);
                    PeTTaTypeList probe = {0};
                    ok = petta_type_check_arguments(
                        space, arena, elements + 1u,
                        declared[i], 0u, &bindings, &probe);
                    function_present = probe.length > 0u;
                    free(probe.items);
                    bindings_free(&bindings);
                }
                free(declared);
            }
            ok = ok && petta_type_append_matching(arena, &candidates, target, out);
            free(candidates.items);
            candidates = (PeTTaTypeList){0};
            if (ok && tuple_possible && !function_present) {
                /* Matching fresh private fields against an ordinary atom
                 * only aliases them to its requirements. Use those fields
                 * directly; the child queries still refine shared caller
                 * variables and retain every ordered alternative. Other
                 * representations keep their normal shape unification. */
                bool direct_atom = target->kind == ATOM_EXPR &&
                    target->expr.len == length && !atom_is_list_form(target) &&
                    !petta_semantics_is_open_cons_value(target) &&
                    atom_petta_value_representation(target) == PETTA_VALUE_ORDINARY;
                Bindings bindings;
                bindings_init(&bindings);
                ok = direct_atom
                    ? petta_type_bound_elements(
                        space, arena, frame.elements, length, target, 0u, &bindings, out)
                    : petta_type_bound_spine(
                        space, arena, frame.elements, length, target, target,
                        0u, 0u, &bindings, out);
                bindings_free(&bindings);
            }
        }
    }
    if (ok)
        ok = petta_type_push_declared(space, arena, subject, &candidates) &&
             petta_type_append_matching(arena, &candidates, target, out);
    free(candidates.items);
    return ok;
}

/* ── Inert subjects ──────────────────────────────────────────────────────
 *
 * In a space whose declarations all have symbol subjects, a subject is inert
 * when none of its symbols has a declaration and each of its expressions is
 * an ordinary tuple (no list, cons or compound carrier).  The relation above
 * then never finds a function or declared candidate, so it has at most one
 * answer and computes it structurally: a variable occurrence has a fresh
 * type, a number, string or truth value its literal type, every other leaf
 * %Undefined%, and an expression the tuple of its elements' types.
 *
 * Against a requirement, a subject variable accepts any type, while
 * %Undefined% confirms an untyped leaf. A required variable takes the subject's type; a literal
 * is accepted by its own type; a tuple by a tuple of the same length, element
 * by element, the elements sharing one refinement of the requirement's
 * variables; nothing else is accepted.  A non-ordinary requirement, a
 * requirement sharing a variable with the subject and terms deeper than the
 * bound below keep the relational query.
 *
 * When no later reader sees the requirement's refinement (a dead guard),
 * acceptance is the whole observation: a requirement variable occurring once
 * is bound without building the subject's type. */

enum {
    PETTA_TYPE_INERT_DEPTH = 256u,
    PETTA_TYPE_INERT_REFINEMENTS = 64u,
    PETTA_TYPE_INERT_SUBJECT_VARS = 32u,
};

typedef enum {
    PETTA_TYPE_INERT_MATCH,
    PETTA_TYPE_INERT_MISMATCH,
    PETTA_TYPE_INERT_UNSUPPORTED,
    PETTA_TYPE_INERT_EXHAUSTED,
} PettaTypeInertMatch;

typedef struct {
    Arena *arena;
    struct {
        VarId variable;
        Atom *type;
    } refinements[PETTA_TYPE_INERT_REFINEMENTS];
    uint32_t count;
    /* Dead guards: the requirement's variables seen more than once. */
    bool dead;
    VarId repeated[PETTA_TYPE_INERT_REFINEMENTS];
    uint32_t repeated_count;
} PettaTypeInertState;

typedef struct {
    VarId vars[PETTA_TYPE_INERT_SUBJECT_VARS];
    uint32_t count;
    bool overflow;
} PettaTypeInertVars;

static SymbolId petta_type_interned(_Atomic(SymbolId) *slot, const char *name) {
    SymbolId id = atomic_load_explicit(slot, memory_order_relaxed);
    if (id == SYMBOL_ID_NONE) {
        id = symbol_intern_cstr(g_symbols, name);
        atomic_store_explicit(slot, id, memory_order_relaxed);
    }
    return id;
}

/* The type petta_type_of_literal gives, as a symbol; none for other atoms. */
static SymbolId petta_type_inert_literal(const Atom *atom) {
    static _Atomic(SymbolId) number, string, truth_type, tensor;
    if(atom_is_structural(atom)) {
        const char *name=atom_structural_type_name(atom);
        return name ? symbol_intern_cstr(g_symbols,name) : SYMBOL_ID_NONE;
    }
    if (atom->kind == ATOM_GROUNDED) {
        switch (atom->ground.gkind) {
        case GV_INT:
        case GV_BIGINT:
        case GV_RATIONAL:
        case GV_FLOAT:
            return petta_type_interned(&number, "Number");
        case GV_STRING:
            return petta_type_interned(&string, "String");
        case GV_TENSOR:
            return petta_type_interned(&tensor, "Tensor");
        default:
            break;
        }
    }
    bool truth = false;
    return petta_semantics_truth_value(atom, &truth)
        ? petta_type_interned(&truth_type, "Bool") : SYMBOL_ID_NONE;
}

static bool petta_type_inert_tuple(const Atom *atom) {
    return atom->kind == ATOM_EXPR &&
           atom_petta_value_representation(atom) == PETTA_VALUE_ORDINARY &&
           !atom_is_list_form(atom) &&
           !petta_semantics_is_open_cons_value(atom);
}

static bool petta_type_inert_subject(Space *space, Atom *atom,
                                     PettaTypeInertVars *vars,
                                     PettaTypeParts *parts, uint32_t depth) {
    if (depth > PETTA_TYPE_INERT_DEPTH)
        return false;
    switch (atom->kind) {
    case ATOM_VAR:
        if (vars->count < PETTA_TYPE_INERT_SUBJECT_VARS)
            vars->vars[vars->count++] = atom->var_id;
        else
            vars->overflow = true;
        return true;
    case ATOM_GROUNDED:
        return true;
    case ATOM_SYMBOL: {
        return !space_declaration_may_match_subject(space, atom);
    }
    case ATOM_EXPR:
        if (!petta_type_part_is_new(parts, atom))
            return true;
        if (!petta_type_inert_tuple(atom))
            return false;
        for (CettaExprIndex i = 0u; i < atom->expr.len; i++) {
            if (!petta_type_inert_subject(space, atom->expr.elems[i], vars,
                                          parts, depth + 1u))
                return false;
        }
        return true;
    default:
        return false;
    }
}

static bool petta_type_inert_subject_has(const PettaTypeInertVars *vars,
                                         const Atom *subject, VarId variable) {
    if (vars->overflow)
        return cetta_observation_atom_contains_var(subject, variable);
    for (uint32_t i = 0u; i < vars->count; i++) {
        if (var_id_eq(vars->vars[i], variable))
            return true;
    }
    return false;
}

/* Whether the requirement shares a variable with the subject; for a dead
 * guard, also which of its variables occur more than once.  False with
 * `*supported` cleared when the occurrence table overflows. */
static bool petta_type_inert_scan_required(
    PettaTypeInertState *state, const PettaTypeInertVars *vars,
    const Atom *subject, const Atom *required, VarId *seen,
    uint32_t *seen_count, bool *supported) {
    if (required->kind == ATOM_VAR) {
        if (petta_type_inert_subject_has(vars, subject, required->var_id))
            return true;
        if (!state->dead)
            return false;
        for (uint32_t i = 0u; i < *seen_count; i++) {
            if (!var_id_eq(seen[i], required->var_id))
                continue;
            for (uint32_t j = 0u; j < state->repeated_count; j++) {
                if (var_id_eq(state->repeated[j], required->var_id))
                    return false;
            }
            if (state->repeated_count == PETTA_TYPE_INERT_REFINEMENTS)
                *supported = false;
            else
                state->repeated[state->repeated_count++] = required->var_id;
            return false;
        }
        if (*seen_count == PETTA_TYPE_INERT_REFINEMENTS)
            *supported = false;
        else
            seen[(*seen_count)++] = required->var_id;
        return false;
    }
    if (required->kind != ATOM_EXPR)
        return false;
    for (CettaExprIndex i = 0u; i < required->expr.len; i++) {
        if (petta_type_inert_scan_required(state, vars, subject,
                required->expr.elems[i], seen, seen_count, supported))
            return true;
    }
    return false;
}

/* The single answer of an inert subject with a fresh output. */
static Atom *petta_type_inert_scheme(Arena *arena, Atom *atom) {
    static _Atomic(SymbolId) spelling;
    if (atom->kind == ATOM_VAR)
        return atom_var_with_spelling(
            arena, petta_type_interned(&spelling, "__petta_type"), fresh_var_id());
    if (atom->kind != ATOM_EXPR) {
        SymbolId literal = petta_type_inert_literal(atom);
        return atom_symbol_id(arena, literal != SYMBOL_ID_NONE
            ? literal : g_builtin_syms.undefined_type);
    }
    CettaExprLen length = atom->expr.len;
    Atom *inline_items[8];
    Atom **items = length <= 8u ? inline_items
                                : malloc(sizeof(*items) * (size_t)length);
    if (!items)
        return NULL;
    Atom *scheme = NULL;
    CettaExprIndex i = 0u;
    for (; i < length; i++) {
        items[i] = petta_type_inert_scheme(arena, atom->expr.elems[i]);
        if (!items[i])
            break;
    }
    if (i == length)
        scheme = atom_expr(arena, items, length);
    if (items != inline_items)
        free(items);
    return scheme;
}

static Atom *petta_type_inert_resolve(const PettaTypeInertState *state,
                                      Atom *atom) {
    while (atom->kind == ATOM_VAR) {
        Atom *next = NULL;
        for (uint32_t i = 0u; i < state->count; i++) {
            if (var_id_eq(state->refinements[i].variable, atom->var_id)) {
                next = state->refinements[i].type;
                break;
            }
        }
        if (!next)
            break;
        atom = next;
    }
    return atom;
}

static bool petta_type_inert_read_again(const PettaTypeInertState *state,
                                        VarId variable) {
    if (!state->dead)
        return true;
    for (uint32_t i = 0u; i < state->repeated_count; i++) {
        if (var_id_eq(state->repeated[i], variable))
            return true;
    }
    return false;
}

static PettaTypeInertMatch petta_type_inert_match(
    PettaTypeInertState *state, Atom *subject, Atom *required, uint32_t depth) {
    if (depth > PETTA_TYPE_INERT_DEPTH)
        return PETTA_TYPE_INERT_UNSUPPORTED;
    required = petta_type_inert_resolve(state, required);
    if (subject->kind == ATOM_VAR)
        return PETTA_TYPE_INERT_MATCH;
    if (required->kind == ATOM_VAR) {
        /* Fresh variables of a built type occur in no requirement, and a
         * dead requirement's single occurrence has no later reader. */
        if (!petta_type_inert_read_again(state, required->var_id))
            return PETTA_TYPE_INERT_MATCH;
        if (state->count == PETTA_TYPE_INERT_REFINEMENTS)
            return PETTA_TYPE_INERT_UNSUPPORTED;
        Atom *type = petta_type_inert_scheme(state->arena, subject);
        if (!type)
            return PETTA_TYPE_INERT_EXHAUSTED;
        state->refinements[state->count].variable = required->var_id;
        state->refinements[state->count].type = type;
        state->count++;
        return PETTA_TYPE_INERT_MATCH;
    }
    if (atom_is_symbol_id(required, g_builtin_syms.undefined_type))
        return subject->kind != ATOM_EXPR &&
               petta_type_inert_literal(subject) == SYMBOL_ID_NONE
            ? PETTA_TYPE_INERT_MATCH : PETTA_TYPE_INERT_MISMATCH;
    SymbolId literal = petta_type_inert_literal(subject);
    if (literal != SYMBOL_ID_NONE)
        return required->kind == ATOM_SYMBOL && atom_symbol_current_id(required) == literal
            ? PETTA_TYPE_INERT_MATCH : PETTA_TYPE_INERT_MISMATCH;
    if (subject->kind != ATOM_EXPR || required->kind != ATOM_EXPR)
        return PETTA_TYPE_INERT_MISMATCH;
    if (!petta_type_inert_tuple(required))
        return PETTA_TYPE_INERT_UNSUPPORTED;
    if (required->expr.len != subject->expr.len)
        return PETTA_TYPE_INERT_MISMATCH;
    for (CettaExprIndex i = 0u; i < subject->expr.len; i++) {
        PettaTypeInertMatch element = petta_type_inert_match(
            state, subject->expr.elems[i], required->expr.elems[i], depth + 1u);
        if (element != PETTA_TYPE_INERT_MATCH)
            return element;
    }
    return PETTA_TYPE_INERT_MATCH;
}

/* The requirement with its refinements applied; unrefined parts are kept. */
static Atom *petta_type_inert_apply(const PettaTypeInertState *state,
                                    Arena *arena, Atom *atom) {
    atom = petta_type_inert_resolve(state, atom);
    if (atom->kind != ATOM_EXPR)
        return atom;
    CettaExprLen length = atom->expr.len;
    Atom **items = NULL;
    for (CettaExprIndex i = 0u; i < length; i++) {
        Atom *element = petta_type_inert_apply(state, arena, atom->expr.elems[i]);
        if (!element) {
            free(items);
            return NULL;
        }
        if (!items && element != atom->expr.elems[i]) {
            items = malloc(sizeof(*items) * (size_t)length);
            if (!items)
                return NULL;
            memcpy(items, atom->expr.elems, sizeof(*items) * (size_t)i);
        }
        if (items)
            items[i] = element;
    }
    if (!items)
        return atom;
    Atom *rebuilt = atom_expr(arena, items, length);
    free(items);
    return rebuilt;
}

PettaTypeInertResult petta_type_inert_guard(Space *space, Arena *arena,
                                            Atom *subject, Atom *required,
                                            bool dead, Atom **answer) {
    if (answer)
        *answer = NULL;
    if (!space || !arena || !subject || !required || !answer ||
        subject->kind == ATOM_VAR)
        return PETTA_TYPE_INERT_DEFER;
    PettaTypeInertVars vars = {0};
    PettaTypeInertState state = {.arena = arena, .dead = dead};
    VarId seen[PETTA_TYPE_INERT_REFINEMENTS];
    uint32_t seen_count = 0u;
    bool supported = true;
    /* A subject that goes straight down to the greatest depth is still a
     * small one. */
    PettaTypeParts parts = {
        .small = PETTA_TYPE_INERT_DEPTH + PETTA_TYPE_SMALL_WALK};
    bool inert = petta_type_inert_subject(space, subject, &vars, &parts, 0u);
    atom_visit_set_free(&parts.seen);
    if (!inert ||
        petta_type_inert_scan_required(&state, &vars, subject, required,
                                       seen, &seen_count, &supported) ||
        !supported) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_INERT_DEFER);
        return PETTA_TYPE_INERT_DEFER;
    }
    PettaTypeInertMatch match = petta_type_inert_match(&state, subject, required, 0u);
    if (match == PETTA_TYPE_INERT_UNSUPPORTED) {
        cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_INERT_DEFER);
        return PETTA_TYPE_INERT_DEFER;
    }
    if (match == PETTA_TYPE_INERT_EXHAUSTED)
        return PETTA_TYPE_INERT_FAULT;
    cetta_runtime_stats_inc(CETTA_RUNTIME_COUNTER_PETTA_TYPE_INERT_GUARD);
    if (match == PETTA_TYPE_INERT_MISMATCH)
        return PETTA_TYPE_INERT_NONE;
    if (dead || state.count == 0u)
        return PETTA_TYPE_INERT_PROVED;
    *answer = petta_type_inert_apply(&state, arena, required);
    return *answer ? PETTA_TYPE_INERT_ANSWER : PETTA_TYPE_INERT_FAULT;
}

bool petta_type_intrinsic_answers(
    Space *space, Arena *arena, Atom *subject, Atom *target,
    Atom ***types_out, uint32_t *count_out,
    CettaEvalCompletion *completion_out) {
    if (completion_out)
        *completion_out = CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
    if (!types_out || !count_out)
        return false;
    *types_out = NULL;
    *count_out = 0u;
    if (!space || !arena || !subject)
        return false;
    /* The declarations the answers are read from, and the program token the
     * remembered facts are kept under, are one observation of the shared
     * space. */
    CETTA_SCOPED_SPACE_OBSERVE(intrinsic_type_observation, space);
    PettaTypeResourceScope scope = {
        .completion = CETTA_EVAL_COMPLETE,
        .parent = g_petta_type_resource_scope,
        .sealed = eval_petta_sealed_sorts && eval_petta_sealed_sorts(),
        .question = ++g_petta_type_questions,
    };
    eval_c_stack_boundary_capture(&scope.stack);
    if (!scope.parent)
        petta_type_facts_before_question();
    g_petta_type_resource_scope = &scope;
    uint64_t identity_exhaustions = cetta_frame_identity_exhaustions();
    PeTTaTypeList answers = {0};
    if (!petta_type_stack_available() ||
        !(target ? petta_type_answers_bound(space, arena, subject, target, &answers)
                 : petta_type_answers_fresh(space, arena, subject, &answers)) ||
        cetta_frame_identity_exhaustions() != identity_exhaustions) {
        /* A failed declaration lookup can appear answerless to an inner
         * traversal. None of that incomplete query's facts may survive. */
        if (scope.completion == CETTA_EVAL_COMPLETE)
            scope.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
        petta_type_facts_free_for_current_thread();
        free(answers.items);
        g_petta_type_resource_scope = scope.parent;
        if (scope.parent && scope.parent->completion == CETTA_EVAL_COMPLETE)
            scope.parent->completion = scope.completion;
        if (completion_out)
            *completion_out = scope.completion;
        return false;
    }
    for (uint32_t i = 0u; i < answers.length; i++) {
        if (petta_semantics_value_contains_observable_open_cons(answers.items[i])) {
            answers.items[i] = petta_semantics_materialize_value(arena, answers.items[i]);
            if (!answers.items[i]) {
                scope.completion = CETTA_EVAL_INCOMPLETE_CAPACITY;
                petta_type_facts_free_for_current_thread();
                free(answers.items);
                g_petta_type_resource_scope = scope.parent;
                if (scope.parent &&
                    scope.parent->completion == CETTA_EVAL_COMPLETE)
                    scope.parent->completion = scope.completion;
                if (completion_out)
                    *completion_out = scope.completion;
                return false;
            }
        }
    }
    *types_out = answers.items;
    *count_out = answers.length;
    g_petta_type_resource_scope = scope.parent;
    if (completion_out)
        *completion_out = CETTA_EVAL_COMPLETE;
    return true;
}
