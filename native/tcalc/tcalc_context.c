#include "tcalc_context.h"

#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_collection.h"
#include "tcalc_conclusions.h"
#include "tcalc_derivation.h"
#include "tcalc_digits.h"
#include "tcalc_formation.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"
#include "tcalc_solver.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

typedef struct Firing Firing;

/* What a premise met: its choice in the list of the firing plus one, once it
 * is written there, and whether it only holds, without a value for a local. */
typedef struct { uint32_t choice; bool holds; } MetPremise;

typedef struct {
    TcTerm part;
    TcTerm replacement;
    TcFiringImage image;
    const TcTerm *patterns;
    bool checking;
    bool witness;
    uint32_t reads;
    uint32_t locals;
    const ProgramView *program;
    const TcInterpretation *how;
    TcPremiseTable *table;
    TcOpenScope scope;
    TcTerm replay;
    const TcProofRead *read;
    TcPremiseAnswer *selected;
    TcTerm *products;
    size_t produced, capacity;
    Firing *firing;       /* in a search, what is kept if a premise has to wait */
    MetPremise *met;
    uint32_t written;     /* the first premises whose choices are in the list */
    uint32_t again;       /* the waiting premise to go on from, plus one */
    uint32_t opened;      /* the waiting premise that still lacks its values, plus one */
} PartStore;

enum { PRODUCT_TERM, PRODUCT_SOURCE_SORT, PRODUCT_HEIGHT, PRODUCT_TARGET_SORT, PRODUCT_NAMES, PRODUCT_PREMISES };

/* A compact proof may leave the choice to the matcher. An occurrence
 * reading must record the choice it actually used, even when it only
 * needs one successful match. */
static bool record_positions(const ProgramView *program) {
    return program->proof_alternatives || program->proof_occurrences;
}

/* The height of a family of premise proofs is its maximum. Traversal
 * order, sharing and collection projections leave this number unchanged. */
static uint32_t include_height(uint32_t height, TcPremiseAnswer answer) {
    return answer.height > height ? answer.height : height;
}

typedef struct {
    PartStore *store;
    uint32_t premise;
    size_t next, count, capacity;
    TcPremiseAnswer *answers;
    TcStoreStatus end;
    bool keeps_bindings;
    bool again;                /* asked before: only what is new counts */
    const TcReadings *known;   /* the answers read at that time */
    size_t generated;          /* and the number of values generated */
    TcTerm later;
    TcTerm positions; /* selected presentation indices during replay */
    TcTerm choices;   /* match of this caller's pattern against the answer */
    TcTerm pattern;   /* premise as written, before preceding reads supplied values */
    TcSpelling names;  /* instantiated premise, including its inputs */
    TcSpelling previous;
} PartCursor;

typedef struct {
    TcOpenScope open;
    TcOpenScope local;
    TcTerm sorts; /* the annotation of the local names, as the caller writes it */
} PremiseScope;

/* The rules of a request are tried once. A rule whose left side fits a part
 * is a firing, and its premises are asked one after the other. Where one can
 * get another answer, the firing keeps the values found before it. The next
 * answer goes on from there, and nothing in front of it is done again. */
typedef struct {
    TcPremiseAnswer answer;
    uint32_t before;      /* the choice at the preceding premise, plus one */
    bool holds;
} Choice;

typedef struct {
    uint32_t premise, before;
    uint32_t *value; size_t values;
    TcSpelling port_names;
    TcReadings read;      /* the questions it waits for */
    size_t generated;
    TcTermMemo offered;   /* the proofs it gave, if it has no other values */
    bool waits, awake, generating;
} WaitingPremise;

typedef struct Place Place;

struct Firing {
    Place *place;
    uint32_t rule, number;    /* its number among the firings kept, plus one */
    TcStoredRule schema;
    TcTerm *joined;           /* the sides as one term and the premises, if the question names the result */
    TcCollectionCut cut;      /* the members it takes, if it does not take the part */
    TcTerm part, view;
    TcTerm sort;              /* that of the place, where the left side can leave a variable of it open */
    TcTerm choices;
    const TcCollectionSearch *search;  /* the current choice of members, until it is kept */
    TcSpelling names;
    bool scoped, nested, binding_free;
    bool unsorted, unformed;  /* the sort of the part, or of a member, is not known */
    bool checked_input, fired;
    Choice *choice; size_t written, choice_capacity;
    WaitingPremise *premise; size_t premises, premise_capacity, waiting;
};

typedef struct { const Firing *firing; uint32_t number, premise; } AwakePremise;

struct TcFirings {
    Firing **item; size_t count, capacity;
    /* Every waiting premise has room among those that got an answer. */
    AwakePremise *awake; size_t nawake, awake_capacity;
    size_t waiting, generating;
};

typedef struct {
    TcTerm parent, dependent_sort;
    TcSpelling spelling;
    size_t openings;
    uint32_t item;
    TcTerm variable;
    bool keep;
} ContextFrame;

static TcTerm fill(TcTerms *terms, const ContextFrame *frame, TcTerm part);
static TcStoreStatus part_next(void *data, TcOccurrence *occurrence);
static void part_close(void *data);
static TcStoreStatus part_import(void *data, TcDecideScope *scope, TcTerms *terms,
                                 TcOccurrence occurrence, TcTerm *atom);
static TcCommitStatus part_commit(void *data, const TcTerms *terms, const TcOccurrence *taken,
                                  size_t ntaken, const TcTerm *made, size_t nmade);
static TcStoreStatus premise_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     TcOpenScope ambient, uint64_t *remaining);
static TcStoreStatus premise_input(TcTerms *terms, PartStore *store, TcTerm *input, uint64_t *remaining);
static TcStoreStatus guard_answer(PartCursor *read, TcTerm subject, TcTerm proof, uint32_t height);

static TcStoreStatus part_open(void *data, const TcTerms *terms, TcTerm pattern, void **cursor) {
    (void)terms;
    (void)pattern;
    PartCursor *read = malloc(sizeof(*read));
    if (!read) return TC_STORE_NO_MEMORY;
    *read = (PartCursor){.store = data, .premise = UINT32_MAX, .count = 1, .end = TC_STORE_END};
    *cursor = read;
    return TC_STORE_READY;
}

/* Present the same native collection views for returned tuples and for
 * the occurrence matched at the current place. */
static TcStoreStatus offer_concrete(TcTerms *terms, PartCursor *read, TcTerm goal,
                                   TcPremiseAnswer answer, uint32_t output,
                                   PremiseScope scope, uint64_t *remaining) {
    if (!answer.statement) return TC_STORE_NO_MEMORY;
    PartStore *store = read->store;
    if (store->read && store->read->citation && answer.proof < store->read->count &&
        store->read->citation[answer.proof])
        answer.proof = store->read->citation[answer.proof];
    TcTerm pattern = read->pattern;
    if (pattern && output && tc_kind(terms, pattern) == TC_EXPRESSION && output < tc_length(terms, pattern))
        pattern = tc_item(terms, pattern, output);
    TcCollectionSearch search = {.selection = read->choices, .pattern = pattern,
        .source_names = output ? tc_spell_child(terms, answer.spelling, output) : answer.spelling};
    TcDecision status;
    ContextFrame place = {.parent = answer.statement, .item = output};
    TcTerm subject = output ? tc_item(terms, answer.statement, output) : answer.statement;
    if (output) goal = tc_item(terms, goal, output);
    TcTerm view;
    while ((status = tc_collection_next(terms, &search, goal, subject, store->program,
                                         scope.open.name, scope.open.count, &view, remaining))
           == TC_DECIDED_ADMITTED) {
        if (search.needs_formation) {
            if (store->table) tc_premise_unresolved(store->table);
            else read->end = TC_STORE_INTERRUPTED;
            continue;
        }
        if (read->count == read->capacity) {
            if (read->capacity > SIZE_MAX / 2 / sizeof(*read->answers)) {
                status = TC_DECIDED_NO_MEMORY;
                break;
            }
            size_t capacity = read->capacity ? 2 * read->capacity : 4;
            TcPremiseAnswer *answers = realloc(read->answers, capacity * sizeof(*answers));
            if (!answers) { status = TC_DECIDED_NO_MEMORY; break; }
            read->answers = answers;
            read->capacity = capacity;
        }
        if (output) view = fill(terms, &place, view);
        TcTerm statement = view ? tc_close_opened_scope(terms, view, scope.sorts, scope.local) : 0;
        if (!statement) { status = TC_DECIDED_NO_MEMORY; break; }
        /* Matching is a choice of the caller. The returned proof itself
         * can be shared by callers choosing different occurrences. */
        TcTerm proof = answer.proof;
        if (store->witness && (read->choices || search.description || (record_positions(store->program) && search.length))) {
            TcTerm choice = tc_collection_choices(terms, &search);
            TcTerm citation[] = {tc_symbol(terms, "matched", 7), choice, proof};
            proof = choice && proof ? tc_expression(terms, citation, 3) : 0;
            if (!proof) { status = TC_DECIDED_NO_MEMORY; break; }
        }
        /* A returned tuple may be viewed differently by each caller.
         * Closing local names adds precisely the scope and binder ports. */
        TcSpelling labels = search.view_names;
        if (output && answer.spelling)
            labels = tc_spell_plug(terms, answer.spelling, output, view, labels);
        if (labels && scope.local.count) {
            for (size_t j = 0; j < scope.local.count; ++j) {
                TcSpelling pair[] = {0,labels};
                labels = tc_spell(terms, 0, NULL, 0, pair, 2);
            }
            labels = tc_spell_plug(terms, 0, 2, statement, labels);
        }
        read->answers[read->count++] = (TcPremiseAnswer){
            .statement = statement, .proof = proof, .height = answer.height, .spelling = labels
        };
    }
    tc_collection_search_free(&search);
    if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
    return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
}

/* The call asks for the assembled value of its argument. Only the
 * receiver of a reply can introduce a new match on a returned collection.
 * The two sites use the same assembly on entry and replay. */
static TcStoreStatus call_argument(TcTerms *terms, PartStore *store, TcTerm *input,
                                   bool splice, uint64_t *remaining) {
    TcStoreStatus status = premise_input(terms, store, input, remaining);
    if (status != TC_STORE_READY) return status;
    ProgramView algebra = *store->program;
    algebra.cancellation = (TcCancellation){0};
    TcDecision assembled = tc_normalize_value(terms, *input, splice, &algebra, input, remaining);
    if (assembled == TC_DECIDED_ADMITTED) return TC_STORE_READY;
    if (assembled == TC_DECIDED_DECLINED) return TC_STORE_END;
    return assembled == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
}

static TcStoreStatus offer_transition(TcTerms *terms, PartCursor *read, TcTerm goal,
                                       TcPremiseAnswer answer, PremiseScope scope, uint64_t *remaining);
static TcStoreStatus step_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcPremiseRelation relation,
                                   const TcPremiseAnswer *provided, PremiseScope scope, uint64_t *remaining);
#include "tcalc_presentations.inc"

typedef struct {
    size_t request, count, index, known;
} FieldChoice;

/* The provider has already selected a tuple. Each of its fields can be
 * presented independently at the declared sort. The all-zero choice
 * is the original fact, which the caller offers directly. A fact that was
 * OFFERED before is new only with a new presentation of some field. */
static TcStoreStatus present_tuple(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm original, TcTerm origin,
                                   bool offered, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sorts = tc_item(terms, goal, 2);
    uint32_t width = tc_length(terms, original);
    if (width <= 1) return TC_STORE_READY;
    if (width == UINT32_MAX) return TC_STORE_NO_MEMORY;
    FieldChoice *field = calloc(width, sizeof(*field));
    TcTerm *values = calloc(width, sizeof(*values));
    TcTerm *proof = store->witness ? calloc(width + 1, sizeof(*proof)) : NULL;
    TcStoreStatus status = TC_STORE_NO_MEMORY;
    if (!field || !values || (store->witness && !proof)) goto done;
    values[0] = tc_item(terms, original, 0);
    if (proof) {
        proof[0] = tc_symbol(terms, "presented-fact", 14);
        proof[1] = origin;
        if (!proof[0]) goto done;
    }
    bool ready = true;
    for (uint32_t i = 1; i < width; ++i) {
        if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
        --*remaining;
        status = tc_premise_request(terms, store->table, tc_item(terms, sorts, i), tc_item(terms, original, i),
                                    scope.open, TC_EQUIVALENCE, store->how->internal, &field[i].request, &field[i].count);
        if (status != TC_STORE_READY) goto done;
        if (!field[i].count) ready = false;
        field[i].known = offered ? tc_first_unread(read->known, tc_step_question(field[i].request)) : 0;
    }
    while (ready) {
        uint32_t at = width;
        while (--at && ++field[at].index == field[at].count) field[at].index = 0;
        if (!at) break;
        uint32_t height = 0, old = 1;
        while (old < width && field[old].index < field[old].known) ++old;
        if (old == width) continue;
        for (uint32_t i = 1; i < width; ++i) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
            --*remaining;
            TcPremiseAnswer answer = tc_premise_answer(terms, store->table, field[i].request,
                                                      field[i].index, scope.open, tc_spell_child(terms, read->names, i));
            if (!answer.output || (proof && !answer.proof)) { status = TC_STORE_NO_MEMORY; goto done; }
            height = include_height(height, answer);
            values[i] = answer.output;
            if (proof) proof[i + 1] = answer.proof;
        }
        TcTerm tuple = tc_expression(terms, values, width);
        TcTerm evidence = proof ? tc_expression(terms, proof, width + 1) : 0;
        if (!tuple || (proof && !evidence)) { status = TC_STORE_NO_MEMORY; goto done; }
        TcPremiseAnswer answer = {.statement = tc_relation_statement(terms, tc_item(terms, goal, 1), sorts, tuple),
                                  .proof = evidence, .height = height};
        status = offer_answer(terms, read, goal, answer, 0, scope, remaining);
        if (status != TC_STORE_READY) goto done;
    }
done:
    free(field);
    free(values);
    free(proof);
    return status;
}

static bool presents_fields(const PartStore *store) {
    return store->how->internal == TC_INTERNAL_EQUATIONAL && store->program->equations && store->table;
}

static TcStoreStatus relation_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm table,
                                       PremiseScope scope, uint64_t *remaining) {
    if (read->again && !presents_fields(read->store)) return TC_STORE_READY;
    TcTerm name = tc_item(terms, goal, 1), sorts = tc_item(terms, goal, 2);
    TcTerm fact = tc_symbol(terms, "fact", 4);
    if (!fact) return TC_STORE_NO_MEMORY;
    for (uint32_t i = 3; i < tc_length(terms, table); ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        TcTerm tuple = tc_item(terms, table, i);
        /* The proof cites the declared fact, with its sorts in form. */
        TcTerm parts[] = {fact, name, tc_item(terms, table, 2), tuple};
        TcPremiseAnswer answer = {.statement = tc_relation_statement(terms, name, sorts, tuple),
                                  .proof = tc_expression(terms, parts, 4)};
        if (!answer.proof) return TC_STORE_NO_MEMORY;
        TcStoreStatus status = read->again ? TC_STORE_READY : offer_answer(terms, read, goal, answer, 0, scope, remaining);
        if (status != TC_STORE_READY) return status;
        if (presents_fields(read->store)) {
            status = present_tuple(terms, read, goal, tuple, answer.proof, read->again, scope, remaining);
            if (status != TC_STORE_READY) return status;
        }
    }
    return TC_STORE_READY;
}

static TcTerm checked_child(const PartStore *store, TcTerm proof) {
    TcTerm normalized = store->read ? tc_memo_get(store->read->normalized, proof) : 0;
    return normalized ? normalized : proof;
}

static TcStoreStatus cited_step(TcTerms *terms, TcTerm proof, TcOpenScope scope, TcTerm *claim) {
    TcDecision status = tc_open_premise_proof(terms, proof, scope, claim);
    if (status != TC_DECIDED_ADMITTED)
        return status == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    return tc_form_head(terms, *claim, "step") && tc_length(terms, *claim) == 5 ? TC_STORE_READY : TC_STORE_END;
}

static TcStoreStatus offer_transition(TcTerms *terms, PartCursor *read, TcTerm goal,
                                       TcPremiseAnswer answer, PremiseScope scope, uint64_t *remaining) {
    if (!answer.statement) return TC_STORE_NO_MEMORY;
    TcTerm actual = tc_item(terms, answer.statement, 1), annotation;
    TcDecision seen = tc_endpoint_view(terms, actual, tc_item(terms, goal, 1), TC_NULLARY_APPLIED, &annotation);
    if (seen != TC_DECIDED_ADMITTED) return seen == TC_DECIDED_DECLINED ? TC_STORE_READY : TC_STORE_NO_MEMORY;
    if (annotation != actual) {
        ContextFrame place = {.parent = answer.statement, .item = 1};
        answer.statement = fill(terms, &place, annotation);
        if (!answer.statement) return TC_STORE_NO_MEMORY;
    }
    TcTerm argument = tc_item(terms, goal, 2);
    bool supplied = tc_ground(terms, argument);
    TcTerm given = tc_item(terms, answer.statement, 2);
    if (supplied && given != argument) {
        TcTerm value = argument;
        TcStoreStatus status = call_argument(terms, read->store, &value, true, remaining);
        if (status != TC_STORE_READY) return status;
        if (given != value) {
            /* The checked child can use a different representative.
             * Remainder splicing belongs to the caller's template only. */
            status = call_argument(terms, read->store, &given, false, remaining);
            if (status != TC_STORE_READY) return status;
        }
        if (given == value) {
            ContextFrame place = {.parent = answer.statement, .item = 2};
            answer.statement = fill(terms, &place, argument);
            if (!answer.statement) return TC_STORE_NO_MEMORY;
        }
    }
    /* The ordinary matcher still checks the entire statement. An open
     * request can acquire bindings from the child, in either endpoint. */
    if (terms->spelling)
        answer.spelling = tc_spell_plug(terms, read->names, 3, answer.statement, answer.spelling);
    return offer_answer(terms, read, goal, answer, supplied ? 3 : 0, scope, remaining);
}

/* A guard with its sorts in form and its operands read like those of a
 * call. One variable of a rule can stand for the sort of the guard and for
 * the sort of a typed name in its operands. */
static TcStoreStatus read_guard(TcTerms *terms, PartStore *store, TcTerm *guard, uint64_t *remaining) {
    TcTerm form = tc_annotated_form(terms, *guard);
    for (uint32_t i = 2; form && i < tc_length(terms, form); ++i) {
        TcTerm value = tc_item(terms, form, i);
        TcStoreStatus status = call_argument(terms, store, &value, false, remaining);
        if (status != TC_STORE_READY) return status;
        ContextFrame place = {.parent = form, .item = i};
        form = fill(terms, &place, value);
    }
    *guard = form;
    return form ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}

static TcStoreStatus offer_hypothesis(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                       PremiseScope scope, uint64_t *remaining) {
    const ProgramView *program = read->store->program;
    TcTerm statement = tc_proof_assumption(terms, program, proof);
    if (!statement) return TC_STORE_READY;
    if (tc_form_head(terms, statement, "scope")) {
        TcTerm opened;
        TcDecision status = tc_open_premise_proof(terms, statement, scope.open, &opened);
        if (status == TC_DECIDED_DECLINED && scope.local.count != scope.open.count)
            status = tc_open_premise_proof(terms, statement, scope.local, &opened);
        if (status != TC_DECIDED_ADMITTED)
            return status == TC_DECIDED_DECLINED ? TC_STORE_READY : TC_STORE_NO_MEMORY;
        statement = opened;
    }
    if (tc_item(terms, statement, 0) != tc_item(terms, goal, 0) ||
        tc_length(terms, statement) != tc_length(terms, goal)) return TC_STORE_READY;
    TcPremiseAnswer answer = {.statement = statement, .proof = proof};
    TcTerm from, to;
    if (tc_transition_premise(terms, goal, NULL)) {
        if (!tc_decode_endpoint_sorts(terms, tc_item(terms, statement, 1), &from, &to)) return TC_STORE_READY;
        TcDecision status = tc_formed_in(terms, program, tc_item(terms, statement, 2), from, scope.open, remaining);
        if (status == TC_DECIDED_ADMITTED)
            status = tc_formed_in(terms, program, tc_item(terms, statement, 3), to, scope.open, remaining);
        if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
        if (status != TC_DECIDED_ADMITTED)
            return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
        if (read->store->how->internal == TC_INTERNAL_PRESENTED && tc_form_head(terms, goal, "step"))
            return step_answers(terms, read, goal, TC_STEP_EDGE, &answer, scope, remaining);
        return offer_transition(terms, read, goal, answer, scope, remaining);
    }
    if (tc_form_head(terms, goal, "relation")) {
        TcTerm sorts = tc_item(terms, statement, 2);
        if (!tc_same_signature(terms, sorts, tc_item(terms, goal, 2)) ||
            tc_item(terms, statement, 1) != tc_item(terms, goal, 1))
            return TC_STORE_READY;
        for (uint32_t i = 3; i < tc_length(terms, statement); ++i) {
            TcDecision status = tc_formed_in(terms, program, tc_item(terms, statement, i),
                                            tc_item(terms, sorts, i - 2), scope.open, remaining);
            if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
            if (status != TC_DECIDED_ADMITTED)
                return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
        }
        return offer_answer(terms, read, goal, answer, 0, scope, remaining);
    }
    if (tc_form_head(terms, goal, "inhabited") && tc_length(terms, goal) == 3) {
        TcTerm sort = tc_item(terms, goal, 1), value = tc_item(terms, statement, 2);
        if (!tc_same_sort(terms, tc_item(terms, statement, 1), sort)) return TC_STORE_READY;
        TcDecision status = tc_formed_in(terms, program, value, sort, scope.open, remaining);
        if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
        if (status != TC_DECIDED_ADMITTED)
            return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
        TcTerm fields[] = {tc_item(terms, goal, 0), sort, value};
        answer.statement = tc_expression(terms, fields, 3);
        return offer_concrete(terms, read, goal, answer, 2, scope, remaining);
    }
    if (statement != goal) {
        if (!tc_ground(terms, goal)) return TC_STORE_READY;
        TcStoreStatus status = read_guard(terms, read->store, &goal, remaining);
        if (status == TC_STORE_READY) status = read_guard(terms, read->store, &statement, remaining);
        if (status != TC_STORE_READY) return status == TC_STORE_END ? TC_STORE_READY : status;
    }
    return statement == goal ? guard_answer(read, statement, proof, 0) : TC_STORE_READY;
}

/* Interpret the provider's tuple at the guard's current opening. The
 * judgment has a single declared name, accepted both quoted and bare.
 * Both the target and the caller check its actual column types. */
static TcStoreStatus judgment_fact(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm issued,
                                    PremiseScope scope, uint64_t *remaining, TcTerm *fact) {
    *fact = 0;
    if (!issued || !tc_form_head(terms, goal, "relation")) return TC_STORE_END;
    TcTerm opened;
    TcDecision status = tc_open_premise_proof(terms, issued, scope.open, &opened);
    if (status != TC_DECIDED_ADMITTED)
        return status == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    if (!tc_form_head(terms, opened, "fact") || tc_length(terms, opened) != 4) return TC_STORE_END;
    TcTerm original = tc_item(terms, opened, 1), name = tc_item(terms, goal, 1);
    if (original != name) {
        if (tc_kind(terms, original) != TC_STRING || tc_kind(terms, name) != TC_SYMBOL) return TC_STORE_END;
        size_t length, size;
        const char *label = tc_bytes(terms, original, &length), *symbol = tc_bytes(terms, name, &size);
        if (size != length || memcmp(label, symbol, size)) return TC_STORE_END;
    }
    TcTerm issued_sorts = tc_item(terms, opened, 2), tuple = tc_item(terms, opened, 3);
    TcTerm sorts = tc_item(terms, goal, 2);
    if (!tc_same_signature(terms, issued_sorts, sorts) ||
        tc_length(terms, tuple) != tc_length(terms, sorts) ||
        tc_length(terms, tuple) != tc_length(terms, goal) - 2) return TC_STORE_END;
    for (uint32_t i = 1; i < tc_length(terms, tuple); ++i) {
        status = tc_formed_in(terms, read->store->program, tc_item(terms, tuple, i),
                              tc_item(terms, sorts, i), scope.open, remaining);
        if (status == TC_DECIDED_DECLINED) return TC_STORE_END;
        if (status != TC_DECIDED_ADMITTED)
            return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
    }
    TcTerm parts[] = {tc_item(terms, opened, 0), name, sorts, tuple};
    *fact = original == name && issued_sorts == sorts ? opened : tc_expression(terms, parts, 4);
    return *fact ? TC_STORE_READY : TC_STORE_NO_MEMORY;
}

/* A premise at a sort whose variables have no values yet is not decided: it
 * can hold at some of them. */
static TcStoreStatus open_sort(const PartStore *store) {
    if (!store->table) return TC_STORE_INTERRUPTED;
    tc_premise_unresolved(store->table);
    return TC_STORE_END;
}

/* A term as the table of the judgments has it. An opened name is no term there, so the scope is closed again. */
static uint32_t judged_term(TcTerms *terms, const TcJudgmentPremises *calls, TcTerm value, TcOpenScope scope) {
    value = tc_close_premise_scope(terms, value, scope);
    return value ? tr_term_of(calls->context, value) : 0;
}

static TcStoreStatus offer_judgment(TcTerms *terms, PartCursor *read, TcTerm goal,
                                    TcTerm supplied, TcTerm proof, TcSpelling labels, bool offered,
                                    PremiseScope scope, uint64_t *remaining) {
    TcTerm fact;
    TcStoreStatus status = judgment_fact(terms, read, goal, supplied, scope, remaining, &fact);
    if (status != TC_STORE_READY) return status;
    TcTerm tuple = tc_item(terms, fact, 3);
    TcTerm statement = tc_relation_statement(terms, tc_item(terms, fact, 1), tc_item(terms, fact, 2), tuple);
    if (!statement) return TC_STORE_NO_MEMORY;
    /* A closed argument can have two spellings in an ordinary judgment,
     * e.g. A and (A). Use the caller's spelling only when the two fields
     * have the same table representation. The judgment was asked about the
     * value of the argument. Keep the actual child proof. */
    const TcJudgmentPremises *calls = read->store->program->judgments;
    for (uint32_t i = 3; calls && calls->context && i < tc_length(terms, goal); ++i) {
        TcTerm asked = tc_item(terms, goal, i), given = tc_item(terms, statement, i);
        if (asked == given || !tc_ground(terms, asked)) continue;
        uint32_t a = judged_term(terms, calls, asked, scope.open);
        uint32_t b = judged_term(terms, calls, given, scope.open);
        if (a && b && a != b) {
            status = call_argument(terms, read->store, &asked, true, remaining);
            if (status != TC_STORE_READY) return status;
            a = judged_term(terms, calls, asked, scope.open);
        }
        if (!a || !b) return TC_STORE_NO_MEMORY;
        if (a == b) {
            ContextFrame place = {.parent = statement, .item = i};
            statement = fill(terms, &place, asked);
            if (!statement) return TC_STORE_NO_MEMORY;
        }
    }
    TcPremiseAnswer answer = {.statement = statement, .proof = proof, .spelling = labels};
    status = offered ? TC_STORE_READY : offer_answer(terms, read, goal, answer, 0, scope, remaining);
    if (status == TC_STORE_READY && presents_fields(read->store))
        status = present_tuple(terms, read, goal, tuple, proof, offered, scope, remaining);
    return status;
}

static TcStoreStatus judgment_at(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm input,
                                 PremiseScope scope, uint64_t *remaining) {
    /* A table key denotes the assembled inputs, including any remainders
     * spliced by this substitution. Keep the caller's pattern for replies. */
    TcStoreStatus status = call_argument(terms, read->store, &input, true, remaining);
    if (status != TC_STORE_READY) return status;
    const TcJudgmentPremises *calls = read->store->program->judgments;
    TcPremiseAnswer *items = NULL;
    TcReading asked = {0};
    size_t count = 0;
    /* An old reply can still have fields with a new presentation. */
    bool all = presents_fields(read->store), later = read->store->firing && tc_replies_later(read->store->table);
    TcDecision found = calls->ask(calls->state, input, scope.open, read->names, all ? NULL : read->known, later, &asked,
                                  &items, &count, remaining);
    if (found == TC_DECIDED_DECLINED) return TC_STORE_READY;
    if (found != TC_DECIDED_ADMITTED) {
        if (found == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
        if (!*remaining) return TC_STORE_INTERRUPTED;
        if (read->store->table) tc_premise_unresolved(read->store->table);
        return TC_STORE_READY;
    }
    if (read->store->table && !tc_note_reading(read->store->table, asked)) { free(items); return TC_STORE_NO_MEMORY; }
    if (later) {
        if (count) tc_leave_replies(read->store->table);
        return TC_STORE_READY;
    }
    size_t offered = all ? tc_first_unread(read->known, asked.question) : 0;
    for (size_t i = 0; i < count; ++i) {
        if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
        --*remaining;
        status = offer_judgment(terms, read, goal, items[i].statement, items[i].proof,
                                items[i].spelling, i < offered, scope, remaining);
        if (status == TC_STORE_END) status = TC_STORE_READY;
        if (status != TC_STORE_READY) break;
    }
    free(items);
    return status;
}

static TcStoreStatus step_at(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm input,
                              TcPremiseRelation relation, const TcPremiseAnswer *provided,
                              PremiseScope scope, uint64_t *remaining);

static TcStoreStatus generated_inputs(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm input,
                                      const TcPremiseRelation *relation, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    const ProgramView *program = store->program;
    if (!store->table) return TC_STORE_INTERRUPTED;
    TcOpenScope caller = {scope.open.name, scope.open.count - scope.local.count};
    TcTerm *values = NULL;
    size_t count = 0;
    TcStoreStatus status = tc_premise_values(terms, program, store->table, caller,
                                             goal, read->later,
                                             &values, &count, remaining);
    /* Abstracting an argument may remove the last occurrence of a
     * private name. A proposed function can then leave the premise,
     * even though its result, taken on its own, could not. */
    for (size_t i = 0; i < count && status == TC_STORE_READY && scope.local.count; ++i) {
        if (!values[i] || !tc_has_binding(terms, values[i])) continue;
        for (size_t j = 0; j < scope.local.count; ++j) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
            --*remaining;
            TcTerm bound = tc_binder_capture(terms, &scope.local.name[j].name, 1, values[i]);
            if (!bound) { status = TC_STORE_NO_MEMORY; break; }
            if (tc_item(terms, bound, 1) != values[i]) { values[i] = 0; break; }
        }
    }
    for (size_t i = 0; i < count && status == TC_STORE_READY; ++i) {
        TcTerm source;
        TcDecision offer = tc_diagonal_input(terms, input, TC_LOCAL, store->locals, values, i, &source, remaining);
        if (offer == TC_DECIDED_DECLINED) continue;
        if (offer == TC_DECIDED_NO_MEMORY) { status = TC_STORE_NO_MEMORY; break; }
        if (offer != TC_DECIDED_ADMITTED) { status = TC_STORE_INTERRUPTED; break; }
        status = relation ? step_at(terms, read, goal, source, *relation, NULL, scope, remaining) :
                            judgment_at(terms, read, goal, source, scope, remaining);
        if (status == TC_STORE_END) status = TC_STORE_READY;
    }
    free(values);
    return status;
}

static TcStoreStatus judgment_answers(TcTerms *terms, PartCursor *read, TcTerm goal, PremiseScope scope,
                                      bool *declared, uint64_t *remaining) {
    const TcJudgmentPremises *calls = read->store->program->judgments;
    if (!calls || !calls->request || !calls->ask) return TC_STORE_READY;
    TcTerm input = 0;
    TcDecision status = calls->request(calls->state, goal, &input);
    if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
    if (status != TC_DECIDED_ADMITTED)
        return status == TC_DECIDED_NO_MEMORY ? TC_STORE_NO_MEMORY : TC_STORE_INTERRUPTED;
    *declared = true;
    if (tc_ground(terms, input)) return judgment_at(terms, read, goal, input, scope, remaining);
    return generated_inputs(terms, read, goal, input, NULL, scope, remaining);
}

/* The proof traversal has checked the fact and each child equality.
 * Connect their sources to the tuple in order before using any target. */
static TcStoreStatus replay_tuple(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                  PremiseScope scope, uint64_t *remaining) {
    if (read->store->how->internal != TC_INTERNAL_EQUATIONAL || !tc_form_head(terms, goal, "relation"))
        return TC_STORE_END;
    uint32_t count = tc_length(terms, proof);
    if (count < 3) return TC_STORE_END;
    TcTerm fact = tc_item(terms, proof, 1);
    if (tc_form_head(terms, fact, "judgment")) {
        TcTerm issued = tc_judgment_premise(terms, read->store->program, fact);
        TcStoreStatus check = judgment_fact(terms, read, goal, issued, scope, remaining, &fact);
        if (check != TC_STORE_READY) return check;
    }
    if (!tc_form_head(terms, fact, "fact") || tc_length(terms, fact) != 4) return TC_STORE_END;
    TcTerm name = tc_item(terms, fact, 1), sorts = tc_item(terms, goal, 2), original = tc_item(terms, fact, 3);
    if (name != tc_item(terms, goal, 1) || !tc_same_signature(terms, tc_item(terms, fact, 2), sorts) ||
        tc_length(terms, original) != count - 1 || tc_length(terms, sorts) != count - 1) return TC_STORE_END;
    TcTerm *values = calloc(count - 1, sizeof(*values));
    if (!values) return TC_STORE_NO_MEMORY;
    values[0] = tc_item(terms, original, 0);
    TcStoreStatus status = TC_STORE_END;
    for (uint32_t i = 1; i < count - 1; ++i) {
        if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
        --*remaining;
        TcTerm claim;
        TcDecision open = tc_open_premise_proof(terms, tc_item(terms, proof, i + 1), scope.open, &claim);
        if (open != TC_DECIDED_ADMITTED) {
            if (open != TC_DECIDED_DECLINED) status = TC_STORE_NO_MEMORY;
            goto done;
        }
        TcGoal eq;
        if (!tc_decode_proof_goal(terms, claim, &eq) || eq.step ||
            eq.sort != tc_sort_form(terms, tc_item(terms, sorts, i)) ||
            eq.target_sort != eq.sort || eq.source != tc_item(terms, original, i)) goto done;
        values[i] = eq.target;
    }
    TcTerm tuple = tc_expression(terms, values, count - 1);
    TcPremiseAnswer answer = {.statement = tuple ? tc_relation_statement(terms, name, sorts, tuple) : 0,
                              .proof = proof};
    status = offer_answer(terms, read, goal, answer, 0, scope, remaining);
done:
    free(values);
    return status;
}

static TcStoreStatus replay_answer(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                    PremiseScope scope, uint64_t *remaining) {
    TcTerm statement;
    TcPremiseRelation relation;
    bool transition = tc_transition_premise(terms, goal, &relation);
    if (tc_form_head(terms, proof, "presented-fact"))
        return replay_tuple(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, proof, "fact") && tc_length(terms, proof) == 4) {
        TcTerm sorts = tc_item(terms, goal, 2);
        if (transition || !tc_same_signature(terms, tc_item(terms, proof, 2), sorts)) return TC_STORE_END;
        statement = tc_relation_statement(terms, tc_item(terms, proof, 1), sorts, tc_item(terms, proof, 3));
    } else {
        if (!transition) return TC_STORE_END;
        /* A checked child supplies both endpoints. The ordinary firing
         * matcher unifies them with the caller together, including any
         * existential variables in the input. */
        TcTerm fields[4];
        TcTerm claim, child = checked_child(read->store, proof);
        if (relation == TC_REACHABILITY) {
            TcDecision status = tc_open_premise_proof(terms, child, scope.open, &claim);
            if (status != TC_DECIDED_ADMITTED)
                return status == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
            TcGoal path;
            if (!tc_decode_proof_goal(terms, claim, &path) || !path.path) return TC_STORE_END;
            fields[0] = tc_item(terms, goal, 0);
            fields[1] = tc_item(terms, claim, 1);
            fields[2] = path.source;
            fields[3] = path.target;
        } else {
            TcStoreStatus status = cited_step(terms, child, scope.open, &claim);
            if (status != TC_STORE_READY) return status;
            for (uint32_t i = 0; i < 4; ++i) fields[i] = tc_item(terms, claim, i);
        }
        statement = tc_expression(terms, fields, 4);
    }
    TcPremiseAnswer answer = {.statement = statement, .proof = proof};
    if (transition && relation == TC_STEP_EDGE && read->store->how->internal == TC_INTERNAL_PRESENTED)
        return step_answers(terms, read, goal, relation, &answer, scope, remaining);
    return transition ? offer_transition(terms, read, goal, answer, scope, remaining) :
        offer_answer(terms, read, goal, answer, 0, scope, remaining);
}

static TcStoreStatus premise_input(TcTerms *terms, PartStore *store, TcTerm *input, uint64_t *remaining) {
    if (!tc_ground(terms, *input)) {
        if (store->table) tc_premise_unresolved(store->table);
        return TC_STORE_END;
    }
    if (!tc_has_binding(terms, *input)) return TC_STORE_READY;
    uint32_t unknowns = 0;
    TcScopedVerdict status = tc_scoped_request(terms, TC_SCOPED_NORMALIZE, *input, 0, 0,
                                               input, &unknowns, remaining);
    if (status == TC_SCOPED_ADMITTED) return TC_STORE_READY;
    if (status == TC_SCOPED_NO_MEMORY) return TC_STORE_NO_MEMORY;
    return status == TC_SCOPED_UNDECIDED || status == TC_SCOPED_EXHAUSTED
        ? TC_STORE_INTERRUPTED : TC_STORE_END;
}

static TcStoreStatus project_step_answer(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm *fields,
                                          TcRelationEndpoint output, TcTerm result, TcTerm proof, uint32_t height,
                                          PremiseScope scope, uint64_t *remaining) {
    if (output.head && (tc_length(terms, result) != output.count + 1 ||
                        tc_item(terms, result, 0) != output.head)) return TC_STORE_READY;
    uint32_t length = tc_length(terms, goal);
    for (uint32_t i = 0; i < length; ++i) fields[i] = tc_item(terms, goal, i);
    for (uint32_t i = 0; i < output.count; ++i) {
        uint32_t position = tc_relation_position(terms, output, i);
        fields[3 + position] = output.head ? tc_item(terms, result, 1 + i) : result;
    }
    TcTerm statement = tc_expression(terms, fields, length);
    uint32_t port = output.count == 1 ? 3 + tc_relation_position(terms, output, 0) : 0;
    TcPremiseAnswer projected = {.statement = statement, .proof = proof, .height = height};
    return offer_answer(terms, read, goal, projected, port, scope, remaining);
}

/* A relation whose tuples are the projections of a declared typed step.
 * Both callers and replay pack their inputs by the same declaration. */
static TcStoreStatus step_relation_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm definition,
                                            TcTerm proof, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcRelationEndpoint input, output;
    if (!tc_relation_endpoint(terms, tc_item(terms, definition, 3), &input) ||
        !tc_relation_endpoint(terms, tc_item(terms, definition, 4), &output)) return TC_STORE_END;
    uint32_t width = tc_length(terms, goal);
    TcTerm local[8];
    TcTerm *fields = width <= 8 ? local : calloc(width, sizeof(*fields));
    if (!fields) return TC_STORE_NO_MEMORY;
    fields[0] = input.head;
    for (uint32_t i = 0; i < input.count; ++i)
        fields[1 + i] = tc_item(terms, goal, 3 + tc_relation_position(terms, input, i));
    TcTerm request = input.head ? tc_expression(terms, fields, input.count + 1) : fields[1];
    TcStoreStatus status = request ? premise_input(terms, store, &request, remaining) : TC_STORE_NO_MEMORY;
    if (status != TC_STORE_READY) goto done;
    if (proof) {
        TcTerm claim, source_sort, target_sort;
        status = cited_step(terms, checked_child(store, proof), scope.open, &claim);
        if (status != TC_STORE_READY) goto done;
        if (!tc_decode_endpoint_sorts(terms, tc_item(terms, claim, 1), &source_sort, &target_sort) ||
            source_sort != input.sort || target_sort != output.sort ||
            tc_item(terms, claim, 2) != request) {
            status = TC_STORE_END;
            goto done;
        }
        status = project_step_answer(terms, read, goal, fields, output, tc_item(terms, claim, 3),
                                     proof, 0, scope, remaining);
    } else if (store->table) {
        size_t asked, count;
        status = tc_premise_request(terms, store->table, input.sort, request, scope.open, TC_STEP_EDGE,
                                    store->how->internal, &asked, &count);
        size_t i = status == TC_STORE_READY ? tc_first_unread(read->known, tc_step_question(asked)) : 0;
        for (; status == TC_STORE_READY && i < count; ++i) {
            TcPremiseAnswer answer = tc_premise_answer(terms, store->table, asked, i, scope.open, tc_spelling(terms, request));
            if (!answer.statement) { status = TC_STORE_NO_MEMORY; break; }
            if (answer.sort != output.sort) continue;
            status = project_step_answer(terms, read, goal, fields, output, tc_item(terms, answer.statement, 3),
                                          answer.proof, answer.height, scope, remaining);
        }
    } else status = TC_STORE_INTERRUPTED;
done:
    if (fields != local) free(fields);
    return status;
}

static TcStoreStatus premise_collection(TcTerms *terms, PartStore *store, TcTerm sort, TcTerm *value,
                                        TcOpenScope scope, uint64_t *remaining) {
    TcStoreStatus status = premise_input(terms, store, value, remaining);
    if (status != TC_STORE_READY) return status;
    sort = tc_sort_form(terms, sort);
    if (!sort) return TC_STORE_NO_MEMORY;
    TcTerm unknown;
    TcDecision formed = tc_unknown_sort(terms, store->program, *value, &unknown, remaining);
    if (formed != TC_DECIDED_ADMITTED)
        return formed == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
    if (!tc_length(terms, *value)) return TC_STORE_END;
    TcTerm actual = unknown ? unknown : tc_item(terms, *value, 0);
    TcCollectionKind kind = tc_builtin_collection_kind(terms, sort);
    if (!tc_ground(terms, sort) && (!kind || kind == tc_builtin_collection_kind(terms, actual))) return open_sort(store);
    if (tc_length(terms, sort) != 2 || !kind || !tc_same_sort(terms, actual, sort)) return TC_STORE_END;
    ProgramView algebra = *store->program;
    algebra.cancellation = (TcCancellation){0};
    formed = tc_normalize_value(terms, *value, true, &algebra, value, remaining);
    if (formed == TC_DECIDED_ADMITTED)
        formed = tc_unknown_sort(terms, store->program, *value, &unknown, remaining);
    if (formed == TC_DECIDED_ADMITTED && unknown) {
        /* The caller reads the items, here the one unknown rest. */
        TcTerm rest[] = {tc_symbol(terms, "@rest", 5), *value};
        TcTerm items[] = {unknown, tc_expression(terms, rest, 2)};
        *value = items[1] ? tc_expression(terms, items, 2) : 0;
        if (!*value) return TC_STORE_NO_MEMORY;
    }
    if (formed == TC_DECIDED_ADMITTED)
        formed = tc_formed_in(terms, store->program, *value, sort, scope, remaining);
    if (formed == TC_DECIDED_ADMITTED) return TC_STORE_READY;
    if (formed == TC_DECIDED_DECLINED) return TC_STORE_END;
    return formed == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
}

static TcStoreStatus member_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     PremiseScope scope, uint64_t *remaining) {
    if (read->again) return TC_STORE_READY;
    TcTerm sorts = tc_item(terms, goal, 2), input = tc_item(terms, goal, 3), whole = input;
    TcStoreStatus status = premise_collection(terms, read->store, tc_item(terms, sorts, 1), &whole,
                                                scope.open, remaining);
    if (status != TC_STORE_READY) return status;
    uint32_t first = 1, end = tc_length(terms, whole);
    if (proof) {
        if (!tc_form_head(terms, proof, "member-proof") || tc_length(terms, proof) != 2) return TC_STORE_END;
        TcTerm selected = tc_item(terms, proof, 1);
        if (tc_kind(terms, selected) != TC_INTEGER) return TC_STORE_END;
        int64_t index = tc_value(terms, selected);
        if (index < 0 || (uint64_t)index >= end - 1) return TC_STORE_END;
        first = (uint32_t)index + 1;
        end = first + 1;
    }
    TcTerm head = tc_symbol(terms, "relation", 8);
    TcTerm name = tc_item(terms, goal, 1);
    bool reading = read->store->read && read->store->read->citation;
    TcTerm carrier = reading ? tc_close_premise_scope(terms, whole, scope.open) : 0;
    if (reading && !carrier) return TC_STORE_NO_MEMORY;
    for (uint32_t i = first; i < end; ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        if (tc_form_head(terms, tc_item(terms, whole, i), "@rest")) {
            /* It can have members that nobody has named. */
            if (read->store->table) tc_premise_unresolved(read->store->table);
            continue;
        }
        TcTerm fields[] = {head, name, sorts, input, tc_item(terms, whole, i)};
        TcPremiseAnswer answer = {.statement = tc_expression(terms, fields, 5), .proof = proof};
        if (carrier) {
            TcTerm cited[] = {tc_symbol(terms, "member-at", 9), carrier, tc_integer(terms, i - 1)};
            answer.proof = tc_expression(terms, cited, 3);
            if (!answer.proof) return TC_STORE_NO_MEMORY;
        } else if (!proof && read->store->witness) {
            TcTerm cited[] = {tc_symbol(terms, "member-proof", 12), tc_integer(terms, i - 1)};
            answer.proof = tc_expression(terms, cited, 2);
            if (!answer.proof) return TC_STORE_NO_MEMORY;
        }
        /* The input already is the requested collection. Only the member
         * pattern can select a new view. */
        status = offer_answer(terms, read, goal, answer, 4, scope, remaining);
        if (status != TC_STORE_READY) return status;
    }
    return TC_STORE_READY;
}

static TcStoreStatus guard_answer(PartCursor *read, TcTerm subject, TcTerm proof, uint32_t height) {
    if (read->count == read->capacity) {
        if (read->capacity > SIZE_MAX / 2 / sizeof(*read->answers)) return TC_STORE_NO_MEMORY;
        size_t capacity = read->capacity ? 2 * read->capacity : 1;
        TcPremiseAnswer *items = realloc(read->answers, capacity * sizeof(*items));
        if (!items) return TC_STORE_NO_MEMORY;
        read->answers = items;
        read->capacity = capacity;
    }
    read->answers[read->count++] = (TcPremiseAnswer){.statement = subject, .proof = proof, .height = height};
    read->keeps_bindings = true;
    return TC_STORE_READY;
}

#include "tcalc_domains.inc"

static TcStoreStatus inhabitant_answer(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                        PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sort = tc_item(terms, goal, 1), value = 0;
    TcDecision status;
    if (proof) {
        if (!tc_form_head(terms, proof, "inhabitant") || tc_length(terms, proof) != 2)
            return TC_STORE_END;
        status = tc_open_premise_proof(terms, tc_item(terms, proof, 1), scope.open, &value);
        if (status == TC_DECIDED_ADMITTED)
            status = tc_inhabitant_formed(terms, store->program, value, sort, scope.open, remaining);
    } else {
        TcStoreStatus search = domain_search(terms, store->program, sort, scope.open, &value, remaining);
        if (search != TC_STORE_READY) return search;
        /* Any value chosen by the signature search owes the same
         * formation judgment as a supplied or enumerated witness. */
        status = value ? tc_inhabitant_formed(terms, store->program, value, sort, scope.open, remaining) :
                         TC_DECIDED_DECLINED;
        if (status == TC_DECIDED_DECLINED || (status == TC_DECIDED_INTERRUPTED && *remaining))
            status = tc_inhabitant(terms, store->program, store->table, scope.open, sort, &value, remaining);
        if (status == TC_DECIDED_ADMITTED && store->witness) {
            TcTerm marker[] = {tc_symbol(terms, "inhabitant", 10), tc_close_premise_scope(terms, value, scope.open)};
            proof = marker[0] && marker[1] ? tc_expression(terms, marker, 2) : 0;
            if (!proof) return TC_STORE_NO_MEMORY;
        }
    }
    if (status == TC_DECIDED_DECLINED) return TC_STORE_END;
    if (status == TC_DECIDED_INTERRUPTED) return TC_STORE_INTERRUPTED;
    if (status != TC_DECIDED_ADMITTED) return TC_STORE_NO_MEMORY;
    return guard_answer(read, value, proof, 0);
}

static TcStoreStatus offer_inhabitant(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm value, TcTerm proof,
                                      PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sort = tc_item(terms, goal, 1);
    TcDecision formed = tc_inhabitant_formed(terms, store->program, value, sort, scope.open, remaining);
    if (formed == TC_DECIDED_DECLINED) return TC_STORE_END;
    if (formed == TC_DECIDED_INTERRUPTED) return TC_STORE_INTERRUPTED;
    if (formed != TC_DECIDED_ADMITTED) return TC_STORE_NO_MEMORY;
    if (!proof && store->witness) {
        TcTerm marker[] = {tc_symbol(terms, "inhabitant", 10), tc_close_premise_scope(terms, value, scope.open)};
        proof = marker[0] && marker[1] ? tc_expression(terms, marker, 2) : 0;
        if (!proof) return TC_STORE_NO_MEMORY;
    }
    if (tc_ground(terms, tc_item(terms, goal, 2))) return guard_answer(read, value, proof, 0);
    TcTerm fields[] = {tc_item(terms, goal, 0), sort, value};
    TcPremiseAnswer answer = {.statement = tc_expression(terms, fields, 3), .proof = proof};
    return offer_concrete(terms, read, goal, answer, 2, scope, remaining);
}

/* A parameter that only the result of a rule names stands for every
 * value of its sort. Offer the values in rounds, as for the open input
 * of a call. A finite prefix alone never proves completeness. */
static TcStoreStatus inhabitant_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                        PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm value = tc_item(terms, goal, 2);
    bool given = tc_ground(terms, value);
    if (given) {
        TcStoreStatus status = premise_input(terms, store, &value, remaining);
        if (status != TC_STORE_READY) return status;
    }
    if (proof) {
        TcTerm cited;
        if (!tc_form_head(terms, proof, "inhabitant") || tc_length(terms, proof) != 2) return TC_STORE_END;
        TcDecision open = tc_open_premise_proof(terms, tc_item(terms, proof, 1), scope.open, &cited);
        if (open != TC_DECIDED_ADMITTED) return open == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
        return given && cited != value ? TC_STORE_END :
            offer_inhabitant(terms, read, goal, cited, proof, scope, remaining);
    }
    if (given) return offer_inhabitant(terms, read, goal, value, 0, scope, remaining);
    if (!store->table) return TC_STORE_INTERRUPTED;
    TcStoreStatus search = domain_search(terms, store->program, tc_item(terms, goal, 1),
                                         scope.open, NULL, remaining);
    if (search != TC_STORE_READY) return search;
    TcOpenScope caller = {scope.open.name, scope.open.count - scope.local.count};
    TcTerm *values = NULL;
    size_t count = 0;
    TcStoreStatus status = tc_premise_values(terms, store->program, store->table, caller, goal, read->later,
                                             &values, &count, remaining);
    for (size_t i = read->generated; i < count && status == TC_STORE_READY; ++i) {
        if (!values[i]) continue;
        status = offer_inhabitant(terms, read, goal, values[i], 0, scope, remaining);
        if (status == TC_STORE_END || (status == TC_STORE_INTERRUPTED && *remaining)) status = TC_STORE_READY;
    }
    if (count > read->generated) read->generated = count;
    free(values);
    return status;
}

static TcStoreStatus freshness_answer(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                       PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    if (proof && (!tc_form_head(terms, proof, "fresh-proof") || tc_length(terms, proof) != 1))
        return TC_STORE_END;
    TcTerm sort = tc_item(terms, goal, 1), name = tc_item(terms, goal, 2), subject = tc_item(terms, goal, 3);
    TcStoreStatus status = premise_input(terms, store, &name, remaining);
    if (status != TC_STORE_READY) return status;
    bool literal = tc_form_head(terms, goal, "fresh-literal");
    /* A captured remainder stands for its members at this occurrence. */
    status = call_argument(terms, store, &subject, true, remaining);
    if (status != TC_STORE_READY) return status;
    TcDecision fresh = tc_fresh_in(terms, store->program, name, literal, subject, sort, scope.open, remaining);
    if (fresh == TC_DECIDED_DECLINED) return TC_STORE_END;
    if (fresh == TC_DECIDED_INTERRUPTED) return TC_STORE_INTERRUPTED;
    if (fresh != TC_DECIDED_ADMITTED) return TC_STORE_NO_MEMORY;
    if (store->witness && !proof) {
        TcTerm marker = tc_symbol(terms, "fresh-proof", 11);
        proof = tc_expression(terms, &marker, 1);
        if (!proof) return TC_STORE_NO_MEMORY;
    }
    return guard_answer(read, subject, proof, 0);
}

/* Quantified bodies have private assignments. Check a proposed answer
 * in a new matcher frame and discard that frame on return. */
static TcDecision member_matches(TcTerms *terms, PartStore *store, TcTerm goal, TcTerm answer,
                                  uint64_t *remaining) {
    PartStore checking = {.part = answer, .checking = true};
    TcStoreOps ops = {.store = &checking, .open = part_open, .next = part_next, .close = part_close,
                      .import = part_import, .commit = part_commit};
    TcStoredRule rule = {.takes = 1, .locals = store->locals};
    ProgramView proof = *store->program;
    proof.rule = &rule;
    proof.rules = 1;
    proof.index = NULL;
    proof.term = &goal;
    proof.terms = 1;
    uint64_t count;
    return tc_find_firings_in_view(terms, &proof, 0, store->how, &ops, false, &count, remaining, NULL);
}

/* Several premises about one member are the premises of a rule that takes
 * and makes nothing. A value found by one is used by the next. Each firing
 * is an answer, and it cites the evidence of its premises. */
static TcStoreStatus member_premises(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     PremiseScope scope, uint64_t *remaining) {
    const PartStore *caller = read->store;
    uint32_t reads = tc_length(terms, goal) - 1;
    if (proof && (!tc_form_head(terms, proof, "premises") || tc_length(terms, proof) != reads + 1))
        return TC_STORE_END;
    TcTerm nothing = tc_expression(terms, NULL, 0);
    TcTerm *term = calloc((size_t)reads + 2, sizeof(*term)), *written = calloc((size_t)reads + 1, sizeof(*written));
    TcPremiseAnswer *selected = calloc(reads, sizeof(*selected));
    if (!nothing || !term || !written || !selected) {
        free(term);
        free(written);
        free(selected);
        return TC_STORE_NO_MEMORY;
    }
    bool same = tc_form_head(terms, read->pattern, "when") && tc_length(terms, read->pattern) == reads + 1;
    term[0] = written[0] = term[reads + 1] = nothing;
    for (uint32_t i = 1; i <= reads; ++i) {
        term[i] = tc_item(terms, goal, i);
        written[i] = same ? tc_item(terms, read->pattern, i) : term[i];
    }
    PartStore store = {.part = nothing, .selected = selected, .reads = reads, .program = caller->program,
                       .table = caller->table, .scope = scope.open, .replay = proof, .how = caller->how,
                       .locals = caller->locals, .witness = caller->witness, .read = caller->read,
                       .patterns = written};
    TcStoreOps ops = {.store = &store, .open = part_open, .next = part_next, .close = part_close,
                      .import = part_import, .commit = part_commit};
    TcStoredRule rule = {.takes = 1, .reads = reads, .makes = 1, .locals = caller->locals};
    ProgramView about = *caller->program;
    about.rule = &rule;
    about.rules = 1;
    about.index = NULL;
    about.term = term;
    about.terms = (size_t)reads + 2;
    uint64_t count;
    TcDecision found = tc_find_firings_in_view(terms, &about, 0, caller->how, &ops, true, &count, remaining, NULL);
    TcStoreStatus status = found == TC_DECIDED_NO_MEMORY || found == TC_DECIDED_HOST_ERROR ||
        found == TC_DECIDED_INVALIDATED ? TC_STORE_NO_MEMORY :
        store.produced ? TC_STORE_READY : found == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_END;
    for (size_t i = 0; status == TC_STORE_READY && i < store.produced; ++i) {
        TcTerm *product = store.products + i * ((size_t)reads + PRODUCT_PREMISES), citation = proof;
        if (caller->witness) {
            TcTerm *evidence = product + PRODUCT_PREMISES - 1;
            uint32_t height = (uint32_t)product[PRODUCT_HEIGHT];
            evidence[0] = tc_symbol(terms, "premises", 8);
            citation = tc_expression(terms, evidence, reads + 1);
            status = citation ? guard_answer(read, goal, citation, height) : TC_STORE_NO_MEMORY;
        } else status = guard_answer(read, goal, citation, (uint32_t)product[PRODUCT_HEIGHT]);
    }
    /* Other proofs of the same premises can still be missing. */
    if (status == TC_STORE_READY && found == TC_DECIDED_INTERRUPTED && caller->table) tc_premise_unresolved(caller->table);
    free(store.products);
    free(selected);
    free(written);
    free(term);
    return status;
}

static TcStoreStatus each_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                   PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sort = tc_item(terms, goal, 1), value = tc_item(terms, goal, 2), body = tc_item(terms, goal, 3);
    TcStoreStatus status = premise_collection(terms, store, sort, &value, scope.open, remaining);
    if (status != TC_STORE_READY) return status;
    if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_length(terms, body) != 2) return TC_STORE_END;
    uint32_t fields = tc_length(terms, value);
    for (uint32_t i = 1; i < fields; ++i)
        if (tc_form_head(terms, tc_item(terms, value, i), "@rest")) {
            /* Nothing can be shown about each member of an unknown rest. */
            if (store->table) tc_premise_unresolved(store->table);
            return TC_STORE_END;
        }
    if (proof && (!tc_form_head(terms, proof, "each-proof") || tc_length(terms, proof) != fields))
        return TC_STORE_END;
    TcTerm inside = tc_item(terms, body, 1);
    if (!proof && tc_form_head(terms, inside, "when") && rigid_freshness(terms, store->program)) {
        status = each_freshness(terms, store->program, value, inside, remaining);
        if (status != TC_STORE_READY) return status;
    }
    uint32_t extra = store->read && store->read->citation;
    if (extra && fields == UINT32_MAX) return TC_STORE_NO_MEMORY;
    uint32_t height = 0;
    bool all = store->program->proof_alternatives && store->witness && !proof;
    PartCursor *choices = all ? calloc(fields, sizeof(*choices)) : NULL;
    TcBinder *binder = tc_binder_new(terms);
    TcTerm *evidence = store->witness ? calloc(fields + extra, sizeof(*evidence)) : NULL;
    if (!binder || (store->witness && !evidence) || (all && !choices)) {
        tc_binder_free(binder);
        free(evidence);
        free(choices);
        return TC_STORE_NO_MEMORY;
    }
    if (evidence) {
        if (extra) {
            evidence[0] = tc_symbol(terms, "each-at", 7);
            evidence[1] = tc_close_premise_scope(terms, value, scope.open);
            if (!evidence[1]) status = TC_STORE_NO_MEMORY;
        } else evidence[0] = tc_symbol(terms, "each-proof", 10);
        if (!evidence[0]) status = TC_STORE_NO_MEMORY;
    }
    for (uint32_t i = 1; i < fields && status == TC_STORE_READY; ++i) {
        if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
        --*remaining;
        TcTerm member = tc_binder_substitute(binder, tc_item(terms, body, 1), tc_item(terms, value, i));
        if (!member) { status = TC_STORE_NO_MEMORY; break; }
        PartCursor proposed = {.store = store, .end = TC_STORE_END};
        if (read->pattern && tc_form_head(terms, read->pattern, "each") &&
            tc_length(terms, read->pattern) == 4) {
            TcTerm written = tc_item(terms, read->pattern, 3);
            if (tc_binder_tag(terms, written) == TC_BINDER_LAMBDA && tc_length(terms, written) == 2)
                proposed.pattern = tc_item(terms, written, 1);
        }
        TcTerm cited = proof ? tc_item(terms, proof, i) : 0;
        status = premise_answers(terms, &proposed, member, cited, scope.open, remaining);
        size_t kept = 0;
        for (size_t j = 0; status == TC_STORE_READY && j < proposed.count; ++j) {
            TcDecision matched = proposed.keeps_bindings ? TC_DECIDED_ADMITTED :
                member_matches(terms, store, member, proposed.answers[j].statement, remaining);
            if (matched == TC_DECIDED_DECLINED) continue;
            if (matched != TC_DECIDED_ADMITTED) {
                status = matched == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
                break;
            }
            if (evidence) evidence[i + extra] = proposed.answers[j].proof;
            if (!all) height = include_height(height, proposed.answers[j]);
            size_t k = 0;
            while (k < kept && proposed.answers[k].proof != proposed.answers[j].proof) ++k;
            if (k == kept) proposed.answers[kept++] = proposed.answers[j];
            if (!all) break;
        }
        if (status == TC_STORE_READY && !kept) status = proposed.end;
        if (choices) {
            proposed.count = kept;
            choices[i] = proposed;
        } else free(proposed.answers);
    }
    /* A repeated member gives a new premise position. Its local
     * choices are independent of every preceding position. */
    while (status == TC_STORE_READY) {
        if (choices) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; break; }
            --*remaining;
            height = 0;
            for (uint32_t j = 1; j < fields; ++j) {
                TcPremiseAnswer selected = choices[j].answers[choices[j].next];
                evidence[j + extra] = selected.proof;
                height = include_height(height, selected);
            }
        }
        TcTerm receipt = evidence ? tc_expression(terms, evidence, fields + extra) : proof;
        status = !evidence || receipt ? guard_answer(read, value, receipt, height) : TC_STORE_NO_MEMORY;
        if (!choices) break;
        uint32_t j = fields;
        while (--j && ++choices[j].next == choices[j].count) choices[j].next = 0;
        if (!j) break;
    }
    if (choices) {
        for (uint32_t i = 1; i < fields; ++i) free(choices[i].answers);
        free(choices);
    }
    free(evidence);
    tc_binder_free(binder);
    return status;
}

static TcStoreStatus premise_answers_in(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                        PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    if (tc_form_head(terms, proof, "matched")) {
        if (tc_length(terms, proof) != 3 ||
            (!tc_transition_premise(terms, goal, NULL) && !tc_form_head(terms, goal, "relation") &&
             !tc_form_head(terms, goal, "inhabited")))
            return TC_STORE_END;
        read->choices = tc_item(terms, proof, 1);
        if (!tc_form_head(terms, read->choices, "choose")) return TC_STORE_END;
        proof = tc_item(terms, proof, 2);
    }
    if (proof && store->how->internal == TC_INTERNAL_PRESENTED &&
        (tc_form_head(terms, goal, "relation") || tc_form_head(terms, goal, "step"))) {
        if (!tc_form_head(terms, proof, "listed") || tc_length(terms, proof) != 3) return TC_STORE_END;
        uint32_t ports = tc_form_head(terms, goal, "step") ? 2 : tc_length(terms, goal) - 3;
        read->positions = tc_item(terms, proof, 1);
        if (!tc_form_head(terms, read->positions, "positions") ||
            tc_length(terms, read->positions) != ports + 1) return TC_STORE_END;
        proof = tc_item(terms, proof, 2);
    }
    if (proof && tc_form_head(terms, proof, "hypothesis"))
        return offer_hypothesis(terms, read, goal, proof, scope, remaining);
    if (!proof && store->program->proof_assumptions && !read->again) {
        uint32_t count = tc_length(terms, store->program->proof_assumptions);
        for (uint32_t i = 1; i < count; ++i) {
            if (!*remaining) return TC_STORE_INTERRUPTED;
            --*remaining;
            TcTerm fields[] = {tc_symbol(terms, "hypothesis", 10), tc_integer(terms, i)};
            TcTerm citation = tc_expression(terms, fields, 2);
            if (!citation) return TC_STORE_NO_MEMORY;
            TcStoreStatus status = offer_hypothesis(terms, read, goal, citation, scope, remaining);
            if (status != TC_STORE_READY || read->keeps_bindings) return status;
        }
    }
    /* An explicit assumption may supply this domain in an open proof. */
    if (tc_form_head(terms, goal, "inhabited") && tc_length(terms, goal) == 2)
        return inhabitant_answer(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, goal, "inhabited") && tc_length(terms, goal) == 3)
        return inhabitant_answers(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, goal, "each") && tc_length(terms, goal) == 4)
        return each_answers(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, goal, "when")) return member_premises(terms, read, goal, proof, scope, remaining);
    if (tc_length(terms, goal) == 4 &&
        (tc_form_head(terms, goal, "fresh") || tc_form_head(terms, goal, "fresh-literal")))
        return freshness_answer(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, goal, "relation") && tc_length(terms, goal) >= 3) {
        TcTerm table = tc_relation_table(terms, store->program, tc_item(terms, goal, 1), tc_item(terms, goal, 2));
        bool provided = false;
        if (proof && tc_form_head(terms, proof, "judgment")) {
            TcTerm issued = tc_judgment_premise(terms, store->program, proof);
            return offer_judgment(terms, read, goal, issued, proof, 0, false, scope, remaining);
        }
        if (proof && tc_form_head(terms, proof, "presented-fact"))
            return replay_tuple(terms, read, goal, proof, scope, remaining);
        if (!proof) {
            TcStoreStatus status = judgment_answers(terms, read, goal, scope, &provided, remaining);
            if (status != TC_STORE_READY) return status;
        }
        if (!table) {
            if (!provided && !proof && store->table) tc_premise_unresolved(store->table);
            return read->count ? TC_STORE_READY : TC_STORE_END;
        }
        if (tc_form_head(terms, table, "collection-members"))
            return member_answers(terms, read, goal, proof, scope, remaining);
        if (tc_form_head(terms, table, "relation-step"))
            return step_relation_answers(terms, read, goal, table, proof, scope, remaining);
        /* A list of facts licenses each listed witness. Further answers
         * can arrive, so exhausting the list cannot establish absence. */
        if (!proof && tc_form_head(terms, table, "relation-facts")) {
            if (!store->table) return TC_STORE_INTERRUPTED;
            tc_premise_unresolved(store->table);
        }
        return proof ? replay_answer(terms, read, goal, proof, scope, remaining) :
            relation_answers(terms, read, goal, table, scope, remaining);
    }
    if (proof) return replay_answer(terms, read, goal, proof, scope, remaining);
    if (!store->table) return TC_STORE_INTERRUPTED;
    TcPremiseRelation relation;
    if (!tc_transition_premise(terms, goal, &relation)) {
        tc_premise_unresolved(store->table);
        return TC_STORE_READY;
    }
    return step_answers(terms, read, goal, relation, NULL, scope, remaining);
}

static TcStoreStatus step_at(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm input,
                              TcPremiseRelation relation, const TcPremiseAnswer *provided,
                              PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm source_sort, target_sort;
    if (!tc_decode_endpoint_sorts(terms, tc_item(terms, goal, 1), &source_sort, &target_sort))
        return TC_STORE_END;
    TcStoreStatus status = call_argument(terms, store, &input, true, remaining);
    if (status != TC_STORE_READY) return status;
    if (tc_ground(terms, source_sort)) {
        status = premise_input(terms, store, &source_sort, remaining);
        if (status != TC_STORE_READY) return status;
    } else {
        source_sort = tc_formation_sort(terms, store->program, input, scope.open.name, scope.open.count, remaining);
        if (!source_sort) {
            if (!store->table) return TC_STORE_INTERRUPTED;
            tc_premise_unresolved(store->table);
            return TC_STORE_END;
        }
    }
    if (relation == TC_STEP_EDGE && store->how->internal == TC_INTERNAL_PRESENTED)
        return listed_steps(terms, read, goal, input, source_sort, target_sort, provided, scope, remaining);
    size_t request, count;
    if (scope.open.count > *remaining) { *remaining = 0; return TC_STORE_INTERRUPTED; }
    *remaining -= scope.open.count;
    if (relation == TC_STEP_EDGE && store->how->internal == TC_INTERNAL_EQUATIONAL && store->program->equations)
        relation = TC_MODULO_STEP;
    TcSpelling names = tc_spell_child(terms, read->names, 2);
    TcTerm wanted = tc_item(terms, goal, 3);
    if (relation != TC_STEP_EDGE || !tc_asks_results(store->table) || !tc_ground(terms, wanted)) wanted = 0;
    else {
        status = call_argument(terms, store, &wanted, true, remaining);
        if (status == TC_STORE_END) wanted = 0;
        else if (status != TC_STORE_READY) return status;
    }
    status = tc_request_at(terms, store->table, source_sort, input, wanted, scope.open, relation,
                           store->how->internal, TC_DECLARED_PLACES, names, &request, &count);
    if (status != TC_STORE_READY) return status;
    for (size_t i = tc_first_unread(read->known, tc_step_question(request)); i < count; ++i) {
        TcPremiseAnswer answer = tc_premise_answer(terms, store->table, request, i, scope.open, names);
        if (!answer.statement) return TC_STORE_NO_MEMORY;
        if (tc_ground(terms, target_sort) && !tc_has_binding(terms, target_sort) &&
            answer.sort != target_sort) continue;
        status = offer_transition(terms, read, goal, answer, scope, remaining);
        if (status != TC_STORE_READY) return status;
    }
    return TC_STORE_READY;
}

/* A rigid outer constructor is invariant under substitution. A carrier
 * with a unit or flattening, cancellation, and a permitted inner step
 * can all defeat this test. */
static TcTerm fixed_head(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    if (tc_kind(terms, term) != TC_EXPRESSION || !tc_length(terms, term)) return 0;
    TcTerm head = tc_item(terms, term, 0);
    if (tc_kind(terms, head) != TC_STRING && tc_kind(terms, head) != TC_SYMBOL &&
        !(tc_ground(terms, head) && tc_builtin_collection_kind(terms, head))) return 0;
    if (head == program->cancellation.outer ||
        (tc_flexible_patterns(terms) && !tc_ground(terms, term) &&
         (head == terms->quote_head || head == terms->drop_head))) return 0;
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    return law && (law->flatten || law->unit) ? 0 : head;
}

static bool descends(const ProgramView *program, TcTerm head) {
    for (size_t j = 0; j < program->ports; ++j)
        if (!program->port[j].equational && program->port[j].head == head) return true;
    return false;
}

static bool constant(const TcNode *node) {
    return node->kind == TC_SYMBOL || node->kind == TC_STRING || node->kind == TC_INTEGER;
}

/* The rules to try at a part, in the written order. */
typedef struct {
    const ProgramView *program;
    const TcRuleIndex *index;   /* without one every rule is looked at */
    const uint32_t *number;
    uint32_t count, next;
    bool equational;
} RulesAt;

/* What a left side or a part has outermost. The members of a collection have
 * no places of their own, a cancelled constructor can come and go, and a unit
 * can be written into any part of its carrier. */
static TcHead rule_head(const void *owner, const TcTerms *terms, TcTerm term, bool whole) {
    const TcRuleIndex *index = owner;
    const ProgramView *program = index->program;
    bool applied = tc_kind(terms, term) == TC_EXPRESSION;
    if (applied && (whole || tc_binder_tag(terms, term) != TC_SYNTAX)) return (TcHead){0};
    TcTerm head = applied ? fixed_head(terms, program, term) : term;
    if (!head || !constant(terms->node + head) || head == index->cancelled ||
        tc_collection_law(program->collection, program->collections, head)) return (TcHead){0};
    for (size_t i = 0; i < program->collections; ++i) {
        TcTerm unit = program->collection[i].unit;
        TcTerm shown = unit && tc_kind(terms, unit) == TC_EXPRESSION ? fixed_head(terms, program, unit) : unit;
        if (unit && (!shown || shown == head)) return (TcHead){0};
    }
    const TcNode *node = terms->node + term;
    return applied ? (TcHead){true, head, node->length - 1, {term, 1}} :
        (TcHead){true, term, TC_WHOLE_TERM, {0}};
}

typedef enum {
    TC_PLAN_SINGLE,
    TC_PLAN_JOIN,
    TC_PLAN_GENERAL
} TcCarrierRuleKind;

enum { TC_KEY_MAX_DEPTH = 4, TC_JOIN_MAX_SLOTS = 8 };

typedef enum {
    TC_KEY_CONST,
    TC_KEY_DIRECT,
    TC_KEY_NESTED_CARRIER
} TcKeyMode;

typedef struct {
    TcKeyMode mode;
    TcTerm outer_head;
    uint32_t outer_arity;
    uint8_t outer_len;
    uint16_t outer_path[TC_KEY_MAX_DEPTH];
    TcTerm outer_heads[TC_KEY_MAX_DEPTH];
    uint32_t outer_arities[TC_KEY_MAX_DEPTH];
    uint32_t inner_law_idx;
    TcTerm inner_head;
    uint32_t inner_arity;
    uint8_t inner_len;
    uint16_t inner_path[TC_KEY_MAX_DEPTH];
    TcTerm inner_heads[TC_KEY_MAX_DEPTH];
    uint32_t inner_arities[TC_KEY_MAX_DEPTH];
} TcKeyExtractor;

typedef struct {
    uint32_t rule;
    TcCarrierRuleKind kind;
    bool passes_rest;
    bool allows_cuts;
    bool has_nested_collection_in_lhs;
    bool has_shared_key;
    uint32_t arity;
    TcTerm rest_local;
    TcTerm join_local;
    TcKeyExtractor slot[TC_JOIN_MAX_SLOTS];
} TcCarrierRulePlan;

typedef struct {
    uint32_t law_idx;
    TcTerm head;
    TcCollectionKind kind;
    bool flatten;
    bool allows_cuts;
    bool descend_all;
    bool descend_any;
    TcCarrierRulePlan *rules;
    size_t rule_count;
    size_t general_count;
} TcCarrierPlan;

typedef struct {
    TcConclusions *conclusions;
    TcCarrierPlan *carriers;
    size_t carrier_count;
    uint64_t collections;
} TcRuleLeft;

static bool build_carrier_plans(const TcTerms *terms, const ProgramView *program, TcRuleLeft *left);
static void free_carrier_plans(TcRuleLeft *left);

static void free_left_sides(void *raw) {
    TcRuleLeft *left = raw;
    if (!left) return;
    tc_conclusions_free(left->conclusions);
    free_carrier_plans(left);
    free(left);
}

/* A question does not change the rules, so a view of them keeps their index
 * as constant. Null for a view with other rules, and while memory is refused. */
static const TcRuleIndex *rule_index(const TcTerms *terms, const ProgramView *program) {
    /* Nested argument heads can disappear on substitution. These indexes
     * only know the rigid constructor paths. */
    if (tc_flexible_patterns(terms)) return NULL;
    TcRuleIndex *index = (TcRuleIndex *)program->index;
    if (!index) return NULL;
    index->program = program;
    TcTerm law = index->law;
    if (index->left && index->rules == program->rules && index->collections == program->collections &&
        index->cancelled == law) {
        TcRuleLeft *existing = index->left;
        if (existing->collections != terms->collections) {
            tc_conclusions_forget(existing->conclusions);
            existing->collections = terms->collections;
        }
        return index;
    }
    if (index->left) index->free_left(index->left);
    free(index->open);
    TcRuleLeft *box = calloc(1, sizeof(*box));
    TcConclusions *conclusions = box ? tc_conclusions_new(terms, rule_head, index, true) : NULL;
    bool *open = conclusions ? calloc(program->rules + 1, sizeof(*open)) : NULL;
    if (box) {
        box->conclusions = conclusions;
        box->collections = terms->collections;
    }
    *index = (TcRuleIndex){.left = box, .free_left = free_left_sides, .open = open, .rules = program->rules,
                           .collections = program->collections, .law = law, .cancelled = law, .program = program};
    bool ok = open != NULL;
    for (size_t i = 0; ok && i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (!rule.contextual) continue;
        bool equational = rule.direction != TC_REWRITE;
        TcTerm pattern = rule.takes ? program->term[rule.terms] : 0;
        index->any[equational] = true;
        index->premised[equational] |= rule.reads != 0;
        open[i] = !pattern || !rule_head(index, terms, pattern, false).given;
        ok = tc_conclusions_add(conclusions, equational, pattern, i + 1);
    }
    if (ok) ok = build_carrier_plans(terms, program, box);
    if (ok) return index;
    free_left_sides(box);
    free(open);
    *index = (TcRuleIndex){.law = law};
    return NULL;
}

static RulesAt rules_at(const TcTerms *terms, const ProgramView *program, TcTerm part, bool equational) {
    RulesAt rules = {.program = program, .index = rule_index(terms, program), .equational = equational};
    if (rules.index) {
        const TcRuleLeft *box = rules.index->left;
        rules.number = tc_conclusions_for(box->conclusions, equational, part, &rules.count);
    }
    return rules;
}

/* OPEN tells whether the rule can meet a unit written into the part. */
static bool next_rule(RulesAt *rules, uint32_t *rule, bool *open) {
    if (rules->index) {
        if (rules->next == rules->count) return false;
        *rule = rules->number[rules->next++] - 1;
        *open = rules->index->open[*rule];
        return true;
    }
    const ProgramView *program = rules->program;
    while (rules->next < program->rules) {
        const TcStoredRule *stored = &program->rule[*rule = rules->next++];
        *open = true;
        if (stored->contextual && (stored->direction != TC_REWRITE) == rules->equational) return true;
    }
    return false;
}

/* Every finite proof has a bottom. Close the possible heads of proper
 * steps under their mandatory child steps. Ignoring sorts, arguments,
 * scopes and other guards overestimates this set, which is sufficient
 * to exclude an unseeded cycle. Unknown heads disable the exclusion. */
static TcStoreStatus possible_step(TcTerms *terms, const ProgramView *program, TcTerm head,
                                   uint64_t *remaining) {
    TcTerm *known = calloc(program->rules ? program->rules : 1, sizeof(*known));
    if (!known) return TC_STORE_NO_MEMORY;
    size_t size = 0, prior;
    TcStoreStatus status = TC_STORE_END;
    do {
        prior = size;
        for (size_t i = 0; i < program->rules; ++i) {
            TcStoredRule rule = program->rule[i];
            if (!rule.contextual || rule.direction != TC_REWRITE || rule.takes != 1) continue;
            if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
            --*remaining;
            TcTerm produced = fixed_head(terms, program, program->term[rule.terms]);
            if (!produced) { status = TC_STORE_READY; goto done; }
            size_t k = 0;
            while (k < size && known[k] != produced) ++k;
            if (k < size) continue;
            bool enabled = true;
            for (uint32_t j = 0; j < rule.reads; ++j) {
                TcTerm premise = program->term[rule.terms + 1 + j];
                if (!tc_form_head(terms, premise, "step") || tc_length(terms, premise) != 4) continue;
                TcTerm need = fixed_head(terms, program, tc_item(terms, premise, 2));
                if (!need || descends(program, need)) continue;
                k = 0;
                while (k < size && known[k] != need) ++k;
                if (k == size) { enabled = false; break; }
            }
            if (!enabled) continue;
            if (produced == head) { status = TC_STORE_READY; goto done; }
            known[size++] = produced;
        }
    } while (size != prior);
done:
    free(known);
    return status;
}

/* A premise may determine an argument absent from both fixed endpoints.
 * Join its pattern with a declared ground source in the same assignment
 * as the caller. Only the resulting input is used. Even an unprovable
 * source can suggest a value, but it can never discharge a premise. */
static TcStoreStatus propose_from_children(TcTerms *terms, PartCursor *read, TcTerm goal,
                                           TcStoredRule rule, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    const ProgramView *program = store->program;
    for (uint32_t j = 0; j < rule.reads; ++j) {
        TcTerm premise = program->term[rule.terms + 1 + j];
        if (!tc_form_head(terms, premise, "step") || tc_length(terms, premise) != 4) continue;
        TcTerm child = tc_item(terms, premise, 2);
        if (tc_ground(terms, child)) continue;
        TcTerm join[] = {program->term[rule.terms], child};
        TcTerm against = tc_expression(terms, join, 2);
        if (!against) return TC_STORE_NO_MEMORY;
        TcTerm head = fixed_head(terms, program, child);
        for (size_t i = 0; i < program->rules; ++i) {
            TcStoredRule other = program->rule[i];
            if (!other.contextual || other.direction != TC_REWRITE || other.takes != 1) continue;
            TcTerm source = program->term[other.terms];
            if (!tc_ground(terms, source)) continue;
            TcTerm rigid = fixed_head(terms, program, source);
            if (head && rigid && head != rigid) continue;
            TcTerm pair[] = {tc_item(terms, goal, 2),source};
            TcTerm input = tc_expression(terms, pair, 2), instance;
            if (!input) return TC_STORE_NO_MEMORY;
            TcDecision matched = tc_common_input(terms, input, store->locals, against, rule.locals,
                                                 &instance, remaining);
            if (matched == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
            if (!*remaining) return TC_STORE_INTERRUPTED;
            if (matched != TC_DECIDED_ADMITTED || tc_length(terms, instance) != 2) continue;
            TcStoreStatus status = step_at(terms, read, goal, tc_item(terms, instance, 0), TC_STEP_EDGE,
                                           NULL, scope, remaining);
            if (status != TC_STORE_READY && status != TC_STORE_END) return status;
        }
    }
    return TC_STORE_READY;
}

/* Narrow an open input against the declared sources. Each closed
 * proposal asks for the ordinary typed derivation at that input. Its
 * answer is matched against the original request in the caller's frame.
 * A residual family of inputs must not justify a negative conclusion. */
static TcStoreStatus step_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcPremiseRelation relation,
                                   const TcPremiseAnswer *provided, PremiseScope scope, uint64_t *remaining) {
    TcTerm input = tc_item(terms, goal, 2);
    if (tc_ground(terms, input))
        return step_at(terms, read, goal, input, relation, provided, scope, remaining);
    PartStore *store = read->store;
    if (!store->table && !provided) return TC_STORE_INTERRUPTED;
    const ProgramView *program = store->program;
    TcTerm head = fixed_head(terms, program, input);
    bool listed = store->how->internal == TC_INTERNAL_PRESENTED && relation == TC_STEP_EDGE;
    bool open = !head || relation != TC_STEP_EDGE || descends(program, head) || listed ||
                (store->how->internal == TC_INTERNAL_EQUATIONAL && program->equations);
    if (!open && !program->proof_assumptions) {
        TcStoreStatus possible = possible_step(terms, program, head, remaining);
        if (possible != TC_STORE_READY) return possible;
    }
    /* A directed presentation can change the input head. Try the
     * declared sources as well as an unlisted identity. On replay the
     * checked child fixes the actual redex, not its preimage. */
    if (listed) {
        TcTerm listing = store->how->presentations;
        if (!listing) return TC_STORE_INTERRUPTED;
        for (uint32_t j = 2; j < tc_length(terms, listing); ++j) {
            if (!*remaining) return TC_STORE_INTERRUPTED;
            --*remaining;
            TcTerm entry = tc_item(terms, listing, j);
            if (tc_form_head(terms, entry, "scope")) {
                TcDecision opened = tc_open_premise_proof(terms, entry, scope.open, &entry);
                if (opened == TC_DECIDED_DECLINED) continue;
                if (opened != TC_DECIDED_ADMITTED)
                    return opened == TC_DECIDED_NO_MEMORY ? TC_STORE_NO_MEMORY : TC_STORE_INTERRUPTED;
            }
            if (!tc_form_head(terms, entry, "show") || tc_length(terms, entry) < 3)
                return TC_STORE_INTERRUPTED;
            TcStoreStatus status = step_at(terms, read, goal, tc_item(terms, entry, 2),
                                           relation, provided, scope, remaining);
            if (status != TC_STORE_READY && status != TC_STORE_END) return status;
        }
        if (provided)
            return step_at(terms, read, goal, tc_item(terms, provided->statement, 2),
                           relation, provided, scope, remaining);
    }
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (!rule.contextual || rule.direction != TC_REWRITE || rule.takes != 1) continue;
        TcTerm pattern = program->term[rule.terms];
        TcTerm other = fixed_head(terms, program, pattern);
        if (head && other && other != head) continue;
        TcTerm source = pattern;
        if (!tc_ground(terms, pattern)) {
            if (!open) {
                TcDecision positional = tc_positional_patterns(terms, program, input, pattern, remaining);
                if (positional == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
                if (positional == TC_DECIDED_INTERRUPTED) return TC_STORE_INTERRUPTED;
                if (positional == TC_DECIDED_DECLINED) open = true;
            }
            TcDecision matched = tc_common_input(terms, input, store->locals, pattern, rule.locals,
                                                 &source, remaining);
            if (matched == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
            if (matched == TC_DECIDED_INTERRUPTED) {
                if (!*remaining) return TC_STORE_INTERRUPTED;
                open = true;
                /* The requested result may determine a still-open
                 * input. Solve the two equations with the same locals.
                 * The actual step below still checks every condition. */
                if (rule.makes != 1 || relation != TC_STEP_EDGE) continue;
                TcTerm wanted[] = {input, tc_item(terms, goal, 3)};
                TcTerm offered[] = {pattern, program->term[rule.terms + rule.takes + rule.reads + 2 * rule.tells]};
                TcTerm pair = tc_expression(terms, wanted, 2), both = tc_expression(terms, offered, 2);
                if (!pair || !both) return TC_STORE_NO_MEMORY;
                matched = tc_common_input(terms, pair, store->locals, both, rule.locals, &source, remaining);
                if (matched == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
                if (!*remaining) return TC_STORE_INTERRUPTED;
                if (matched != TC_DECIDED_ADMITTED) {
                    if (!provided && matched == TC_DECIDED_INTERRUPTED) {
                        TcStoreStatus status = propose_from_children(terms, read, goal, rule, scope, remaining);
                        if (status != TC_STORE_READY) return status;
                    }
                    continue;
                }
                if (tc_length(terms, source) != 2) return TC_STORE_INTERRUPTED;
                source = tc_item(terms, source, 0);
            }
            if (matched == TC_DECIDED_DECLINED) continue;
        }
        TcStoreStatus status = step_at(terms, read, goal, source, relation, provided, scope, remaining);
        if (status != TC_STORE_READY && status != TC_STORE_END) return status;
    }
    if (!provided && program->proof_suggestions) {
        for (uint64_t i = 0; ; ++i) {
            TcTerm source;
            TcDecision offer = tc_suggested_input(terms, input, store->locals,
                                                   program->proof_suggestions, i, &source, remaining);
            if (offer == TC_DECIDED_DECLINED) break;
            if (offer == TC_DECIDED_NO_MEMORY) return TC_STORE_NO_MEMORY;
            if (offer != TC_DECIDED_ADMITTED) {
                if (!*remaining) return TC_STORE_INTERRUPTED;
                open = true;
                break;
            }
            TcStoreStatus status = step_at(terms, read, goal, source, relation, NULL, scope, remaining);
            if (status != TC_STORE_READY && status != TC_STORE_END) return status;
        }
    }
    if (open && !provided && store->table) {
        return generated_inputs(terms, read, goal, input, &relation, scope, remaining);
    }
    return TC_STORE_READY;
}

static TcStoreStatus premise_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     TcOpenScope ambient, uint64_t *remaining) {
    if (!tc_form_head(terms, goal, "scope"))
        return premise_answers_in(terms, read, goal, proof, (PremiseScope){.open = ambient}, remaining);
    if (!tc_ground(terms, tc_item(terms, goal, 1))) return open_sort(read->store);
    TcSortEntry *names;
    size_t count;
    TcDecision fresh = tc_fresh_proof_scope(terms, goal, &names, &count);
    if (fresh != TC_DECIDED_ADMITTED) return fresh == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    if (count > *remaining) { *remaining = 0; free(names); return TC_STORE_INTERRUPTED; }
    if (read->pattern && tc_form_head(terms, read->pattern, "scope") && tc_length(terms, read->pattern) == 3) {
        read->pattern = tc_item(terms, read->pattern, 2);
        for (size_t j = 0; j < count && tc_binder_tag(terms, read->pattern) == TC_BINDER_LAMBDA &&
             tc_length(terms, read->pattern) == 2; ++j)
            read->pattern = tc_item(terms, read->pattern, 1);
    }
    *remaining -= count;
    if (count > SIZE_MAX / sizeof(*names) - ambient.count) { free(names); return TC_STORE_NO_MEMORY; }
    TcSortEntry *opened = realloc(names, (ambient.count + count) * sizeof(*names));
    if (!opened) { free(names); return TC_STORE_NO_MEMORY; }
    if (ambient.count) {
        memmove(opened + ambient.count, opened, count * sizeof(*opened));
        memcpy(opened, ambient.name, ambient.count * sizeof(*opened));
    }
    PremiseScope scope = {
        .open = {opened, ambient.count + count},
        .local = {opened + ambient.count, count},
        .sorts = tc_item(terms, goal, 1),
    };
    TcTerm body;
    if (read->names) {
        read->names = tc_spell_child(terms, read->names, 2);
        for (size_t i = 0; i < count; ++i) read->names = tc_spell_child(terms, read->names, 1);
    }
    TcDecision opening = tc_open_premise_proof(terms, goal, scope.local, &body);
    TcStoreStatus status = opening == TC_DECIDED_ADMITTED ? premise_answers_in(terms, read, body, proof, scope, remaining) :
        opening == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    free(opened);
    return status;
}

static bool keep_premise(TcTerms *terms, PartCursor *read, const TcReadings *asked, bool generating, bool settled);

/* No other answer can meet a closed premise. One proof of it is enough,
 * unless every proof is asked for. */
static bool settled_premise(const TcTerms *terms, PartCursor *read, TcTerm goal) {
    if (read->store->program->proof_alternatives) return false;
    if (read->keeps_bindings || !tc_ground(terms, goal)) return read->keeps_bindings && read->count;
    for (size_t i = 0; i < read->count; ++i)
        if (read->answers[i].statement == goal) {
            read->answers[0] = read->answers[i];
            read->count = 1;
            return true;
        }
    return false;
}

TcStoreStatus tc_open_firing_cursor(const TcStoreOps *ops, TcTerms *terms, TcTerm goal,
                                    bool premises, uint32_t index, void **cursor, uint64_t *remaining,
                                    bool *keeps_bindings, TcTerm later) {
    if (!premises) return ops->open(ops->store, terms, goal, cursor);
    PartCursor read = {.store = ops->store, .premise = index, .end = TC_STORE_END, .later = later};
    PartStore *store = read.store;
    const WaitingPremise *before = store->again ? &store->firing->premise[store->again - 1] : NULL;
    if (before) {
        store->image.port_names = before->port_names;
        read.again = true;
        read.known = &before->read;
        read.generated = before->generated;
    } else if (later && !store->replay && (tc_form_head(terms, goal, "each") ||
                                    tc_form_head(terms, goal, "inhabited"))) {
        TcStoreStatus possible = necessary_domains(terms, store, later, remaining);
        if (possible != TC_STORE_READY) return possible;
    }
    read.previous = store->image.port_names;
    if (store->replay && store->program->proof_selections)
        read.pattern = store->patterns[index+1];
    if (read.previous && store->patterns && tc_has_binding(terms, goal)) {
        uint64_t small[8];
        uint64_t *prefix = index < 8 ? small : calloc((size_t)index + 1, sizeof *prefix);
        if (!prefix) return TC_STORE_NO_MEMORY;
        prefix[0] = store->part;
        for (uint32_t j = 0; j < index; ++j) prefix[j+1] = store->selected[j].statement;
        TcTerm pattern = store->patterns[index+1];
        read.names = tc_product_spelling(terms, store->patterns, prefix, index + 1, store->locals, 0,
                                         pattern, tc_spelling(terms, pattern), goal, goal, read.previous, NULL, 0);
        if (prefix != small) free(prefix);
        if (terms->failed) return TC_STORE_NO_MEMORY;
    }
    TcTerm proof = read.store->replay ? tc_item(terms, read.store->replay, index + 1) : 0;
    if (store->firing) tc_begin_reading(store->table);
    TcStoreStatus status = premise_answers(terms, &read, goal, proof, read.store->scope, remaining);
    if (store->firing) {
        bool generating;
        const TcReadings *asked = tc_end_reading(store->table, &generating);
        if (status == TC_STORE_READY || status == TC_STORE_END || (status == TC_STORE_INTERRUPTED && *remaining)) {
            bool settled = status != TC_STORE_INTERRUPTED && settled_premise(terms, &read, goal);
            if (!keep_premise(terms, &read, asked, generating, settled)) {
                free(read.answers);
                return TC_STORE_NO_MEMORY;
            }
        }
    }
    if (!read.count || (status != TC_STORE_READY && status != TC_STORE_INTERRUPTED)) {
        free(read.answers);
        return status == TC_STORE_READY ? read.end : status;
    }
    if (status == TC_STORE_INTERRUPTED) read.end = status;
    PartCursor *allocated = malloc(sizeof(*allocated));
    if (!allocated) { free(read.answers); return TC_STORE_NO_MEMORY; }
    *allocated = read;
    *cursor = allocated;
    *keeps_bindings = read.keeps_bindings;
    return TC_STORE_READY;
}

static TcStoreStatus part_next(void *data, TcOccurrence *occurrence) {
    PartCursor *cursor = data;
    if (cursor->next == cursor->count) return cursor->end;
    if (cursor->premise == UINT32_MAX) *occurrence = 1;
    else {
        PartStore *store = cursor->store;
        store->selected[cursor->premise] = cursor->answers[cursor->next];
        store->image.port_names = cursor->previous;
        if (store->firing) {
            store->met[cursor->premise].holds = cursor->keeps_bindings;
            if (store->written > cursor->premise) store->written = cursor->premise;
        }
        *occurrence = (uint64_t)cursor->premise + 2;
    }
    ++cursor->next;
    return TC_STORE_READY;
}

static void part_close(void *data) {
    PartCursor *cursor = data;
    free(cursor->answers);
    free(cursor);
}

static TcStoreStatus part_import(void *data, TcDecideScope *scope, TcTerms *terms,
                                 TcOccurrence occurrence, TcTerm *atom) {
    (void)scope;
    (void)terms;
    PartStore *store = data;
    if (occurrence == 1) *atom = store->part;
    else if (occurrence >= 2 && occurrence - 2 < store->reads) {
        TcPremiseAnswer answer = store->selected[occurrence - 2];
        *atom = answer.statement;
        if (answer.spelling)
            store->image.port_names = tc_spell_cons(terms, store->image.port_names,
                                                     (uint32_t)(occurrence - 1), answer.spelling);
        if (terms->failed) return TC_STORE_NO_MEMORY;
    } else return TC_STORE_INVALIDATED;
    return TC_STORE_READY;
}

static TcCommitStatus part_commit(void *data, const TcTerms *terms, const TcOccurrence *taken,
                                  size_t ntaken, const TcTerm *made, size_t nmade) {
    (void)terms;
    PartStore *store = data;
    if (ntaken != 1 || taken[0] != 1 || nmade != (size_t)!store->checking) return TC_COMMIT_REFUSED;
    if (!store->checking && !store->reads) store->replacement = made[0];
    else if (!store->checking) {
        size_t stride = (size_t)store->reads + PRODUCT_PREMISES;
        if (store->produced == store->capacity) {
            if (store->capacity > SIZE_MAX / 2 / sizeof(TcTerm) / stride) return TC_COMMIT_NO_MEMORY;
            size_t capacity = store->capacity ? 2 * store->capacity : 1;
            TcTerm *products = realloc(store->products, capacity * stride * sizeof(*products));
            if (!products) return TC_COMMIT_NO_MEMORY;
            store->products = products;
            store->capacity = capacity;
        }
        TcTerm *product = store->products + store->produced++ * stride;
        product[PRODUCT_TERM] = made[0];
        product[PRODUCT_SOURCE_SORT] = store->image.sorts.source;
        product[PRODUCT_TARGET_SORT] = store->image.sorts.target;
        product[PRODUCT_NAMES] = tc_spell_get(terms, store->image.output_names, 0, 0, 0);
        uint32_t height = 0;
        for (uint32_t i = 0; i < store->reads; ++i) {
            height = include_height(height, store->selected[i]);
            product[PRODUCT_PREMISES + i] = store->selected[i].proof;
        }
        product[PRODUCT_HEIGHT] = height;
    }
    return TC_COMMIT_DONE;
}

static TcTerm fill(TcTerms *terms, const ContextFrame *frame, TcTerm part) {
    if (frame->variable) return tc_binder_capture(terms, &frame->variable, 1, part);
    uint32_t count = tc_length(terms, frame->parent);
    if (frame->keep && count == UINT32_MAX) return 0;
    uint32_t width = count + (uint32_t)frame->keep;
    TcTerm small[8] = {0};
    TcTerm *args = width <= 8 ? small : calloc(width, sizeof(*args));
    if (!args) return 0;
    for (uint32_t i = 0; i < count; ++i)
        args[i] = !frame->keep && i == frame->item ? part : tc_item(terms, frame->parent, i);
    if (frame->keep) args[count] = part;
    TcTerm result = tc_expression(terms, args, width);
    if (args != small) free(args);
    return result;
}

static TcTerm opening_sort(const TcTerms *terms, const ProgramView *program, const ContextFrame *port) {
    TcTerm head = tc_item(terms, port->parent, 0);
    for (size_t i = 0; i < program->ports; ++i) {
        TcContextPort frame = program->port[i];
        if (!frame.equational && frame.head == head && frame.body && frame.binder_sort &&
            (frame.port == port->item - 1 || frame.port == UINT32_MAX)) return frame.binder_sort;
    }
    return 0;
}

typedef struct {
    ContextFrame *frames;
    TcOpenScope scope;
    const TcContextSelector *path;
    size_t depth;
    TcTerm sort, root_sort, suggestion;
    TcTerm wanted;   /* what the whole step has to make, or zero */
    TcSpelling spelling;
    TcPremiseTable *table;
    TcTerm premises;
    const TcProofRead *read;
    TcTerm representative;   /* the term is written in this way for the sake of the place */
    bool preferred;  /* suggested by a redex at this place */
} Focus;

static bool uses_sort_scheme(const TcTerms *terms, const TcStoredRule *rule) {
    return rule->sort && (!tc_ground(terms, rule->sort) || !tc_ground(terms, rule->target_sort) ||
                          tc_has_binding(terms, rule->sort) || tc_has_binding(terms, rule->target_sort));
}

static TcDecision instance_source(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                  TcTerm value, TcEndpointSorts *sorts, bool nested,
                                  uint64_t *remaining) {
    sorts->source = tc_sort_form(terms, sorts->source);
    sorts->target = tc_sort_form(terms, sorts->target);
    if (!sorts->source || !sorts->target) return TC_DECIDED_NO_MEMORY;
    if ((focus->sort && !tc_same_sort(terms, focus->sort, sorts->source)) ||
        (nested && sorts->source != sorts->target)) return TC_DECIDED_DECLINED;
    return tc_formed_in(terms, program, value, sorts->source, focus->scope, remaining);
}

static TcDecision lift(TcTerms *terms, const ProgramView *program, const Focus *focus,
                       TcTerm *value, TcSpelling *spelling,
                       TcTerm *written, uint64_t *remaining) {
    for (size_t i = focus->depth; *value && i; --i) {
        const ContextFrame *frame = &focus->frames[i - 1];
        *value = fill(terms, frame, *value);
        if (*value) *spelling = tc_spell_plug(terms, frame->spelling,
            frame->keep ? tc_length(terms, frame->parent) : frame->item, *value, *spelling);
        if (*value && frame->dependent_sort) {
            /* A new field may change the type of the fields that follow it. */
            TcDecision formed = tc_formed_in(terms, program, *value, frame->dependent_sort,
                                             (TcOpenScope){focus->scope.name, frame->openings}, remaining);
            if (formed != TC_DECIDED_ADMITTED) return formed;
        }
    }
    if (!*value) return TC_DECIDED_NO_MEMORY;
    /* A proof of an open equation records the chosen filling in place.
     * Sorting a bag, merging set members or erasing a unit can hide it. */
    if (written) *written = *value;
    if (!focus->depth) return TC_DECIDED_ADMITTED;
    return tc_normalize_presented(terms, *value, false, program, value, spelling, remaining);
}

typedef struct {
    size_t at;
    TcTerm subject;
} FillingStart;

/* Follow a filling through the same openings as the redex. The witness
 * may have kept the actual positions or supplied a normalized endpoint.
 * Stop at the first collection whose unchanged fields have moved. */
static TcDecision follow_filling(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                 size_t *at, size_t end, TcTerm *value, FillingStart *overlap,
                                 uint64_t *remaining) {
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (; *at < end; ++*at) {
        const ContextFrame *frame = &focus->frames[*at];
        uint32_t count = tc_length(terms, frame->parent);
        TcTerm head = tc_item(terms, frame->parent, 0);
        uint32_t hole = frame->keep ? count : frame->item;
        bool same = tc_kind(terms, *value) == TC_EXPRESSION &&
                    tc_length(terms, *value) == (size_t)count + frame->keep &&
                    tc_item(terms, *value, 0) == head;
        const TcCollectionLaw *law = overlap ?
            tc_collection_law(program->collection, program->collections, head) : NULL;
        if (overlap && (law || tc_builtin_collection_kind(terms, head))) {
            /* Even if the positions still line up, the filling may share a
             * member with the rest of a flattened set. Prefer the actual
             * written filling before trying overlapping covers. */
            if (law && law->kind == TC_SET && law->flatten && !overlap->subject)
                *overlap = (FillingStart){*at, *value};
            for (uint32_t j = 1; same && j < count; ++j) {
                if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
                --*remaining;
                if (j != hole) same = tc_item(terms, frame->parent, j) == tc_item(terms, *value, j);
            }
            if (!same) break;
        }
        if (!same) { status = TC_DECIDED_DECLINED; break; }
        *value = tc_item(terms, *value, hole);
        if (frame->variable) {
            if (!binder) binder = tc_binder_new(terms);
            *value = binder ? tc_binder_substitute(binder, *value, frame->variable) : 0;
            if (!*value) { status = TC_DECIDED_NO_MEMORY; break; }
        }
    }
done:
    tc_binder_free(binder);
    return status;
}

/* Each match stops at a binder. Its last field is either the open
 * result of the equation or a hole for the entire next abstraction.
 * Unification sees all fixed siblings in this scope. Retain the
 * collection choices until the inner scope has also succeeded. */
typedef struct {
    TcCollectionSearch choices;
    TcTerm pattern, subject;
    size_t first, end;
} Filling;

static TcDecision match_filling(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                 size_t at, TcTerm other, TcTerm *value, uint64_t *remaining) {
    size_t count = 1;
    for (size_t i = at; i < focus->depth; ++i) count += focus->frames[i].variable != 0;
    Filling first = {0};
    Filling *stack = count == 1 ? &first : calloc(count, sizeof(*stack));
    if (!stack) return TC_DECIDED_NO_MEMORY;
    size_t used = 0;
    TcDecision status;
    for (;;) {
        status = tc_normalize_value(terms, other, false, program, &other, remaining);
        if (status != TC_DECIDED_ADMITTED) break;
        if (at < focus->depth) {
            const ContextFrame *frame = &focus->frames[at];
            TcTerm head = tc_item(terms, frame->parent, 0);
            const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
            if (law && law->kind == TC_SET && law->flatten) {
                /* For a set context E and result R = E[x], E[R] = R.
                 * Check the fixed members before enumerating overlapping covers. */
                TcTerm union_term = fill(terms, frame, other);
                if (!union_term) { status = TC_DECIDED_NO_MEMORY; break; }
                status = tc_normalize_value(terms, union_term, false, program, &union_term, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
                if (union_term != other) goto retry;
            }
        }
        size_t end = at;
        while (end < focus->depth && !focus->frames[end].variable) ++end;
        TcTerm pattern = end == focus->depth ? *value : tc_unknown(terms, 0);
        for (size_t i = end; i > at && pattern; --i)
            pattern = fill(terms, &focus->frames[i - 1], pattern);
        if (!pattern) { status = TC_DECIDED_NO_MEMORY; break; }
        stack[used++] = (Filling){.pattern = pattern, .subject = other, .first = at, .end = end};
retry:
        status = TC_DECIDED_DECLINED;
        while (used) {
            Filling *choice = &stack[used - 1];
            TcTerm view;
            status = tc_collection_next(terms, &choice->choices, choice->pattern, choice->subject,
                                        program, focus->scope.name, focus->scope.count, &view, remaining);
            if (status == TC_DECIDED_DECLINED) {
                tc_collection_search_free(&stack[--used].choices);
                continue;
            }
            if (status != TC_DECIDED_ADMITTED) goto done;
            status = tc_common_input(terms, choice->pattern, 0, view, 0, &other, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) goto done;
            at = choice->first;
            size_t through = choice->end + (choice->end < focus->depth);
            status = follow_filling(terms, program, focus, &at, through, &other, NULL, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) goto done;
            if (choice->end == focus->depth) {
                *value = other;
                goto done;
            }
            break;
        }
        if (!used) break;
    }
done:
    while (used) tc_collection_search_free(&stack[--used].choices);
    if (stack != &first) free(stack);
    return status;
}

/* After matching the redex and discharging all conditions, the
 * assignment fixes every shared variable. Only the unknowns that
 * remain in the other side of the equation are parameters to choose.
 * A replay supplies that side. Search also enumerates finite tuples. */
static TcDecision complete_equation(TcTerms *terms, const ProgramView *program,
                                    const Focus *focus, bool conditional, TcTerm *value,
                                    uint64_t *remaining) {
    if (focus->table) {
        TcTerm *values = NULL;
        size_t count = 0;
        TcStoreStatus asked = tc_premise_values(terms, program, focus->table, focus->scope, 0, 0,
                                                &values, &count, remaining);
        if (asked != TC_STORE_READY)
            return asked == TC_STORE_NO_MEMORY ? TC_DECIDED_NO_MEMORY : TC_DECIDED_INTERRUPTED;
        if (count) {
            /* A premise can first succeed after some ranks have gone by.
             * Revisit growing prefixes 0, 0..1, 0..3, ... so every tuple
             * is still offered after that point. */
            size_t rank = count - 1;
            if (conditional)
                for (size_t block = 1; block <= rank; block *= 2) rank -= block;
            TcDecision status = tc_diagonal_input(terms, *value, TC_UNKNOWN, 0, values, rank,
                                                   value, remaining);
            free(values);
            return status;
        }
    }
    TcTerm other = focus->suggestion;
    if (!other) return focus->table ? TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
    if (!tc_ground(terms, other)) return TC_DECIDED_DECLINED;
    size_t at = 0;
    FillingStart overlap = {0};
    TcDecision status = follow_filling(terms, program, focus, &at, focus->depth, &other, &overlap, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = match_filling(terms, program, focus, at, other, value, remaining);
    if (status == TC_DECIDED_DECLINED && overlap.subject && overlap.at < at)
        status = match_filling(terms, program, focus, overlap.at, overlap.subject, value, remaining);
    return status;
}

/* Propose terms at the occurrence where matching stopped. Reclose
 * each enclosing binder and rebuild its surrounding collection before
 * the caller tries the equation in the other direction. */
static TcDecision offer_source(TcTerms *terms, const ProgramView *program, const Focus *focus,
                               TcTerm value, uint64_t *remaining) {
    if (!value) return TC_DECIDED_NO_MEMORY;
    if (!tc_ground(terms, value)) return TC_DECIDED_ADMITTED;
    if (focus->depth > *remaining) return TC_DECIDED_INTERRUPTED;
    *remaining -= focus->depth;
    TcSpelling names = tc_spelling(terms, value);
    TcDecision status = lift(terms, program, focus, &value, &names, NULL, remaining);
    if (status == TC_DECIDED_DECLINED) return TC_DECIDED_ADMITTED;
    if (status != TC_DECIDED_ADMITTED) return status;
    return tc_premise_offer(focus->table, value, focus->preferred) ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* Given an example result, abstract over a subterm, apply the
 * parameter to it, or let the parameter supply its head. An index
 * introduced under d lambdas must refer past all d of them. */
typedef struct {
    TcTerm parent;
    uint32_t child, binders;
} ProjectionFrame;

static TcDecision project_argument(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                    TcTerm *fields, uint32_t arity, uint32_t port, TcTerm example,
                                    uint32_t arguments, uint64_t *remaining) {
    ProjectionFrame *path = NULL;
    size_t depth = 0, capacity = 0;
    TcTerm term = example, saved = fields[port];
    uint32_t binders = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (;;) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        uint32_t width = tc_length(terms, term);
        TcBinderTag tag = tc_binder_tag(terms, term);
        if (tag == TC_SYNTAX) {
            TcTerm index = tc_integer(terms, binders);
            TcTerm variable = index ? tc_binding_form(terms, TC_BINDER_INDEX, &index, 1) : 0;
            if (!variable) { status = TC_DECIDED_NO_MEMORY; break; }
            for (unsigned form = 0; form < 2u + (width > 1); ++form) {
                TcTerm body = variable;
                if (form) {
                    uint32_t n = form == 1 ? 2 : width;
                    if (n - 1 > arguments) continue;
                    if (n > *remaining) { status = TC_DECIDED_INTERRUPTED; break; }
                    *remaining -= n;
                    TcTerm local[8];
                    TcTerm *args = n <= 8 ? local : calloc(n, sizeof(*args));
                    if (!args) { status = TC_DECIDED_NO_MEMORY; break; }
                    args[0] = variable;
                    for (uint32_t j = 1; j < n; ++j) args[j] = form == 1 ? term : tc_item(terms, term, j);
                    body = tc_binding_form(terms, TC_BINDER_APPLY, args, n);
                    if (args != local) free(args);
                }
                for (size_t j = depth; j && body; --j) {
                    ProjectionFrame f = path[j-1];
                    uint32_t count = tc_length(terms, f.parent);
                    if (count > *remaining) { status = TC_DECIDED_INTERRUPTED; break; }
                    *remaining -= count;
                    body = fill(terms, &(ContextFrame){.parent = f.parent, .item = f.child}, body);
                }
                if (status != TC_DECIDED_ADMITTED) break;
                fields[port] = body ? tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1) : 0;
                if (!fields[port]) { status = TC_DECIDED_NO_MEMORY; break; }
                status = offer_source(terms, program, focus, tc_expression(terms, fields, arity), remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
            if (status != TC_DECIDED_ADMITTED) break;
        }
        if (width > 1 && (tag == TC_SYNTAX || tag == TC_BINDER_LAMBDA)) {
            if (depth == capacity) {
                if (capacity > SIZE_MAX / 2 / sizeof(*path)) { status = TC_DECIDED_NO_MEMORY; break; }
                capacity = capacity ? 2 * capacity : 8;
                ProjectionFrame *more = realloc(path, capacity * sizeof(*path));
                if (!more) { status = TC_DECIDED_NO_MEMORY; break; }
                path = more;
            }
            path[depth++] = (ProjectionFrame){term, 1, binders};
            binders += tag == TC_BINDER_LAMBDA;
            term = tc_item(terms, term, 1);
            continue;
        }
        while (depth && ++path[depth-1].child >= tc_length(terms, path[depth-1].parent)) --depth;
        if (!depth) break;
        ProjectionFrame f = path[depth-1];
        binders = f.binders + (tc_binder_tag(terms, f.parent) == TC_BINDER_LAMBDA);
        term = tc_item(terms, f.parent, f.child);
    }
    free(path);
    fields[port] = saved;
    if (status == TC_DECIDED_ADMITTED) {
        fields[port] = tc_binding_form(terms, TC_BINDER_LAMBDA, &example, 1);
        status = fields[port] ? offer_source(terms, program, focus, tc_expression(terms, fields, arity), remaining)
                              : TC_DECIDED_NO_MEMORY;
        fields[port] = saved;
    }
    return status;
}

/* Only apply the new parameter to arguments allowed by its declared
 * function type. For an unresolved domain, rely on formation later. */
static uint32_t parameter_arity(const TcTerms *terms, const ProgramView *program,
                                TcTerm head, uint32_t field) {
    const TcContextPort *port = tc_port(program, head, field, true);
    if (!port) return UINT32_MAX;
    TcLeadingItems outer = tc_binary_items(terms, port->sort);
    if (!tc_symbol_is(terms, outer.label, "Arrow")) return UINT32_MAX;
    TcTerm type = outer.first;
    uint32_t n = 0;
    for (;;) {
        TcLeadingItems inner = tc_binary_items(terms, type);
        if (!tc_symbol_is(terms, inner.label, "Arrow")) break;
        ++n;
        type = inner.second;
    }
    return type && tc_ground(terms, type) && !tc_has_binding(terms, type) ? n : UINT32_MAX;
}

/* A possible redex, a caller's premise, the input or a requested
 * endpoint gives examples for the binder fields. These suggestions
 * precede the general enumeration in the request's original scope. */
static TcDecision seed_preimages(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                 TcTerm part, TcTerm shape, uint64_t *remaining) {
    TcTerm hints = program->proof_suggestions;
    for (uint32_t i = 1; hints && i < tc_length(terms, hints); ++i) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        TcTerm value = tc_item(terms, hints, i);
        if (!tc_ground(terms, value)) continue;
        if (!tc_premise_offer(focus->table, value, true)) return TC_DECIDED_NO_MEMORY;
        if (focus->depth) {
            TcDecision status = offer_source(terms, program, focus, value, remaining);
            if (status != TC_DECIDED_ADMITTED) return status;
        }
    }
    uint32_t n = tc_length(terms, shape);
    if (n < 2 || tc_binder_tag(terms, shape) != TC_SYNTAX) return TC_DECIDED_ADMITTED;
    TcTerm zero = tc_integer(terms, 0);
    TcTerm var = zero ? tc_binding_form(terms, TC_BINDER_INDEX, &zero, 1) : 0;
    TcTerm identity = var ? tc_binding_form(terms, TC_BINDER_LAMBDA, &var, 1) : 0;
    if (!identity) return TC_DECIDED_NO_MEMORY;
    TcTerm *fields = calloc(n, sizeof(*fields));
    if (!fields) return TC_DECIDED_NO_MEMORY;
    fields[0] = tc_item(terms, shape, 0);
    TcDecision status = TC_DECIDED_ADMITTED;
    TcTerm premises = program->proof_assumptions;
    size_t assumptions = premises ? tc_length(terms, premises) : 0;
    if (assumptions) --assumptions;  /* skip the premise list head */
    for (size_t i = 0; i < program->rules + assumptions + 2 && status == TC_DECIDED_ADMITTED; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        Focus trial = *focus;
        TcTerm sample;
        if (i < program->rules) {
            TcStoredRule base = program->rule[i];
            if (!base.contextual || base.direction != TC_REWRITE || base.takes != 1) continue;
            sample = program->term[base.terms];
            if (!tc_ground(terms, sample)) continue;
            /* Follow a closed rewrite input through the same binders.
             * A different head at this position suggests where a
             * conversion can expose that input. This affects order
             * only. The actual equation still has to fire. */
            if (focus->depth) {
                size_t at = 0;
                FillingStart overlap = {0};
                TcTerm value = sample;
                TcDecision fit = follow_filling(terms, program, focus, &at, focus->depth, &value,
                                                &overlap, remaining);
                if (fit != TC_DECIDED_ADMITTED && fit != TC_DECIDED_DECLINED) { status = fit; break; }
                if (at == focus->depth && fit == TC_DECIDED_ADMITTED && value != part &&
                    tc_length(terms, value) && tc_length(terms, part) &&
                    tc_item(terms, value, 0) != tc_item(terms, part, 0)) {
                    trial.preferred = true;
                    sample = value;
                }
            }
            if (tc_length(terms, sample) && tc_item(terms, sample, 0) == fields[0]) {
                status = offer_source(terms, program, &trial, sample, remaining);
                if (status != TC_DECIDED_ADMITTED) break;
            }
        } else if (i < program->rules + assumptions) {
            TcTerm premise = tc_item(terms, premises, (uint32_t)(i - program->rules + 1));
            if (!tc_transition_premise(terms, premise, NULL)) continue;
            sample = tc_item(terms, premise, 2);
        } else sample = i == program->rules + assumptions ? part : focus->suggestion;
        if (!sample || tc_length(terms, sample) != n || !tc_ground(terms, sample) ||
            tc_binder_tag(terms, sample) != TC_SYNTAX) continue;
        if (n > *remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        *remaining -= n;
        bool binder = false;
        for (uint32_t k = 1; k < n; ++k) {
            bool lam = tc_binder_tag(terms, tc_item(terms, shape, k)) == TC_BINDER_LAMBDA;
            fields[k] = lam ? identity : tc_item(terms, sample, k);
            binder |= lam;
        }
        if (!binder) continue;
        status = offer_source(terms, program, &trial, tc_expression(terms, fields, n), remaining);
        for (uint32_t k = 1; k < n && status == TC_DECIDED_ADMITTED; ++k) {
            if (tc_binder_tag(terms, tc_item(terms, shape, k)) != TC_BINDER_LAMBDA) continue;
            TcTerm example = tc_item(terms, sample, k);
            uint32_t arguments = parameter_arity(terms, program, fields[0], k - 1);
            status = project_argument(terms, program, &trial, fields, n, k, example, arguments, remaining);
            if (status != TC_DECIDED_ADMITTED || arguments < 2 ||
                tc_length(terms, part) != n || part == sample) continue;
            /* A selector can observe either argument of an application. */
            TcTerm observed = tc_item(terms, part, k);
            for (unsigned side = 0; side < 2 && observed != example; ++side) {
                TcTerm args[] = {var, side ? example : observed, side ? observed : example};
                TcTerm body = tc_binding_form(terms, TC_BINDER_APPLY, args, 3);
                fields[k] = body ? tc_binding_form(terms, TC_BINDER_LAMBDA, &body, 1) : 0;
                status = fields[k] ? offer_source(terms, program, &trial, tc_expression(terms, fields, n), remaining)
                                   : TC_DECIDED_NO_MEMORY;
                fields[k] = identity;
                if (status != TC_DECIDED_ADMITTED) break;
            }
        }
    }
    free(fields);
    return status;
}

/* The left side of a rule read beside a term, part by part, as the solver aligns them. Where both
 * have a constructor or a literal and these differ, no values of the unknowns make them one. */
typedef struct {
    uint32_t pairs;     /* parts read */
    uint64_t unknowns;  /* those met, by their numbers modulo 64 */
    bool differ;
    bool rearranged;    /* a collection has other alignments as well */
    bool open;          /* what was met may take the solver any number of units */
} Alignment;

enum { ALIGNED_AT_ONCE = 256 };

static bool lacks(const TcNode *node, unsigned form) {
    return (node->binder_flags & (TC_INFO_KNOWN | form)) == TC_INFO_KNOWN;
}

static TcBinderTag form(const TcTerms *terms, TcTerm term) {
    return (terms->node[term].binding & TC_NODE_BINDING) || terms->integer_marks ? tc_binder_tag(terms, term) : TC_SYNTAX;
}

static void align(TcTerms *terms, const ProgramView *program, TcTerm pattern, TcTerm term, Alignment *read) {
    if (read->pairs >= ALIGNED_AT_ONCE) return;
    ++read->pairs;
    const TcNode *left = terms->node + pattern, *right = terms->node + term;
    uint32_t count = left->kind == TC_EXPRESSION ? left->length : 0;
    uint32_t width = right->kind == TC_EXPRESSION ? right->length : 0;
    TcBinderTag tag = form(terms, pattern), mark = form(terms, term);
    TcTerm head = count ? terms->item[left->start] : pattern, other = width ? terms->item[right->start] : term;
    if (count && (tc_collection_law(program->collection, program->collections, head) ||
                  (terms->node[head].kind != TC_STRING && tc_builtin_collection_kind(terms, head))))
        read->rearranged = true;
    if (tc_flexible_patterns(terms) && count == 2 && !tc_ground(terms, pattern) &&
        (head == terms->quote_head || head == terms->drop_head)) {
        read->open = true;
        return;
    }
    if (tag == TC_BINDER_APPLY || mark == TC_BINDER_APPLY) read->open = true;
    else if ((head != other || count != width) && !read->open && tag == TC_SYNTAX && mark == TC_SYNTAX &&
             constant(terms->node + head) && constant(terms->node + other)) read->differ = true;
    if (!count) {
        if (left->kind != TC_LOCAL) return;
        uint64_t unknown = UINT64_C(1) << (left->value & 63);
        if ((read->unknowns & unknown) || !lacks(right, TC_INFO_HAS_APPLICATION)) read->open = true;
        read->unknowns |= unknown;
        return;
    }
    if (count != width || tag != mark || tag == TC_BINDER_APPLY || tag == TC_BINDER_TEXT) return;
    if (tag == TC_BINDER_INDEX) { read->pairs += count; return; }
    /* The solver compares a tag as the pattern spells it, and no part of it is read before. */
    if (tc_tagged_head(terms, other, width, head) != other) { read->pairs = ALIGNED_AT_ONCE; return; }
    for (uint32_t i = 0; i < count; ++i)
        align(terms, program, tc_item(terms, pattern, i), tc_item(terms, term, i), read);
}

/* The solver meets a difference after at most two visits of the parts read, or stops for lack of units.
 * It is asked where the units may not reach, so that an allowance ends at the same attempt. */
static bool apart(const Alignment *read, const TcInterpretation *how, uint64_t remaining) {
    enum { ENOUGH = 4 * ALIGNED_AT_ONCE };
    return read->differ && read->pairs < ALIGNED_AT_ONCE && remaining > ENOUGH && how->budget > ENOUGH;
}

static bool shares_local(const TcTerms *terms, TcTerm term, TcTerm other) {
    if (tc_kind(terms, term) == TC_LOCAL) return tc_occurs(terms, term, other);
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        if (shares_local(terms, tc_item(terms, term, i), other)) return true;
    return false;
}

/* Is a value of the result found by comparing the result as it is written?
 * An argument put into a function of the left side can change its shape. */
static bool compared_as_written(const TcTerms *terms, TcTerm result, TcTerm left) {
    TcBinderTag tag = tc_binder_tag(terms, result);
    if (tag == TC_BINDER_APPLY ? shares_local(terms, tc_item(terms, result, 1), left) :
        tag != TC_SYNTAX && tag != TC_BINDER_LAMBDA && tag != TC_BINDER_INDEX) return false;
    for (uint32_t i = 0; i < tc_length(terms, result); ++i)
        if (!compared_as_written(terms, tc_item(terms, result, i), left)) return false;
    return true;
}

/* A step at one member leaves the others. Take them out of the wanted
 * collection. What is left is worth the new member. In a carrier that
 * merges it can be several members or none. A set can also keep the old
 * member, so its new one is not determined and *VALUE becomes zero.
 * Below an OPENED binder *VALUE is in the order of the opened term. */
static TcDecision wanted_member(TcTerms *terms, const ProgramView *program, const ContextFrame *frame,
                                const TcCollectionLaw *law, TcCollectionKind kind, bool opened, TcTerm *value,
                                uint64_t *remaining) {
    TcTerm parent = frame->parent, head = tc_item(terms, parent, 0);
    bool carrier = tc_kind(terms, *value) == TC_EXPRESSION && tc_length(terms, *value) &&
                   tc_item(terms, *value, 0) == head;
    TcTerm unknown = 0;
    if (kind != TC_SET && !carrier && law) {
        TcDecision known = tc_unknown_sort(terms, program, *value, &unknown, remaining);
        if (known != TC_DECIDED_ADMITTED) return known;
    }
    if (kind == TC_SET || (!carrier && (!law || unknown))) {
        *value = 0;
        return TC_DECIDED_ADMITTED;
    }
    if (!carrier && *value != law->unit && !law->flatten) return TC_DECIDED_DECLINED;
    uint32_t around = tc_length(terms, parent) - 2, before = frame->item - 1;
    uint32_t count = carrier ? tc_length(terms, *value) - 1 : *value != law->unit;
    if (count < around) return TC_DECIDED_DECLINED;
    if ((uint64_t)count + around > *remaining) { *remaining = 0; return TC_DECIDED_INTERRUPTED; }
    *remaining -= (uint64_t)count + around;
    TcTerm *left = calloc((size_t)count + 1, sizeof(*left)), *fixed = calloc((size_t)around + 1, sizeof(*fixed));
    TcDecision status = left && fixed ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && i < around; ++i) {
        fixed[i] = tc_item(terms, parent, 1 + i + (i >= before));
        if (opened) status = tc_normalize_value(terms, fixed[i], false, program, &fixed[i], remaining);
    }
    if (status != TC_DECIDED_ADMITTED) goto done;
    status = TC_DECIDED_NO_MEMORY;
    left[0] = head;
    for (uint32_t i = 0; i < count; ++i) left[1 + i] = carrier ? tc_item(terms, *value, 1 + i) : *value;
    uint32_t kept = 0, found = 0;
    if (kind == TC_VECTOR) {
        kept = count - around;
        while (found < around && left[1 + found + (found >= before ? kept : 0)] == fixed[found]) ++found;
        memmove(left + 1, left + 1 + before, kept * sizeof(*left));
    } else {
        if (!tc_sort_terms(terms, left + 1, count) || !tc_sort_terms(terms, fixed, around)) goto done;
        for (uint32_t i = 0; i < count; ++i) {
            if (found < around && left[1 + i] == fixed[found]) ++found;
            else left[1 + kept++] = left[1 + i];
        }
    }
    bool single = kept == 1 && !tc_form_head(terms, left[1], "@rest");
    bool merged = law && (law->flatten || (!kept && law->unit));
    if (found < around || (!single && !merged)) status = TC_DECIDED_DECLINED;
    else if (single) {
        *value = left[1];
        status = TC_DECIDED_ADMITTED;
    } else {
        TcTerm rest = tc_expression(terms, left, kept + 1);
        if (rest) status = tc_normalize_value(terms, rest, false, program, value, remaining);
    }
done:
    free(left);
    free(fixed);
    return status;
}

/* What a step at this place has to make, if the whole term is to become
 * the wanted one. DECLINED says that no step here can do it. *VALUE is
 * zero where the wanted term does not determine it. */
static TcDecision wanted_part(TcTerms *terms, const ProgramView *program, const Focus *focus,
                              TcTerm *value, uint64_t *remaining) {
    *value = 0;
    if (focus->depth && program->cancellation.outer) return TC_DECIDED_ADMITTED;
    TcTerm term = focus->wanted;
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    bool opened = false;
    for (size_t i = 0; term && status == TC_DECIDED_ADMITTED && i < focus->depth; ++i) {
        const ContextFrame *frame = &focus->frames[i];
        TcTerm head = tc_item(terms, frame->parent, 0);
        const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
        TcCollectionKind kind = law ? law->kind : tc_builtin_collection_kind(terms, head);
        if (kind) {
            status = wanted_member(terms, program, frame, law, kind, opened, &term, remaining);
            continue;
        }
        uint32_t count = tc_length(terms, frame->parent);
        if (frame->variable && tc_binder_tag(terms, term) != TC_BINDER_LAMBDA) { term = 0; break; }
        bool same = tc_kind(terms, term) == TC_EXPRESSION && tc_length(terms, term) == count;
        for (uint32_t j = 0; same && j < count; ++j) {
            if (j == frame->item) continue;
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            --*remaining;
            TcTerm beside = tc_item(terms, frame->parent, j);
            if (opened) status = tc_normalize_value(terms, beside, false, program, &beside, remaining);
            if (status != TC_DECIDED_ADMITTED) break;
            same = beside == tc_item(terms, term, j);
        }
        if (status != TC_DECIDED_ADMITTED) break;
        if (!same) { status = TC_DECIDED_DECLINED; break; }
        term = tc_item(terms, term, frame->item);
        if (!frame->variable) continue;
        opened = true;
        if (!binder) binder = tc_binder_new(terms);
        term = binder ? tc_binder_substitute(binder, term, frame->variable) : 0;
        /* The order of members can depend on the variable's name. */
        status = term ? tc_normalize_value(terms, term, false, program, &term, remaining) : TC_DECIDED_NO_MEMORY;
    }
    tc_binder_free(binder);
    if (status == TC_DECIDED_ADMITTED) *value = term;
    return status;
}

/* A part of a term with the frames around it, as every rule needs them that is tried there. The firings
 * that wait keep it. */
struct Place {
    size_t users;
    Focus focus;
    TcContextSelector *path;
    TcSortEntry *opened;
    TcTerm part;
    TcTerm carrier;  /* the part whose members a cut names */
    TcSpelling carrier_names;
    TcCollectionCut *cut;  /* the cuts found so far; after the last one an empty one */
    size_t cuts, cut_capacity;
    TcCollectionSearch search;
    ContextFrame few_frames[8];
    TcSortEntry few_sorts[8];
    TcContextSelector few_ports[8];
};

static void close_place(Place *place) {
    if (!place || --place->users) return;
    if (place->path != place->few_ports) free(place->path);
    if (place->opened != place->few_sorts) free(place->opened);
    if (place->focus.frames != place->few_frames) free(place->focus.frames);
    tc_collection_search_free(&place->search);
    free(place->cut);
    free(place);
}

TcFirings *tc_firings_new(void) { return calloc(1, sizeof(TcFirings)); }

static void close_premise(TcFirings *set, Firing *firing, WaitingPremise *premise) {
    if (!premise->waits) return;
    free(premise->value);
    free(premise->read.item);
    free(premise->offered.slots);
    if (premise->generating) --set->generating;
    --set->waiting;
    --firing->waiting;
    *premise = (WaitingPremise){0};
}

static void free_firing(TcFirings *set, Firing *firing) {
    if (!firing) return;
    for (size_t i = 0; i < firing->premises; ++i) close_premise(set, firing, &firing->premise[i]);
    set->item[firing->number - 1] = NULL;
    close_place(firing->place);
    free(firing->joined);
    free(firing->choice);
    free(firing->premise);
    free(firing);
}

void tc_firings_clear(TcFirings *set) {
    if (!set) return;
    for (size_t i = 0; i < set->count; ++i) free_firing(set, set->item[i]);
    set->count = set->nawake = 0;
}

void tc_firings_free(TcFirings *set) {
    if (!set) return;
    tc_firings_clear(set);
    free(set->item);
    free(set->awake);
    free(set);
}

bool tc_firings_generate(const TcFirings *set) { return set && set->generating; }

bool tc_firing_waits_at(const TcFirings *set, uint32_t firing, size_t premise) {
    return set && firing < set->count && set->item[firing] && premise < set->item[firing]->premises &&
        set->item[firing]->premise[premise].waits;
}

void tc_wake_firing(TcFirings *set, uint32_t firing, size_t premise) {
    WaitingPremise *waiting = &set->item[firing]->premise[premise];
    if (waiting->awake) return;
    waiting->awake = true;
    set->awake[set->nawake++] = (AwakePremise){set->item[firing], firing, (uint32_t)premise};
}

static bool room_for(void **items, size_t count, size_t *capacity, size_t size) {
    if (count < *capacity) return true;
    if (*capacity > SIZE_MAX / 2 / size) return false;
    size_t next = *capacity ? 2 * *capacity : 4;
    void *grown = realloc(*items, next * size);
    if (!grown) return false;
    *items = grown;
    *capacity = next;
    return true;
}

/* The members a view selected, as a witness gives them. Zero if memory ran out. */
static bool selected_members(TcTerms *terms, const ProgramView *program, bool witness,
                             const TcCollectionSearch *search, TcTerm *choices) {
    *choices = search->description ? search->description : search->selection;
    if (!record_positions(program) || !witness || !search->length) return true;
    *choices = tc_collection_choices(terms, search);
    return *choices != 0;
}

/* The caller of the matcher has the firing on its stack until a premise waits. */
static Firing *kept_firing(TcTerms *terms, PartStore *store) {
    Firing *firing = store->firing;
    if (firing->number) return firing;
    TcFirings *set = tc_waiting_firings(store->table);
    if (!set || set->count >= UINT32_MAX - 1 ||
        !room_for((void **)&set->item, set->count, &set->capacity, sizeof(*set->item))) return NULL;
    size_t size = ((size_t)firing->schema.reads + 2) * sizeof(TcTerm);
    TcTerm *joined = firing->joined ? malloc(size) : NULL;
    Firing *kept = malloc(sizeof(*kept));
    if (!kept || (firing->joined && !joined) ||
        !selected_members(terms, store->program, store->witness, firing->search, &firing->choices)) {
        free(joined);
        free(kept);
        return NULL;
    }
    if (joined) memcpy(joined, firing->joined, size);
    *kept = *firing;
    kept->joined = joined;
    kept->search = NULL;
    set->item[set->count++] = kept;
    kept->number = (uint32_t)set->count;
    ++kept->place->users;
    return store->firing = kept;
}

static bool write_choices(PartStore *store, Firing *firing, uint32_t premises) {
    for (uint32_t i = store->written; i < premises; ++i) {
        if (firing->written >= UINT32_MAX - 1 ||
            !room_for((void **)&firing->choice, firing->written, &firing->choice_capacity, sizeof(*firing->choice)))
            return false;
        firing->choice[firing->written++] = (Choice){.answer = store->selected[i],
            .before = i ? store->met[i - 1].choice : 0, .holds = store->met[i].holds};
        store->met[i].choice = (uint32_t)firing->written;
        store->written = i + 1;
    }
    return true;
}

/* A premise that has only proofs gives each of them once. */
static bool new_proofs(WaitingPremise *premise, PartCursor *read) {
    size_t kept = 0;
    for (size_t i = 0; i < read->count; ++i) {
        TcTerm proof = read->answers[i].proof;
        if (proof && tc_memo_get(&premise->offered, proof)) continue;
        if (proof && !tc_memo_put(&premise->offered, proof, proof)) return false;
        read->answers[kept++] = read->answers[i];
    }
    read->count = kept;
    return true;
}

/* Whether the premise waits from now on, for the next answers of the
 * questions it ASKED, or goes on to wait. */
static bool keep_premise(TcTerms *terms, PartCursor *read, const TcReadings *asked, bool generating, bool settled) {
    PartStore *store = read->store;
    Firing *firing = store->firing;
    uint32_t at = store->again;
    store->again = 0;
    bool waits = !settled && (asked->count || generating);
    if (!at) {
        if (!waits) return true;
        firing = kept_firing(terms, store);
        if (!firing || firing->premises >= UINT32_MAX - 1 || !write_choices(store, firing, read->premise) ||
            !room_for((void **)&firing->premise, firing->premises, &firing->premise_capacity, sizeof(*firing->premise)))
            return false;
        TcFirings *set = tc_waiting_firings(store->table);
        if (!room_for((void **)&set->awake, set->waiting, &set->awake_capacity, sizeof(*set->awake))) return false;
        firing->premise[firing->premises++] = (WaitingPremise){.premise = read->premise, .port_names = read->previous,
            .before = read->premise ? store->met[read->premise - 1].choice : 0, .waits = true};
        ++firing->waiting;
        ++set->waiting;
        at = store->opened = (uint32_t)firing->premises;
    }
    TcFirings *set = tc_waiting_firings(store->table);
    WaitingPremise *premise = &firing->premise[at - 1];
    if (!waits) { close_premise(set, firing, premise); return true; }
    set->generating += generating;
    set->generating -= premise->generating;
    premise->generating = generating;
    premise->generated = read->generated;
    if (read->keeps_bindings && !new_proofs(premise, read)) return false;
    if (tc_replies_left(store->table)) tc_wake_firing(set, firing->number - 1, at - 1);
    /* Both lists are in the order of the questions. */
    size_t added = 0, i = 0;
    for (size_t j = 0; j < asked->count; ++j) {
        while (i < premise->read.count && premise->read.item[i].question < asked->item[j].question) ++i;
        if (i < premise->read.count && premise->read.item[i].question == asked->item[j].question) {
            premise->read.item[i].read = asked->item[j].read;
            continue;
        }
        if (!tc_await(store->table, asked->item[j].question, firing->number - 1, at - 1)) return false;
        ++added;
    }
    if (!added) return true;
    size_t count = premise->read.count + added;
    TcReading *merged = count <= SIZE_MAX / sizeof(*merged) ? malloc(count * sizeof(*merged)) : NULL;
    if (!merged) return false;
    size_t k = 0, j = 0;
    i = 0;
    while (i < premise->read.count || j < asked->count) {
        if (j < asked->count && (i == premise->read.count ||
                                 asked->item[j].question < premise->read.item[i].question)) merged[k++] = asked->item[j++];
        else {
            if (j < asked->count && asked->item[j].question == premise->read.item[i].question) ++j;
            merged[k++] = premise->read.item[i++];
        }
    }
    free(premise->read.item);
    premise->read = (TcReadings){merged, count, count};
    return true;
}

bool tc_firing_kept(const TcStoreOps *ops) { return ((const PartStore *)ops->store)->opened != 0; }

bool tc_keep_firing(const TcStoreOps *ops, const uint32_t *value, size_t values) {
    PartStore *store = ops->store;
    WaitingPremise *premise = &store->firing->premise[store->opened - 1];
    store->opened = 0;
    if (!premise->waits) return true;
    premise->value = malloc(values * sizeof(*value));
    if (!premise->value) return false;
    memcpy(premise->value, value, values * sizeof(*value));
    premise->values = values;
    return true;
}

/* What the demands of the table say about this place. */
static void aim(Focus *focus, const ProgramView *program, uint32_t rule, TcTerm other) {
    bool rewrite = program->rule[rule].direction == TC_REWRITE;
    focus->suggestion = !other && focus->table && !rewrite ? tc_suggested_endpoint(focus->table) : other;
    focus->wanted = focus->table && rewrite ? tc_wanted_result(focus->table) : 0;
}

static bool open_store(PartStore *store, const ProgramView *program, const TcInterpretation *how,
                       const Firing *firing, bool witness) {
    const Focus *focus = &firing->place->focus;
    uint32_t reads = firing->schema.reads;
    *store = (PartStore){.part = firing->view, .reads = reads, .program = program, .table = focus->table,
                         .scope = focus->scope, .replay = focus->premises, .how = how, .locals = firing->schema.locals,
                         .image = {.sorts = {firing->schema.sort, firing->schema.target_sort},
                                   .instantiate = firing->scoped, .place = firing->sort},
                         .witness = witness, .read = focus->read};
    if (!reads) return true;
    store->selected = calloc(reads, sizeof(*store->selected));
    if (focus->table) store->met = calloc(reads, sizeof(*store->met));
    return store->selected && (!focus->table || store->met);
}

static void close_store(PartStore *store) {
    free(store->products);
    free(store->selected);
    free(store->met);
}

static TcDecision run_firing(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                             const Firing *firing, PartStore *store, const TcFiringPoint *from,
                             uint64_t *count, uint64_t *remaining) {
    ProgramView view = *program;
    TcStoredRule sides = firing->schema;
    uint32_t rule = firing->rule;
    view.binding_free = firing->binding_free;
    store->patterns = program->term + sides.terms;
    if (firing->joined) {
        sides.terms = sides.same = rule = 0;
        view.rule = &sides;
        view.rules = 1;
        view.index = NULL;
        view.term = store->patterns = firing->joined;
        view.terms = (size_t)sides.reads + 2;
    }
    store->produced = 0;
    store->part = firing->view;
    TcStoreOps ops = {.store = store, .open = part_open, .next = part_next, .close = part_close,
                      .import = part_import, .commit = part_commit};
    TcFiringImage *image = firing->scoped || terms->spelling ? &store->image : NULL;
    return from ? tc_continue_firing(terms, &view, rule, how, &ops, *from, count, remaining, image) :
        tc_find_firings_in_view(terms, &view, rule, how, &ops, store->reads != 0, count, remaining, image);
}

/* The steps that a firing made, in the whole term. INCOMPLETE tells that
 * one of them is left open. */
/* A product that is refused or not decided says nothing about the others. */
static bool leaves_out(TcDecision *decision, bool *incomplete, uint64_t remaining) {
    if (*decision == TC_DECIDED_INTERRUPTED && remaining) {
        *incomplete = true;
        *decision = TC_DECIDED_DECLINED;
    }
    return *decision == TC_DECIDED_DECLINED;
}

static TcDecision record_products(TcTerms *terms, const ProgramView *program, Firing *firing, const PartStore *store,
                                  size_t produced, bool *incomplete, TcContextMoves **moves, uint64_t *remaining) {
    Place *place = firing->place;
    Focus inside = place->focus;
    const Focus *focus = &place->focus;
    const TcCollectionCut *cut = firing->cut.part ? &firing->cut : NULL;
    TcStoredRule schema = firing->schema;
    if (cut)
        inside.frames[inside.depth++] = (ContextFrame){
            .parent = cut->frame, .item = cut->item, .spelling = cut->frame_names};
    if (firing->unsorted) return TC_DECIDED_INTERRUPTED;
    /* An unresolved singleton belongs to this partition. Later
     * partitions can still supply fully typed witnesses. */
    if (firing->unformed) { *incomplete = true; return TC_DECIDED_DECLINED; }
    if (!produced) return TC_DECIDED_DECLINED;
    if (!firing->checked_input) {
        TcDecision formed = tc_formed_in(terms, program, firing->part, schema.sort, focus->scope, remaining);
        if (formed != TC_DECIDED_ADMITTED) return formed;
        firing->checked_input = true;
    }
    if (firing->search && !selected_members(terms, program, store->witness, firing->search, &firing->choices))
        return TC_DECIDED_NO_MEMORY;
    TcDecision decision = TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < produced; ++i) {
        TcTerm *product = store->reads ? store->products + i * ((size_t)store->reads + PRODUCT_PREMISES) : NULL;
        TcTerm replacement = product ? product[PRODUCT_TERM] : store->replacement;
        bool completed = !tc_ground(terms, replacement);
        if (completed) {
            if (schema.direction == TC_REWRITE) { *incomplete = true; continue; }
            decision = complete_equation(terms, program, &inside, schema.reads != 0, &replacement, remaining);
            if (decision == TC_DECIDED_DECLINED) continue;
            if (decision != TC_DECIDED_ADMITTED) return decision;
        }
        TcEndpointSorts instance = product ?
            (TcEndpointSorts){product[PRODUCT_SOURCE_SORT], product[PRODUCT_TARGET_SORT]} : store->image.sorts;
        TcSpelling spelling = product ? product[PRODUCT_NAMES] : tc_spell_get(terms, store->image.output_names, 0, 0, 0);
        if (firing->scoped) {
            decision = instance_source(terms, program, focus, firing->part, &instance, firing->nested, remaining);
            if (leaves_out(&decision, incomplete, *remaining)) continue;
            if (decision != TC_DECIDED_ADMITTED) return decision;
        }
        TcTerm value;
        decision = tc_normalize_presented(terms, replacement, true, program, &value, &spelling, remaining);
        if (decision == TC_DECIDED_DECLINED) continue;
        if (decision != TC_DECIDED_ADMITTED) return decision;
        if (instance.target) {
            decision = tc_formed_in(terms, program, value, instance.target, focus->scope, remaining);
            if (leaves_out(&decision, incomplete, *remaining)) continue;
            if (decision != TC_DECIDED_ADMITTED) return decision;
        }
        TcTerm written = 0;
        decision = lift(terms, program, &inside, &value, &spelling, completed ? &written : NULL, remaining);
        if (decision == TC_DECIDED_DECLINED) continue;
        if (decision != TC_DECIDED_ADMITTED) return decision;
        TcTerm premises = 0;
        if (product && store->witness) {
            TcTerm *evidence = product + PRODUCT_PREMISES - 1;
            evidence[0] = tc_symbol(terms, "premises", 8);
            premises = tc_expression(terms, evidence, store->reads + 1);
            if (!premises) return TC_DECIDED_NO_MEMORY;
        }
        TcContextMove move = {.value = value, .instance = replacement, .written = written,
                              .representative = focus->representative, .spelling = spelling,
                              .rule = firing->rule, .depth = focus->depth, .premises = premises,
                              .premise_height = product ? product[PRODUCT_HEIGHT] : 0,
                              .cut = cut ? cut->selection : 0, .choices = firing->choices,
                              .sort = firing->nested ? focus->root_sort : instance.target,
                              .formed = !firing->nested && instance.target};
        if (!tc_record_move(moves, move, focus->path)) return TC_DECIDED_NO_MEMORY;
    }
    return decision == TC_DECIDED_ADMITTED ? decision : TC_DECIDED_DECLINED;
}

static TcDecision contract_part(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                const TcInterpretation *how, TcTerm part, const TcCollectionCut *cut,
                                Place *place, TcContextMoves **moves, uint64_t *remaining) {
    const Focus *focus = &place->focus;
    const TcStoredRule *stored = &program->rule[rule];
    TcTerm rule_sort = stored->sort;
    bool scoped = uses_sort_scheme(terms, stored);
    bool nested = focus->depth || cut;
    bool changes_sort = !scoped && stored->target_sort != rule_sort;
    if (changes_sort && nested) return TC_DECIDED_DECLINED;
    TcTerm sort = focus->sort;
    if (!scoped && rule_sort) {
        if (!sort) sort = tc_formation_sort(terms, program, part, focus->scope.name, focus->scope.count, remaining);
        if (sort && rule_sort != sort) return TC_DECIDED_DECLINED;
    }
    TcTerm pattern = program->term[stored->terms];
    /* Replay tests this rule only. A binder elsewhere in the signature
     * need not make every rigid match open a fresh solver. Unification
     * still inspects both operands, including each imported premise,
     * and switches back on the first abstraction. */
    bool binding_free = program->binding_free;
    if (program->object_signature && focus->read && !focus->scope.count &&
        !how->conditions && !program->judgments &&
        !stored->tells && !stored->check_count && !scoped && !tc_has_binding(terms,part) &&
        !tc_has_binding(terms,rule_sort) && !tc_has_binding(terms,stored->target_sort)) {
        binding_free = true;
        size_t n = (size_t)stored->takes + stored->reads + stored->makes;
        for (size_t k = 0; k < n; ++k)
            if (tc_has_binding(terms,program->term[stored->terms+k])) {
                binding_free = false;
                break;
            }
    }
    /* Many rules are about other fields of the constructor. The solver refuses them for one unit, or for none
     * where no abstraction can occur. */
    uint32_t refusal = program->judgments || how->conditions ||
        (terms->has_binding && !(binding_free && !tc_has_binding(terms, pattern) && !tc_has_binding(terms, part)));
    bool named = !lacks(terms->node + pattern, TC_INFO_HAS_LOCAL_NAME);
    Alignment whole = {.open = named};
    align(terms, program, pattern, part, &whole);
    if (!whole.rearranged && !(*moves)->choices && apart(&whole, how, *remaining)) {
        *remaining -= whole.pairs + refusal;
        return TC_DECIDED_DECLINED;
    }
    TcStoredRule schema = *stored;
    /* Where the question says what the step makes, solve both sides of the
     * rule together. A value that only the result names is then known before
     * a premise asks for it, and a rule that cannot make this result stops. */
    TcTerm wanted = 0, *joined = NULL;
    if (focus->wanted && schema.takes == 1 && schema.makes == 1 && !schema.tells && !schema.check_count) {
        TcTerm made = program->term[schema.terms + 1 + schema.reads];
        TcDecision there = compared_as_written(terms, made, pattern) ?
            tc_positional_patterns(terms, program, made, made, remaining) : TC_DECIDED_DECLINED;
        if (there == TC_DECIDED_ADMITTED) {
            Focus inside = *focus;
            if (cut)
                inside.frames[inside.depth++] = (ContextFrame){
                    .parent = cut->frame, .item = cut->item, .spelling = cut->frame_names};
            there = wanted_part(terms, program, &inside, &wanted, remaining);
            if (there == TC_DECIDED_DECLINED) return there;
        }
        if (there == TC_DECIDED_NO_MEMORY || there == TC_DECIDED_INTERRUPTED) return there;
        if (wanted) {
            TcTerm sides[] = {pattern, made};
            joined = calloc((size_t)schema.reads + 2, sizeof(*joined));
            if (!joined) return TC_DECIDED_NO_MEMORY;
            memcpy(joined, program->term + schema.terms, ((size_t)schema.reads + 2) * sizeof(*joined));
            joined[0] = tc_expression(terms, sides, 2);
            if (!joined[0]) { free(joined); return TC_DECIDED_NO_MEMORY; }
        }
    }
    TcTerm given = schema.open_sort ? sort : 0;
    if (schema.open_sort && !given)
        given = tc_formation_sort(terms, program, part, focus->scope.name, focus->scope.count, remaining);
    TcCollectionSearch search = {.selection = (*moves)->choices, .source_sort = sort,
        .source_names = cut ? cut->part_names : focus->spelling};
    Firing whole_part = {.place = place, .rule = rule, .schema = schema, .part = part, .search = &search,
                         .sort = given, .scoped = scoped, .nested = nested, .binding_free = binding_free,
                         .unsorted = !scoped && rule_sort && !sort, .checked_input = !changes_sort};
    if (cut) whole_part.cut = *cut;
    PartStore store;
    if (!open_store(&store, program, how, &whole_part, (*moves)->witness)) {
        close_store(&store);
        free(joined);
        return TC_DECIDED_NO_MEMORY;
    }
    bool waits = store.table && store.reads;
    TcDecision decision;
    bool incomplete = false;
    size_t before = (*moves)->count;
    Firing view = whole_part;
    while ((decision = tc_collection_next(terms, &search, pattern, part, program, focus->scope.name,
                                          focus->scope.count, &view.view, remaining))
           == TC_DECIDED_ADMITTED) {
        uint64_t count;
        if (whole.rearranged) {
            Alignment seen = {.open = named};
            align(terms, program, pattern, view.view, &seen);
            if (apart(&seen, how, *remaining)) {
                *remaining -= refusal;
                decision = TC_DECIDED_DECLINED;
                continue;
            }
        }
        view.names = search.view_names;
        view.unformed = search.needs_formation;
        view.joined = NULL;
        if (wanted) {
            TcTerm ends[] = {view.view, wanted}, step = tc_expression(terms, ends, 2), known;
            decision = step ? tc_common_input(terms, joined[0], schema.locals, step, 0, &known, remaining) :
                              TC_DECIDED_NO_MEMORY;
            if (decision == TC_DECIDED_DECLINED) continue;
            if (decision == TC_DECIDED_NO_MEMORY) break;
            if (!*remaining) { decision = TC_DECIDED_INTERRUPTED; break; }
            if (decision == TC_DECIDED_ADMITTED) {
                TcSpelling pair[] = {search.view_names, tc_spelling(terms, wanted)};
                if (terms->spelling) view.names = tc_spell(terms, 0, NULL, 0, pair, 2);
                view.joined = joined;
                view.view = step;
            }
        }
        if (terms->spelling) store.image.port_names = tc_spell_cons(terms, 0, 0, view.names);
        store.firing = waits ? &view : NULL;
        store.written = store.again = store.opened = 0;
        decision = run_firing(terms, program, how, &view, &store, NULL, &count, remaining);
        Firing *firing = waits ? store.firing : &view;
        if (decision == TC_DECIDED_ADMITTED || decision == TC_DECIDED_INTERRUPTED) {
            if (decision == TC_DECIDED_INTERRUPTED) {
                incomplete = true;
                if (*remaining && schema.direction != TC_REWRITE && tc_has_binding(terms, pattern)) {
                    TcDecision ask = tc_premise_inverse(focus->table, program, schema);
                    if (ask == TC_DECIDED_ADMITTED) {
                        Focus inside = *focus;
                        if (cut)
                            inside.frames[inside.depth++] = (ContextFrame){
                                .parent = cut->frame, .item = cut->item, .spelling = cut->frame_names};
                        ask = seed_preimages(terms, program, &inside, part,
                                             program->term[schema.terms + 1 + schema.reads], remaining);
                    }
                    if (ask != TC_DECIDED_ADMITTED && ask != TC_DECIDED_DECLINED) { decision = ask; break; }
                }
            }
            size_t moved = (*moves)->count;
            decision = record_products(terms, program, firing, &store, store.reads ? store.produced : (size_t)count,
                                       &incomplete, moves, remaining);
            firing->fired |= (*moves)->count > moved;
        } else if (decision == TC_DECIDED_STORE_REFUSED) decision = TC_DECIDED_DECLINED;
        if (firing->number && !firing->waiting) free_firing(tc_waiting_firings(store.table), firing);
        if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) break;
    }
    if (incomplete && (decision == TC_DECIDED_DECLINED || decision == TC_DECIDED_ADMITTED))
        decision = TC_DECIDED_INTERRUPTED;
    if (decision == TC_DECIDED_DECLINED && (*moves)->count > before) decision = TC_DECIDED_ADMITTED;
    free(joined);
    close_store(&store);
    tc_collection_search_free(&search);
    return decision;
}

/* Go on with a firing at a premise that got an answer. */
static TcDecision continue_firing(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                  Firing *firing, uint32_t at, TcContextMoves **moves, bool *again,
                                  uint64_t *remaining) {
    aim(&firing->place->focus, program, firing->rule, 0);
    PartStore store;
    uint32_t premise = firing->premise[at].premise;
    TcMetAtom *met = calloc((size_t)premise + 1, sizeof(*met));
    TcDecision decision = TC_DECIDED_NO_MEMORY;
    if (!open_store(&store, program, how, firing, (*moves)->witness) || !met) goto done;
    met[0] = (TcMetAtom){1, firing->view, true};
    uint32_t choice = firing->premise[at].before;
    for (uint32_t i = premise; i-- > 0;) {
        Choice made = firing->choice[choice - 1];
        store.selected[i] = made.answer;
        store.met[i] = (MetPremise){choice, made.holds};
        met[i + 1] = (TcMetAtom){(uint64_t)i + 2, made.answer.statement, !made.holds};
        choice = made.before;
    }
    store.firing = firing;
    store.written = premise;
    store.again = at + 1;
    TcFiringPoint from = {firing->premise[at].value, firing->premise[at].values, met, premise + 1};
    uint64_t count;
    decision = run_firing(terms, program, how, firing, &store, &from, &count, remaining);
    if (decision == TC_DECIDED_ADMITTED || decision == TC_DECIDED_INTERRUPTED) {
        bool incomplete = decision == TC_DECIDED_INTERRUPTED;
        TcTerm pattern = program->term[firing->schema.terms];
        /* An equation that stays undecided is also tried from the other side. */
        if (incomplete && *remaining && firing->schema.direction != TC_REWRITE && tc_has_binding(terms, pattern))
            *again = true;
        size_t moved = (*moves)->count;
        decision = record_products(terms, program, firing, &store, store.produced, &incomplete, moves, remaining);
        /* The first step of a rule here shows where else it can be taken. */
        if ((*moves)->count > moved) {
            *again |= program->collections && !firing->fired;
            firing->fired = true;
        }
        if (incomplete && (decision == TC_DECIDED_DECLINED || decision == TC_DECIDED_ADMITTED))
            decision = TC_DECIDED_INTERRUPTED;
    } else if (decision == TC_DECIDED_STORE_REFUSED) decision = TC_DECIDED_DECLINED;
done:
    free(met);
    close_store(&store);
    return decision;
}

/* Go on in the order in which one search from the start would meet the new
 * answers. The next answers of a premise come after all that follows from
 * its earlier ones. */
static int awake_order(const void *left, const void *right) {
    const AwakePremise *a = left, *b = right;
    if (a->number != b->number) return a->number < b->number ? -1 : 1;
    if (a->premise == b->premise) return 0;
    const Firing *firing = a->firing;
    const WaitingPremise *first = &firing->premise[a->premise], *second = &firing->premise[b->premise];
    uint32_t x = first->before, y = second->before;
    for (uint32_t i = first->premise; i > second->premise; --i) x = firing->choice[x - 1].before;
    for (uint32_t i = second->premise; i > first->premise; --i) y = firing->choice[y - 1].before;
    if (x == y) return first->premise > second->premise ? -1 : 1;
    while (firing->choice[x - 1].before != firing->choice[y - 1].before) {
        x = firing->choice[x - 1].before;
        y = firing->choice[y - 1].before;
    }
    return x < y ? -1 : 1;
}

TcContextMoves *tc_resume_firings(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                  TcFirings *set, TcPremiseTable *table, bool witness, bool *again,
                                  uint64_t *remaining) {
    (void)table;
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) return NULL;
    moves->witness = witness;
    moves->status = TC_DECIDED_DECLINED;
    if (!set) return moves;
    for (size_t i = 0; set->generating && i < set->count; ++i)
        for (size_t j = 0; set->item[i] && j < set->item[i]->premises; ++j)
            if (set->item[i]->premise[j].generating) tc_wake_firing(set, (uint32_t)i, j);
    if (set->nawake > 1) qsort(set->awake, set->nawake, sizeof(*set->awake), awake_order);
    bool incomplete = false;
    TcDecision status = TC_DECIDED_DECLINED;
    for (size_t i = 0; i < set->nawake && !*again; ++i) {
        AwakePremise next = set->awake[i];
        Firing *firing = set->item[next.number];
        if (!firing || !firing->premise[next.premise].waits) continue;
        firing->premise[next.premise].awake = false;
        TcDecision fired = continue_firing(terms, program, how, firing, next.premise, &moves, again, remaining);
        if (!firing->waiting) free_firing(set, firing);
        if (fired == TC_DECIDED_INTERRUPTED && *remaining) incomplete = true;
        else if (fired == TC_DECIDED_ADMITTED) status = fired;
        else if (fired != TC_DECIDED_DECLINED) { status = fired; break; }
    }
    set->nawake = 0;
    moves->status = incomplete && (status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED) ?
        TC_DECIDED_INTERRUPTED : status;
    return moves;
}

/* k independent fields precede a vector hole. Without flattening they
 * consume exactly k elements. With flattening each is a nonempty piece,
 * or also the empty piece if the carrier has a unit. With no preceding
 * field the hole is always anchored at the beginning. */
static bool fits_port(uint32_t port, uint32_t start, const TcCollectionLaw *law) {
    if (port == UINT32_MAX || port == start) return true;
    return port && law && law->kind == TC_VECTOR && law->flatten && (law->unit || port < start);
}

static const TcCollectionLaw *contextual_carrier(const TcTerms *terms, const ProgramView *program,
                                                 TcTerm part, bool equational) {
    if (tc_kind(terms, part) != TC_EXPRESSION || !tc_length(terms, part)) return NULL;
    TcTerm head = tc_item(terms, part, 0);
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    if (!law || !law->flatten) return NULL;
    if (equational) return law;
    for (size_t i = 0; i < program->ports; ++i) {
        TcContextPort p = program->port[i];
        if (!p.equational && p.head == head && !p.body && (law->kind == TC_VECTOR || p.port == UINT32_MAX))
            return law;
    }
    return NULL;
}

static bool cut_allowed(const ProgramView *program, const TcCollectionLaw *law,
                        const TcCollectionCut *cut, bool equational) {
    if (equational || law->kind != TC_VECTOR) return true;
    uint32_t start = cut->item - 1;
    for (size_t i = 0; i < program->ports; ++i) {
        TcContextPort p = program->port[i];
        if (!p.equational && p.head == law->head && !p.body && fits_port(p.port, start, law))
            return true;
    }
    return false;
}

static size_t local_uses(const TcTerms *terms, TcTerm term, TcTerm local) {
    if (term == local) return 1;
    if (tc_kind(terms, term) != TC_EXPRESSION) return 0;
    size_t uses = 0;
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        uses += local_uses(terms, tc_item(terms, term, i), local);
    return uses;
}

/* The unknown that ends this carrier term as its remainder, or zero. */
static TcTerm carried_rest(const TcTerms *terms, TcTerm term, TcTerm head) {
    if (tc_kind(terms, term) != TC_EXPRESSION || tc_length(terms, term) < 2 || tc_item(terms, term, 0) != head) return 0;
    TcTerm last = tc_item(terms, term, tc_length(terms, term) - 1);
    if (!tc_form_head(terms, last, "@rest") || tc_length(terms, last) != 2) return 0;
    TcTerm rest = tc_item(terms, last, 1);
    return tc_kind(terms, rest) == TC_LOCAL ? rest : 0;
}

/* Whether contracting a part of a flattened bag gives nothing that the
 * whole does not give. A pattern that takes one member fits neither a
 * group nor the empty part, and the members are places of their own. A
 * rule that returns its remainder unchanged, and mentions it nowhere
 * else, takes the members outside the part into that remainder. Only
 * the address of the proof differs. The remainder of a vector is its
 * end alone, so a segment inside is another place. */
static bool whole_covers_parts(const TcTerms *terms, const ProgramView *program, uint32_t rule,
                               const TcCollectionLaw *law) {
    bool once = false;
    for (size_t i = 0; i < program->ports; ++i) once |= program->port[i].once && program->port[i].head == law->head;
    const TcStoredRule *schema = &program->rule[rule];
    if (!once || schema->direction != TC_REWRITE || !law->flatten || law->kind != TC_BAG ||
        schema->takes != 1 || schema->makes != 1) return false;
    const TcTerm *term = program->term + schema->terms;
    size_t count = (size_t)schema->takes + schema->reads + 2 * (size_t)schema->tells + schema->makes;
    if (tc_selects_one(terms, program, term[0], law)) return true;
    /* A raw collection is a value of another sort than any part. */
    if (tc_kind(terms, term[0]) == TC_EXPRESSION && tc_length(terms, term[0]) &&
        tc_item(terms, term[0], 0) != law->head &&
        tc_builtin_collection_kind(terms, tc_item(terms, term[0], 0)) != TC_NOT_COLLECTION) return true;
    TcTerm rest = carried_rest(terms, term[0], law->head);
    if (!rest || schema->check_count || carried_rest(terms, term[count - 1], law->head) != rest) return false;
    size_t uses = 0;
    for (size_t i = 0; i < count; ++i) uses += local_uses(terms, term[i], rest);
    return uses == 2;
}

/* FOCUS has the path from SUBJECT, the scope and the sort of SUBJECT, and what the premises need. */
static TcDecision open_place(TcTerms *terms, const ProgramView *program, TcTerm subject, Focus focus,
                             bool written_cut, bool written_place, Place **opening, uint64_t *remaining) {
    const TcContextSelector *ports = focus.path;
    TcOpenScope scope = focus.scope;
    TcTerm sort = focus.sort;
    size_t depth = focus.depth;
    Place *place = *opening = malloc(sizeof(*place));
    if (!place) return TC_DECIDED_NO_MEMORY;
    place->users = 1;
    place->focus = focus;
    place->focus.path = place->path = place->few_ports;
    place->focus.frames = NULL;
    place->opened = NULL;
    place->cut = NULL;
    place->cuts = place->cut_capacity = 0;
    place->search = (TcCollectionSearch){0};
    if (!subject || (depth && !ports)) return TC_DECIDED_DECLINED;
    if (!tc_ground(terms, subject)) return TC_DECIDED_INTERRUPTED;
    if (depth == SIZE_MAX || depth > SIZE_MAX - scope.count) return TC_DECIDED_NO_MEMORY;
    if (depth > 8) place->focus.path = place->path = calloc(depth, sizeof(*place->path));
    if (!place->path) return TC_DECIDED_NO_MEMORY;
    if (depth) memcpy(place->path, ports, depth * sizeof(*ports));
    /* A collection cut takes the last frame, after the path to its carrier. */
    ContextFrame *frames = place->focus.frames = depth < 8 ? place->few_frames : calloc(depth + 1, sizeof(*frames));
    size_t capacity = depth + scope.count;
    TcSortEntry *opened = place->opened = capacity <= 8 ? place->few_sorts : calloc(capacity, sizeof(*opened));
    if (!frames || !opened) return TC_DECIDED_NO_MEMORY;
    size_t openings = scope.count;
    if (openings) memcpy(opened, scope.name, openings * sizeof(*opened));
    TcBinder *binder = NULL;
    TcTerm part = subject;
    TcSpelling spelling = subject == program->displayed ? program->spelling : tc_spelling(terms, subject);
    TcDecision decision = TC_DECIDED_DECLINED;
    for (size_t i = 0; i < depth; ++i) {
        decision = TC_DECIDED_DECLINED;
        if (!*remaining) { decision = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        if (tc_kind(terms, part) != TC_EXPRESSION) goto done;
        uint32_t count = tc_length(terms, part);
        if (count < 2 || ports[i].port >= count - 1) goto done;
        uint32_t item = ports[i].port + 1;
        TcBinderTag kind = tc_binder_tag(terms, part);
        if (kind != TC_SYNTAX && kind != TC_BINDER_LAMBDA) goto done;
        if (kind == TC_BINDER_LAMBDA && count != 2) goto done;
        frames[i] = (ContextFrame){.parent = part, .item = item, .keep = ports[i].keep, .spelling = spelling};
        spelling = tc_spell_child(terms, spelling, item);
        TcTerm parent_head = tc_item(terms, part, 0);
        part = tc_item(terms, part, item);
        if (kind == TC_BINDER_LAMBDA) {
            if (!binder) binder = tc_binder_new(terms);
            TcTerm variable = binder ? tc_private_name(terms) : 0;
            frames[i].variable = variable;
            part = variable ? tc_binder_substitute(binder, part, variable) : 0;
            if (!part) { decision = TC_DECIDED_NO_MEMORY; goto done; }
            tc_remember_spelling(terms, part, spelling);
            TcTerm domain = 0, range = 0;
            TcDecision type = tc_function_scope(terms, &binder, sort, variable, &domain, &range, remaining);
            if (type == TC_DECIDED_DECLINED)
                domain = i ? opening_sort(terms, program, &frames[i - 1]) : 0;
            else if (type != TC_DECIDED_ADMITTED) { decision = type; goto done; }
            if (domain) opened[openings++] = (TcSortEntry){variable, domain};
            sort = range;
        } else {
            const TcConstructor *constructor = tc_constructor(program, parent_head);
            if (tc_form_head(terms, frames[i].parent, "@bind")) {
                if (item != 2) goto done;
                decision = tc_block_type(terms, sort, frames[i].parent, &sort, remaining);
                if (decision != TC_DECIDED_ADMITTED) goto done;
            } else if (constructor && constructor->dependent) {
                ContextFrame *frame = &frames[i];
                frame->openings = openings;
                decision = tc_constructor_type_at(terms, constructor, frame->parent,
                                                  constructor->fields, &frame->dependent_sort, remaining);
                if (decision != TC_DECIDED_ADMITTED) goto done;
                decision = tc_formed_in(terms, program, frame->parent, frame->dependent_sort,
                                        (TcOpenScope){opened, openings}, remaining);
                if (decision != TC_DECIDED_ADMITTED) goto done;
                decision = tc_constructor_type_at(terms, constructor, frame->parent, ports[i].port, &sort, remaining);
                if (decision != TC_DECIDED_ADMITTED) goto done;
            } else {
                const TcContextPort *field = tc_port(program, parent_head, ports[i].port, true);
                sort = field ? field->sort : tc_element_sort(terms, program, parent_head);
            }
        }
    }
    /* Opening a binder can reorder the members of its body. A cut
     * inside an explicit representative uses the representative's
     * coordinates in both enumeration and replay. Normalize the chosen
     * part only after taking that cut. The root match uses normal form. */
    place->carrier = part;
    place->carrier_names = spelling;
    decision = TC_DECIDED_ADMITTED;
    if (!written_cut) {
        decision = tc_normalize_presented(terms, part, false, program, &part, &spelling, remaining);
        if (!written_place) { place->carrier = part; place->carrier_names = spelling; }
    }
    place->part = part;
    place->focus.sort = sort;
    place->focus.spelling = spelling;
    place->focus.scope = (TcOpenScope){opened, openings};
done:
    tc_binder_free(binder);
    return decision;
}

/* The cut after the first INDEX ones. The first rule tried here finds it. */
static TcDecision place_cut(TcTerms *terms, Place *place, size_t index, const TcCollectionLaw *law, bool witness,
                            TcCollectionCut *cut, uint64_t *remaining) {
    if (index < place->cuts) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        --*remaining;
        *cut = place->cut[index];
        return cut->part ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    if (!room_for((void **)&place->cut, place->cuts, &place->cut_capacity, sizeof(*place->cut)))
        return TC_DECIDED_NO_MEMORY;
    *cut = (TcCollectionCut){0};
    TcDecision status = tc_collection_cut_next(terms, &place->search, place->carrier, law, (TcCutSize){0, UINT32_MAX},
                                               witness, place->carrier_names, cut, remaining);
    if (status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED) place->cut[place->cuts++] = *cut;
    return status;
}

/* The unknown r of a collection {.., ...r} of LAW that names it once; zero otherwise. */
static TcTerm sole_rest(const TcTerms *terms, TcTerm term, const TcCollectionLaw *law) {
    if (tc_kind(terms, term) != TC_EXPRESSION || !tc_length(terms, term) || tc_item(terms, term, 0) != law->head) return 0;
    uint32_t at = 0;
    for (uint32_t i = 1; i < tc_length(terms, term); ++i) {
        if (!tc_form_head(terms, tc_item(terms, term, i), "@rest")) continue;
        if (at) return 0;
        at = i;
    }
    TcTerm rest = at ? tc_item(terms, tc_item(terms, term, at), 1) : 0;
    if (!rest || tc_kind(terms, rest) != TC_LOCAL) return 0;
    for (uint32_t i = 1; i < tc_length(terms, term); ++i)
        if (i != at && tc_occurs(terms, rest, tc_item(terms, term, i))) return 0;
    return rest;
}

/* A rule {a, .., ...r} ~> {b, .., ...r} that speaks of the other members nowhere else. The step that it takes among some
 * members of a bag or a set it also takes among all of them, with the others in r. A vector has them on both sides. */
static bool passes_rest(const TcTerms *terms, const ProgramView *program, uint32_t rule, const TcCollectionLaw *law) {
    const TcStoredRule *stored = &program->rule[rule];
    if (law->kind == TC_VECTOR || stored->takes != 1 || stored->makes != 1 || stored->check_count) return false;
    const TcTerm *term = program->term + stored->terms;
    size_t between = (size_t)stored->reads + 2 * (size_t)stored->tells;
    TcTerm rest = sole_rest(terms, term[0], law);
    if (!rest || sole_rest(terms, term[1 + between], law) != rest) return false;
    for (size_t i = 1; i <= between; ++i)
        if (tc_occurs(terms, rest, term[i])) return false;
    return true;
}

/* The cuts of a carrier that a rule can meet, by their number of members. A left side with a fixed constructor of its
 * own meets at most the unit, which is the cut without members. One that lists fixed members needs as many. A rule that
 * passes the others on takes each step at the whole carrier, so its cuts matter only to who asks for every proof. */
static TcCutSize cuts_met(const TcTerms *terms, const ProgramView *program, uint32_t rule, const TcCollectionLaw *law) {
    const TcCutSize every = {0, UINT32_MAX}, none = {1, 0}, empty = {0, 0};
    const TcStoredRule *stored = &program->rule[rule];
    if (law->kind == TC_VECTOR || !stored->takes) return every;
    TcTerm pattern = program->term[stored->terms], head = fixed_head(terms, program, pattern);
    if (head) {
        TcTerm unit = law->unit ? fixed_head(terms, program, law->unit) : 0;
        return law->unit && (!unit || unit == head) ? empty : none;
    }
    if (tc_kind(terms, pattern) != TC_EXPRESSION || !tc_length(terms, pattern) || tc_item(terms, pattern, 0) != law->head)
        return every;
    if (!program->proof_alternatives && passes_rest(terms, program, rule, law)) return none;
    uint32_t fields = tc_length(terms, pattern) - 1;
    for (uint32_t i = 1; i <= fields; ++i) {
        TcTerm field = tc_item(terms, pattern, i);
        if (tc_form_head(terms, field, "@rest") || tc_member_mode(terms, program, field, law) != TC_FIXED_MEMBER)
            return every;
    }
    return law->kind == TC_SET && fields ? (TcCutSize){1, fields} : (TcCutSize){fields, fields};
}

/* The steps of a rule at an open place: at the part itself and, in a flattened carrier, at its cuts. A carrier has as
 * many cuts as subsets, so only those are asked for that the rule can meet. */
static TcDecision contract_place(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                 const TcInterpretation *how, Place *place, bool search_cuts, TcTerm selection,
                                 bool written_place, TcTerm other, TcPlaces places,
                                 TcContextMoves **moves, uint64_t *remaining) {
    aim(&place->focus, program, rule, other);
    TcTerm part = place->part, carrier = place->carrier;
    TcSpelling carrier_names = place->carrier_names;
    TcDecision decision;
    size_t before = (*moves)->count;
    bool all_places = places == TC_COMPATIBLE_PLACES || program->rule[rule].direction != TC_REWRITE;
    const TcCollectionLaw *law = program->collections && (search_cuts || selection) ?
        contextual_carrier(terms, program, carrier, all_places) : NULL;
    if (selection) {
        TcCollectionCut cut;
        decision = law ? tc_collection_cut_at(terms, carrier, law, selection, carrier_names, &cut, remaining) : TC_DECIDED_DECLINED;
        if (decision == TC_DECIDED_ADMITTED && !cut_allowed(program, law, &cut, all_places))
            decision = TC_DECIDED_DECLINED;
        if (decision == TC_DECIDED_ADMITTED && written_place)
            decision = tc_normalize_presented(terms, cut.part, false, program, &cut.part, &cut.part_names, remaining);
        if (decision == TC_DECIDED_ADMITTED)
            decision = contract_part(terms, program, rule, how, cut.part, &cut, place, moves, remaining);
        return decision;
    }
    decision = contract_part(terms, program, rule, how, part, NULL, place, moves, remaining);
    if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) return decision;
    TcCutSize size = !law ? (TcCutSize){1, 0} : how->shortcuts == TC_SHORTCUTS_NONE ? (TcCutSize){0, UINT32_MAX} :
        cuts_met(terms, program, rule, law);
    if (law && whole_covers_parts(terms, program, rule, law)) size = (TcCutSize){1, 0};
    if (size.least <= size.most) {
        TcCollectionCut cut;
        TcCollectionSearch search = {0};
        bool every = !size.least && size.most == UINT32_MAX;
        for (size_t i = 0; (decision = every ? place_cut(terms, place, i, law, (*moves)->witness, &cut, remaining) :
                                tc_collection_cut_next(terms, &search, carrier, law, size, (*moves)->witness,
                                                       carrier_names, &cut, remaining)) == TC_DECIDED_ADMITTED; ++i) {
            if (!cut_allowed(program, law, &cut, all_places)) continue;
            if (carrier != part) {
                decision = tc_normalize_presented(terms, cut.part, false, program,
                                                  &cut.part, &cut.part_names, remaining);
                if (decision != TC_DECIDED_ADMITTED) break;
            }
            decision = contract_part(terms, program, rule, how, cut.part, &cut, place, moves, remaining);
            if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) break;
        }
        tc_collection_search_free(&search);
    }
    if (decision == TC_DECIDED_DECLINED && (*moves)->count > before) decision = TC_DECIDED_ADMITTED;
    return decision;
}

static TcDecision contract_at(TcTerms *terms, const ProgramView *program, uint32_t rule,
                              const TcInterpretation *how, TcTerm subject, const TcContextSelector *ports,
                              size_t depth, bool search_cuts, TcTerm selection, bool written_place,
                              TcTerm sort, TcTerm other, TcPlaces places,
                              TcPremiseTable *table, TcTerm premises, TcOpenScope scope,
                              const TcProofRead *read, TcContextMoves **moves, uint64_t *remaining) {
    Place *place;
    Focus focus = {.path = ports, .depth = depth, .scope = scope, .sort = sort, .root_sort = sort,
                   .table = table, .premises = premises, .read = read, .representative = written_place ? subject : 0};
    TcDecision decision = open_place(terms, program, subject, focus, written_place && selection, written_place,
                                     &place, remaining);
    if (decision == TC_DECIDED_ADMITTED)
        decision = contract_place(terms, program, rule, how, place, search_cuts, selection, written_place,
                                  other, places, moves, remaining);
    close_place(place);
    return decision;
}

static TcDecision contract_one(TcTerms *terms, const ProgramView *program, uint32_t rule,
                               const TcInterpretation *how, TcTerm subject, const TcContextSelector *path,
                               size_t depth, TcTerm premises, TcOpenScope scope, TcContextMove *result, uint64_t *remaining) {
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) return TC_DECIDED_NO_MEMORY;
    TcDecision status = contract_at(terms, program, rule, how, subject, path, depth, false, 0, false, 0, 0,
                                    TC_DECLARED_PLACES, NULL, premises, scope, NULL, &moves, remaining);
    if (status == TC_DECIDED_ADMITTED) {
        if (moves->count == 1) *result = moves->move[0];
        else status = TC_DECIDED_INTERRUPTED;
    }
    tc_contextual_free(moves);
    return status;
}

TcDecision tc_contract_root(TcTerms *terms, const ProgramView *program, uint32_t rule,
                            const TcInterpretation *how, TcTerm subject, TcTerm premises,
                            TcContextMove *result, uint64_t *remaining) {
    *result = (TcContextMove){0};
    if (rule >= program->rules) return TC_DECIDED_DECLINED;
    TcStoredRule schema = program->rule[rule];
    if (!schema.contextual || schema.direction != TC_REWRITE || schema.takes != 1 || schema.makes != 1 ||
        (premises && (!tc_form_head(terms, premises, "premises") ||
                      tc_length(terms, premises) - 1 != schema.reads))) return TC_DECIDED_DECLINED;
    /* A client may point into a collection. Other premises must be
     * established by the interpreter, never by an unchecked fact. */
    for (uint32_t j = 1; premises && j < tc_length(terms, premises); ++j)
        if (!tc_form_head(terms, tc_item(terms, premises, j), "member-proof"))
            return TC_DECIDED_DECLINED;
    if (schema.sort && !uses_sort_scheme(terms, &schema)) {
        TcDecision status = tc_formed_at(terms, program, subject, schema.sort, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    return contract_one(terms, program, rule, how, subject, NULL, 0, premises, (TcOpenScope){0}, result, remaining);
}

TcDecision tc_contract_definition(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                  const TcInterpretation *how, TcTerm subject, TcOpenScope scope,
                                  TcTerm *result, uint64_t *remaining) {
    if (rule >= program->rules || program->rule[rule].direction == TC_REWRITE ||
        program->rule[rule].reads) return TC_DECIDED_DECLINED;
    TcContextMove selected = {0};
    TcDecision status = contract_one(terms, program, rule, how, subject, NULL, 0, 0, scope, &selected, remaining);
    *result = selected.value;
    return status;
}

TcDecision tc_contract_at_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                  const TcInterpretation *how, TcTerm subject, const uint32_t *ports,
                                  size_t depth, TcTerm *result, uint64_t *remaining) {
    *result = 0;
    if (rule >= program->rules || program->rule[rule].takes != 1) return TC_DECIDED_DECLINED;
    if (depth && !ports) return TC_DECIDED_DECLINED;
    TcContextSelector local[8] = {0};
    TcContextSelector *path = depth <= 8 ? local : calloc(depth, sizeof(*path));
    if (!path) return TC_DECIDED_NO_MEMORY;
    for (size_t i = 0; i < depth; ++i) path[i] = (TcContextSelector){.port = ports[i]};
    TcContextMove selected = {0};
    TcDecision status = contract_one(terms, program, rule, how, subject, path, depth, 0, (TcOpenScope){0}, &selected, remaining);
    if (path != local) free(path);
    *result = selected.value;
    return status;
}

typedef struct {
    TcTerm part;
    uint32_t next, keep_next;
    bool opens_body;
} PartVisit;

bool tc_contextual_move(const TcContextMoves *moves, size_t index, TcTerm *value, uint32_t *spelling) {
    *spelling = index < moves->count ? moves->move[index].spelling : 0;
    *value = index < moves->count ? moves->move[index].value : 0;
    return *value != 0;
}

TcDecision tc_contextual_status(const TcContextMoves *moves) { return moves->status; }

void tc_contextual_free(TcContextMoves *moves) {
    free(moves);
}

const TcContextSelector *tc_move_place(const TcContextMoves *moves, TcContextMove move) {
    return move.depth ? (const TcContextSelector *)(moves->move + moves->capacity) + move.place : NULL;
}

bool tc_record_move(TcContextMoves **sequence, TcContextMove move, const TcContextSelector *place) {
    TcContextMoves *moves = *sequence;
    size_t depth = moves->witness ? move.depth : 0;
    size_t capacity = moves->capacity;
    if (moves->count == capacity) {
        if (capacity > (SIZE_MAX - sizeof(*moves)) / 2 / sizeof(*moves->move)) return false;
        capacity = capacity ? 2 * capacity : 8;
    }
    size_t start = moves->places_count;
    size_t end = sizeof(*moves) + capacity * sizeof(*moves->move);
    size_t limit = (SIZE_MAX - end) / sizeof(*place);
    if (start > limit || depth > limit - start) return false;
    size_t length = start + depth, places_capacity = moves->places_capacity;
    if (length > places_capacity) places_capacity = length <= limit / 2 ? length * 2 : length;
    if (places_capacity > limit) places_capacity = length;
    if (capacity != moves->capacity || places_capacity != moves->places_capacity) {
        TcContextMoves *grown = realloc(moves, end + places_capacity * sizeof(*place));
        if (!grown) return false;
        *sequence = moves = grown;
        if (capacity != moves->capacity && start)
            memmove(moves->move + capacity, moves->move + moves->capacity, start * sizeof(*place));
        moves->capacity = capacity;
        moves->places_capacity = places_capacity;
    }
    if (depth) memcpy((TcContextSelector *)(moves->move + capacity) + start, place, depth * sizeof(*place));
    moves->places_count = length;
    move.place = start;
    move.depth = depth;
    moves->move[moves->count++] = move;
    return true;
}

static bool permits(const ProgramView *program, TcTerm head, uint32_t port,
                    bool binder, bool equational, bool *opens_body) {
    bool allowed = false;
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    *opens_body = false;
    for (size_t i = 0; i < program->ports; ++i) {
        TcContextPort p = program->port[i];
        if (p.equational != equational || p.head != head || !fits_port(p.port, port, p.body ? NULL : law)) continue;
        if (!p.body || binder) allowed = true;
        if (p.body && binder) *opens_body = true;
    }
    return allowed;
}

static bool child_allowed(const TcTerms *terms, const ProgramView *program, TcTerm parent,
                          uint32_t item, bool equational, TcPlaces places, bool parent_open, bool *opens_body) {
    TcTerm head = tc_item(terms, parent, 0), child = tc_item(terms, parent, item);
    /* An unknown rest is not a member, so no context has its hole there. */
    if (tc_form_head(terms, child, "@rest")) return *opens_body = false;
    bool binder = (tc_binder_tag(terms, child) == TC_BINDER_LAMBDA && tc_length(terms, child) == 2) ||
                  tc_form_head(terms, child, "@bind");
    if (tc_form_head(terms, parent, "@bind")) {
        *opens_body = binder;
        return item == 2 && (equational || places == TC_COMPATIBLE_PLACES || parent_open);
    }
    bool named = permits(program, head, item - 1, binder, equational, opens_body);
    if (!equational && places == TC_COMPATIBLE_PLACES) {
        bool body = false;
        named |= permits(program, head, item - 1, binder, true, &body);
        *opens_body |= body;
    }
    if (equational || places == TC_COMPATIBLE_PLACES) {
        const TcConstructor *constructor = tc_constructor(program, head);
        if ((constructor && constructor->dependent) || tc_element_sort(terms, program, head) ||
            (item == 1 && tc_binder_tag(terms, parent) == TC_BINDER_LAMBDA)) named = true;
    }
    bool allowed = named || parent_open;
    if ((equational || places == TC_COMPATIBLE_PLACES || parent_open) && allowed && binder) *opens_body = true;
    return allowed;
}

static bool can_keep(const TcTerms *terms, const ProgramView *program, TcTerm parent) {
    TcTerm head = tc_item(terms, parent, 0);
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    return (law ? law->kind : tc_builtin_collection_kind(terms, head)) == TC_SET;
}

size_t tc_replay_bucket(const char *text, size_t length, size_t mask) {
    uint32_t hash = UINT32_C(2166136261);
    for (size_t i = 0; i < length; ++i) hash = (hash ^ (uint8_t)text[i]) * UINT32_C(16777619);
    return hash & mask;
}

/* Search and replay must agree on every port, including the ones
 * exposed by a different representative of a flattened collection. */
static bool permitted_path(const TcTerms *terms, const ProgramView *program,
                           TcTerm source, const TcContextSelector *path, size_t depth,
                           bool equational, TcPlaces places, TcTerm enclosing) {
    bool open = false;
    TcTerm at = source;
    /* A step beneath a rigid constructor preserves that constructor.
     * Use normalized endpoints. A collection, cancellation or explicit
     * representative can change the positions, so defer to replay there. */
    for (size_t i = 0; i < depth; ++i) {
        uint32_t port = path[i].port;
        if (tc_kind(terms, at) != TC_EXPRESSION || !tc_length(terms, at) || port >= tc_length(terms, at) - 1 ||
            (path[i].keep && !can_keep(terms, program, at)) ||
            !child_allowed(terms, program, at, port + 1, equational, places, open, &open)) return false;
        if (enclosing) {
            TcTerm head = tc_item(terms, at, 0);
            if (tc_collection_law(program->collection, program->collections, head) ||
                tc_builtin_collection_kind(terms, head) || !tc_constructor(program, head)) {
                enclosing = 0;
            } else {
                if (tc_kind(terms, enclosing) != TC_EXPRESSION || tc_length(terms, enclosing) != tc_length(terms, at) ||
                    tc_item(terms, enclosing, 0) != head) return false;
                enclosing = tc_item(terms, enclosing, port + 1);
            }
        }
        at = tc_item(terms, at, port + 1);
    }
    return !open || equational;
}

TcDecision tc_replay_move(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm source, TcTerm sort, TcTerm written, TcTerm target, TcTerm target_sort,
                          TcDirection direction, TcTerm label,
                          const TcContextSelector *path, size_t depth, TcTerm cut, TcTerm choices, TcTerm premises,
                          TcOpenScope scope, const TcProofRead *read, bool written_place, TcPlaces places,
                          TcTerm *edge, uint64_t *remaining) {
    bool equational = direction != TC_REWRITE;
    TcInterpretation local = *how;
    local.internal = tc_premise_policy(how->internal, equational);
    TcTerm enclosing = !written_place && !program->cancellation.outer ? target : 0;
    if (!permitted_path(terms, program, source, path, depth, equational, places, enclosing))
        return TC_DECIDED_DECLINED;
    uint32_t wanted = UINT32_MAX;
    if (tc_form_head(terms, label, "occurrence") && tc_length(terms, label) == 3) {
        TcTerm ordinal = tc_item(terms, label, 1);
        if (tc_kind(terms, ordinal) != TC_INTEGER || tc_value(terms, ordinal) < 0 ||
            tc_value(terms, ordinal) >= UINT32_MAX) return TC_DECIDED_DECLINED;
        wanted = (uint32_t)tc_value(terms, ordinal);
        label = tc_item(terms, label, 2);
    }
    TcKind label_kind = tc_kind(terms, label);
    if (label_kind != TC_SYMBOL && label_kind != TC_STRING) return TC_DECIDED_DECLINED;
    bool incomplete = false;
    const TcReplayIndex *index = program->replay_index;
    uint32_t candidate = 0, occurrence = 0;
    if (index) {
        size_t n;
        const char *bytes = tc_bytes(terms, label, &n);
        candidate = index->head[tc_replay_bucket(bytes, n, index->mask)];
    }
    for (uint32_t scan = 0; index ? candidate != 0 : scan < program->rules;) {
        uint32_t i = index ? candidate - 1 : scan++;
        if (index) candidate = index->next[i];
        TcStoredRule rule = program->rule[i];
        const char *declared = program->name + rule.name;
        /* Matching an instance can extend the string arena. */
        size_t length;
        const char *name = tc_bytes(terms, label, &length);
        if (rule.direction != direction || strlen(declared) != length || memcmp(declared, name, length)) continue;
        /* Both scans visit the declaration's instances in written order.
         * Count before inspecting the premises, sorts or matching result. */
        uint32_t ordinal = occurrence++;
        if (wanted != UINT32_MAX && ordinal != wanted) continue;
        if (rule.reads != (premises ? tc_length(terms, premises) - 1 : 0)) continue;
        TcTerm other = equational ? written : 0;
        TcContextMoves *moves = calloc(1, sizeof(*moves));
        if (!moves) return TC_DECIDED_NO_MEMORY;
        moves->witness = read && read->citation;
        moves->choices = choices;
        TcDecision status = contract_at(terms, program, i, &local, source, path, depth, false, cut,
                                        written_place, sort, other, places, NULL, premises, scope, read, &moves, remaining);
        for (size_t j = 0; j < moves->count; ++j) {
            TcContextMove move = moves->move[j];
            if (move.value != target || (move.sort && move.sort != target_sort)) continue;
            if (edge) *edge = tc_witness_edge(terms, program, move, tc_move_place(moves, move));
            if (edge && *edge && program->proof_occurrences) {
                TcTerm fields[5];
                uint32_t count = tc_length(terms, *edge);
                for (uint32_t k = 0; k < count; ++k) fields[k] = tc_item(terms, *edge, k);
                TcTerm site[] = {tc_symbol(terms, "occurrence", 10), tc_integer(terms, ordinal), fields[1]};
                fields[1] = tc_expression(terms, site, 3);
                *edge = fields[1] ? tc_expression(terms, fields, count) : 0;
            }
            tc_contextual_free(moves);
            return edge && !*edge ? TC_DECIDED_NO_MEMORY : TC_DECIDED_ADMITTED;
        }
        tc_contextual_free(moves);
        if (status == TC_DECIDED_INTERRUPTED) incomplete = true;
        else if (status != TC_DECIDED_ADMITTED && status != TC_DECIDED_DECLINED) return status;
    }
    return incomplete ? TC_DECIDED_INTERRUPTED : TC_DECIDED_DECLINED;
}

/* A store may contain ground facts outside the object signature.
 * Such a head has no typed contraction and no authorized subterm. A
 * malformed application of a declared head still needs a verdict. */
bool tc_passive_atom(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    if (!tc_ground(terms, term)) return false;
    /* The outer scope of a declaration and the two inverse forms
     * need no object sort of their own. An unsorted contextual
     * rewrite can still mention the whole form explicitly. */
    TcBinderTag form = tc_binder_tag(terms, term);
    bool external = form == TC_BINDER_QUOTE || form == TC_BINDER_DROP ||
        (form == TC_BINDER_LAMBDA && terms->rewrite_label && tc_constructor(program, terms->rewrite_label));
    TcTerm head = tc_kind(terms, term) == TC_EXPRESSION && tc_length(terms, term) ?
                  tc_item(terms, term, 0) : term;
    TcKind kind = tc_kind(terms, head);
    if ((!external && kind != TC_SYMBOL && kind != TC_STRING && kind != TC_INTEGER) ||
        tc_constructor(program, head) || tc_builtin_collection_kind(terms, head) ||
        tc_collection_law(program->collection, program->collections, head)) return false;
    for (size_t i = 0; i < program->ports; ++i)
        if (program->port[i].head == head) return false;
    for (size_t i = 0; i < program->rules; ++i)
        if (program->rule[i].contextual && !program->rule[i].sort) return false;
    return true;
}

/* In a raw program a result sort alone may just choose a collection
 * carrier. State normalization and reduction must agree on whether a
 * whole object formation is available. */
bool tc_typed_rewrites(const ProgramView *program) {
    bool typed = program->object_signature != 0;
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (!rule.contextual || rule.direction != TC_REWRITE) continue;
        if (!rule.sort) return false;
        typed = true;
    }
    return typed;
}

static TcContextMoves *state_moves(TcTerms *terms, const ProgramView *program,
                               const TcInterpretation *how, TcTerm subject, uint64_t *remaining,
                               const TcTerm *atoms, size_t count) {
    TcTerm declared = tc_formation_sort(terms, program, subject, NULL, 0, remaining);
    if (!declared && tc_passive_atom(terms, program, subject)) {
        TcContextMoves *moves = calloc(1, sizeof(*moves));
        if (moves) moves->status = TC_DECIDED_DECLINED;
        return moves;
    }
    if ((program->equations && !program->cancellation.outer) || (how->conditions && declared))
        return tc_state_reductions(terms, program, how, subject, declared, atoms, count, remaining);
    TcTerm sort = tc_typed_rewrites(program) ? declared : 0;
    if (sort) {
        TcDecision status = tc_formed_at(terms, program, subject, sort, remaining);
        if (status != TC_DECIDED_ADMITTED) {
            TcContextMoves *moves = calloc(1, sizeof(*moves));
            bool code = tc_length(terms, subject) && tc_item(terms, subject, 0) == terms->rewrite_label;
            if (moves) moves->status = status == TC_DECIDED_DECLINED && !code ? TC_DECIDED_INTERRUPTED : status;
            return moves;
        }
    }
    return tc_labeled_moves(terms, program, how, subject, sort, false, false, remaining);
}

/* Contextual steps replace one occurrence. Discharge the extra read
 * against the same entry space, keeping the subject distinct. Each
 * admitted rewrite then has exactly the ordinary contextual interface
 * (one left side, its premises, one right side). Preserve rule numbers
 * for nested premises and never publish this selection in a shared index. */
TcContextMoves *tc_state_moves(TcTerms *terms, const ProgramView *program,
                               const TcInterpretation *how, TcTerm subject, uint64_t *remaining,
                               const TcTerm *atoms, size_t count) {
    if (!program->stored_contexts)
        return state_moves(terms, program, how, subject, remaining, atoms, count);
    TcStoredRule *rules = malloc(program->rules * sizeof *rules);
    TcTerm *fields = malloc(program->terms * sizeof *fields);
    if (!rules || !fields) { free(rules); free(fields); return NULL; }
    memcpy(rules, program->rule, program->rules * sizeof *rules);
    memcpy(fields, program->term, program->terms * sizeof *fields);
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule *r = rules + i;
        if (!r->contextual || !r->self) continue;
        TcTerm code = fields[r->terms + 1];
        size_t needed = code == subject ? 2 : 1;
        for (size_t k = 0; needed && k < count; ++k)
            if (atoms[k] == code) --needed;
        r->contextual = needed == 0;
        r->self = r->reads = 0;
        fields[r->terms + 1] = fields[r->terms + 2];
    }
    ProgramView selected = *program;
    selected.rule = rules;
    selected.term = fields;
    selected.index = NULL;
    selected.stored_contexts = false;
    TcContextMoves *moves = state_moves(terms, &selected, how, subject, remaining, atoms, count);
    free(fields);
    free(rules);
    return moves;
}

TcContextMoves *tc_labeled_moves(TcTerms *terms, const ProgramView *program,
                                 const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                 bool equational, bool witness, uint64_t *remaining) {
    const TcRuleIndex *index = rule_index(terms, program);
    bool premised = index && index->premised[equational];
    for (size_t i = 0; !index && !premised && i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        premised = rule.contextual && rule.reads && (rule.direction != TC_REWRITE) == equational;
    }
    if (premised) return tc_derive_moves(terms, program, how, subject, sort,
                                         equational ? TC_EQUATION_EDGE : TC_STEP_EDGE, witness, remaining);
    return tc_labeled_moves_in(terms, program, how, subject, sort, equational,
                               TC_DECLARED_PLACES, witness, NULL, (TcOpenScope){0}, NULL, remaining);
}

/* One choice inserts a singleton around the original subterm at a
 * prefix of a firing. Earlier choices are closer to the root. */
typedef struct {
    size_t site, law;
    bool merged;
} Singleton;

/* Lay out all insertions together, preserving the original member
 * positions and the order in which the binders will open. */
static TcTerm present_singletons(TcTerms *terms, const ProgramView *program,
                                 const PartVisit *visit, TcTerm part,
                                 const TcContextSelector *path, size_t depth,
                                 const Singleton *choices, size_t count,
                                 TcContextSelector *extended) {
    size_t pos = depth + count;
    for (;;) {
        while (count && choices[count-1].site == depth) {
            const TcCollectionLaw *law = &program->collection[choices[--count].law];
            TcTerm fields[] = {law->head,part};
            part = tc_expression(terms, fields, 2);
            if (!part) return 0;
            extended[--pos] = (TcContextSelector){.keep = law->flatten};
        }
        if (!depth) return part;
        --depth;
        ContextFrame frame = {.parent = visit[depth].part, .item = path[depth].port + 1};
        part = fill(terms, &frame, part);
        if (!part) return 0;
        extended[--pos] = path[depth];
    }
}

/* Flattening hides the context that can retain a copy of the old
 * value while a rule changes another copy. The choices at different
 * prefixes are independent. Adjacent copies of the same operator
 * coalesce. Distinct operators may alternate without a last depth.
 * A non-flattening carrier also hides a singleton of its own unit.
 * Rebuilding it acts at the member without retaining a second copy. */
static TcDecision singleton_contexts(TcTerms *terms, const ProgramView *program,
                                     const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                     uint32_t rule, const PartVisit *visit, TcTerm part,
                                     const TcContextSelector *path, size_t depth,
                                     TcPlaces places, TcPremiseTable *table, TcOpenScope scope,
                                     TcContextMoves **moves, uint64_t *remaining) {
    bool equation = program->rule[rule].direction != TC_REWRITE;
    bool pending = false;
    Singleton *choices = NULL;
    TcContextSelector *extended = NULL;
    size_t site = 0, index = 0, used = 0, capacity = 0;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (;;) {
        if (index == program->collections) {
            if (site < depth && (!used || !choices[used-1].merged)) {
                ++site;
                index = 0;
                continue;
            }
            if (!used) break;
            --used;
            site = choices[used].site;
            index = choices[used].law + 1;
            continue;
        }
        size_t j = index++;
        const TcCollectionLaw *law = &program->collection[j];
        TcTerm member = site == depth ? part : visit[site].part;
        if (law->flatten ? (law->kind != TC_SET || member == law->unit) : member != law->unit) continue;
        if (!equation && places != TC_COMPATIBLE_PLACES && !descends(program, law->head)) continue;
        if (!site && sort && law->sort && sort != law->sort) continue;
        bool repeat = used && choices[used-1].site == site;
        if (repeat) {
            const TcCollectionLaw *prior = &program->collection[choices[used-1].law];
            if (law->flatten && prior->head == law->head) continue;
            if (prior->sort && law->sort && prior->sort != law->sort) continue;
        } else if (law->flatten && site && tc_item(terms, visit[site-1].part, 0) == law->head) continue;
        /* A visible set already offers a cut retaining the whole
         * selection. Another head between it and this frame makes the
         * frame observable, so keep looking at this same position. */
        bool merged = law->flatten && tc_kind(terms, member) == TC_EXPRESSION && tc_length(terms, member) &&
                      tc_item(terms, member, 0) == law->head;
        if (merged && program->collections == 1) continue;
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        if (used == capacity) {
            size_t next = capacity ? capacity * 2 : 4;
            if (next <= capacity || next > SIZE_MAX / sizeof(*choices) ||
                depth > SIZE_MAX / sizeof(*extended) || next > SIZE_MAX / sizeof(*extended) - depth) {
                status = TC_DECIDED_NO_MEMORY;
                break;
            }
            Singleton *grown = realloc(choices, next * sizeof(*choices));
            if (!grown) { status = TC_DECIDED_NO_MEMORY; break; }
            choices = grown;
            TcContextSelector *slots = realloc(extended, (depth + next) * sizeof(*extended));
            if (!slots) { status = TC_DECIDED_NO_MEMORY; break; }
            extended = slots;
            capacity = next;
        }
        choices[used] = (Singleton){site,j,merged};
        if (merged) { ++used; index = 0; continue; }
        size_t length = depth + used + 1;
        TcTerm shown = present_singletons(terms, program, visit, part, path, depth, choices, used + 1, extended);
        if (!shown) { status = TC_DECIDED_NO_MEMORY; break; }
        if (!permitted_path(terms, program, shown, extended, length, equation, places, 0)) continue;
        status = tc_formed_in(terms, program, shown, sort, scope, remaining);
        if (status == TC_DECIDED_DECLINED) { status = TC_DECIDED_ADMITTED; continue; }
        if (status != TC_DECIDED_ADMITTED) break;
        TcTerm normalized;
        status = tc_normalize_value(terms, shown, false, program, &normalized, remaining);
        if (status != TC_DECIDED_ADMITTED) break;
        if (normalized != subject) continue;
        if (repeat) {
            size_t start = used - 1;
            while (start && choices[start-1].site == site) --start;
            if (!tc_premise_expand(table, used - start)) {
                pending = true;
                continue;
            }
        }
        size_t before = (*moves)->count;
        status = contract_at(terms, program, rule, how, shown, extended, length, true,
                             0, true, sort, 0, places, table, 0, scope, NULL, moves, remaining);
        if (status == TC_DECIDED_DECLINED || status == TC_DECIDED_STORE_REFUSED)
            status = TC_DECIDED_ADMITTED;
        if (status != TC_DECIDED_ADMITTED) break;
        if ((*moves)->count > before) { ++used; index = 0; }
    }
    free(choices);
    free(extended);
    return pending && status == TC_DECIDED_ADMITTED ? TC_DECIDED_INTERRUPTED : status;
}

/* A unit law can erase the redex itself. The ordinary empty cut
 * handles a visible flattened carrier. Other positions need a
 * representative showing the missing unit. If C and D have different
 * units, C(x,D(unitC,unitD)) also represents x. Each further layer
 * uses the next finite prefix of the same search as the premises. */
typedef struct {
    const TcCollectionLaw *law;
    TcTerm zero;
    bool candidate;
} UnitSite;

typedef struct {
    TcTerm value;
    size_t index;
    uint32_t slot;
} Gap;

static TcDecision unit_contexts(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                uint32_t rule, const PartVisit *visit, TcTerm part,
                                const TcContextSelector *path, size_t depth,
                                TcPlaces places, TcPremiseTable *table, TcOpenScope scope,
                                TcContextMoves **moves, uint64_t *remaining) {
    if (!program->collections) return TC_DECIDED_ADMITTED;
    TcStoredRule schema = program->rule[rule];
    bool equation = schema.direction != TC_REWRITE, pending = false;
    bool all = equation || places == TC_COMPATIBLE_PLACES;
    TcTerm pattern = program->term[schema.terms];
    TcTerm rigid = fixed_head(terms, program, pattern);
    UnitSite small[4];
    UnitSite *sites = program->collections <= 4 ? small : calloc(program->collections, sizeof(*sites));
    if (!sites) return TC_DECIDED_NO_MEMORY;
    size_t count = 0, capacity = 0, level = 0;
    TcTerm next_value = part;
    Gap *gaps = NULL;
    PartVisit *frames = NULL;
    TcContextSelector *ports = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    bool any = false;
    for (size_t j = 0; j < program->collections; ++j) {
        const TcCollectionLaw *law = &program->collection[j];
        if (!law->unit && !law->flatten) continue;
        if (!all && !descends(program, law->head)) continue;
        if (!depth && sort && law->sort && sort != law->sort) continue;
        TcTerm zero = law->unit ? law->unit : tc_expression(terms, &law->head, 1);
        if (!zero) { status = TC_DECIDED_NO_MEMORY; goto done; }
        TcTerm head = fixed_head(terms, program, zero);
        bool candidate = !rigid || (law->unit && (!head || rigid == head));
        if (candidate) {
            /* The unit is closed, including beneath a binder. A failed
             * local alignment can avoid rebuilding the entire path. */
            TcCollectionSearch probe = {0};
            TcTerm view;
            /* A set view can retain a single member for two fields
             * whose patterns disagree. A choice of positions alone
             * cannot justify expanding an unbounded family of units. */
            for (;;) {
                status = tc_collection_next(terms, &probe, pattern, zero, program, NULL, 0, &view, remaining);
                if (status != TC_DECIDED_ADMITTED || program->collections == 1) break;
                TcTerm common;
                status = tc_common_input(terms, view, 0, pattern, schema.locals, &common, remaining);
                if (status != TC_DECIDED_DECLINED) break;
            }
            tc_collection_search_free(&probe);
            if (status == TC_DECIDED_DECLINED) { status = TC_DECIDED_ADMITTED; candidate = false; }
            if (status != TC_DECIDED_ADMITTED) goto done;
        }
        any |= candidate;
        sites[count++] = (UnitSite){law,zero,candidate};
    }
    if (!any) goto done;
    for (;;) {
        if (level == capacity) {
            size_t next = capacity ? capacity * 2 : 2;
            if (next <= capacity || next > SIZE_MAX / sizeof(*gaps) ||
                depth > SIZE_MAX - next || depth + next > SIZE_MAX / sizeof(*frames) ||
                depth + next > SIZE_MAX / sizeof(*ports)) { status = TC_DECIDED_NO_MEMORY; break; }
            Gap *more = realloc(gaps, next * sizeof(*gaps));
            if (!more) { status = TC_DECIDED_NO_MEMORY; break; }
            gaps = more;
            PartVisit *visits = realloc(frames, (depth + next) * sizeof(*frames));
            if (!visits) { status = TC_DECIDED_NO_MEMORY; break; }
            frames = visits;
            TcContextSelector *positions = realloc(ports, (depth + next) * sizeof(*ports));
            if (!positions) { status = TC_DECIDED_NO_MEMORY; break; }
            ports = positions;
            if (!capacity && depth) {
                memcpy(frames, visit, depth * sizeof(*frames));
                memcpy(ports, path, depth * sizeof(*ports));
            }
            gaps[level] = (Gap){.value = next_value};
            capacity = next;
        }
        Gap *gap = &gaps[level];
        if (gap->index == count) {
            if (!level) break;
            --level;
            continue;
        }
        UnitSite site = sites[gap->index];
        const TcCollectionLaw *law = site.law;
        TcTerm value = gap->value;
        uint32_t width = tc_kind(terms, value) == TC_EXPRESSION ? tc_length(terms, value) : 0;
        bool visible = width && tc_item(terms, value, 0) == law->head;
        uint32_t n = visible ? width - 1 : 1;
        if (n > UINT32_MAX-2) { status = TC_DECIDED_NO_MEMORY; break; }
        uint32_t slot = gap->slot++;
        if (slot > n || value == site.zero || (!visible && !law->flatten) ||
            (!level && law->flatten && depth && tc_item(terms, visit[depth-1].part, 0) == law->head &&
             contextual_carrier(terms, program, visit[depth-1].part, all))) {
            ++gap->index;
            gap->slot = 0;
            continue;
        }
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        bool body = false;
        if (!all && !permits(program, law->head, slot, false, false, &body)) continue;
        if (law->kind != TC_VECTOR) { ++gap->index; gap->slot = 0; }
        bool ordinary = visible && law->flatten && contextual_carrier(terms, program, value, all);
        bool nest = false;
        for (size_t j = 0; j < count && !nest; ++j)
            nest = sites[j].law->flatten && sites[j].zero != site.zero &&
                   (site.candidate || sites[j].candidate) &&
                   (!law->sort || !sites[j].law->sort || law->sort == sites[j].law->sort);
        if (!nest && (ordinary || !site.candidate)) continue;
        TcTerm *args = calloc(n + 2, sizeof(*args));
        if (!args) { status = TC_DECIDED_NO_MEMORY; break; }
        args[0] = law->head;
        for (uint32_t k = 0; k < n; ++k)
            args[1 + k + (k >= slot)] = visible ? tc_item(terms, value, k + 1) : value;
        args[slot+1] = site.zero;
        TcTerm carrier = tc_expression(terms, args, n + 2);
        free(args);
        if (!carrier) { status = TC_DECIDED_NO_MEMORY; break; }
        size_t length = depth + level + 1;
        frames[length-1] = (PartVisit){.part = carrier};
        ports[length-1] = (TcContextSelector){.port = slot};
        TcTerm shown = present_singletons(terms, program, frames, site.zero, ports, length, NULL, 0, ports);
        if (!shown) { status = TC_DECIDED_NO_MEMORY; break; }
        if (!permitted_path(terms, program, shown, ports, length, equation, places, 0)) continue;
        status = tc_formed_in(terms, program, shown, sort, scope, remaining);
        if (status == TC_DECIDED_DECLINED) { status = TC_DECIDED_ADMITTED; continue; }
        if (status != TC_DECIDED_ADMITTED) break;
        TcTerm normalized;
        status = tc_normalize_value(terms, shown, false, program, &normalized, remaining);
        if (status != TC_DECIDED_ADMITTED) break;
        if (normalized != subject) continue;
        if (level && !tc_premise_expand(table, level)) { pending = true; continue; }
        if (!ordinary && site.candidate) {
            size_t before = (*moves)->count;
            status = contract_at(terms, program, rule, how, shown, ports, length, false,
                                 0, true, sort, 0, places, table, 0, scope, NULL, moves, remaining);
            if (status == TC_DECIDED_INTERRUPTED && *remaining) pending = true;
            else if (status != TC_DECIDED_ADMITTED && status != TC_DECIDED_DECLINED &&
                     status != TC_DECIDED_STORE_REFUSED) break;
            status = TC_DECIDED_ADMITTED;
            if ((*moves)->count > before) {
                status = singleton_contexts(terms, program, how, subject, sort, rule,
                                            frames, site.zero, ports, length, places, table, scope,
                                            moves, remaining);
                if (status == TC_DECIDED_INTERRUPTED && *remaining) { pending = true; status = TC_DECIDED_ADMITTED; }
                if (status != TC_DECIDED_ADMITTED) break;
            }
        }
        if (nest) {
            ++level;
            next_value = site.zero;
            if (level < capacity) gaps[level] = (Gap){.value = next_value};
        }
    }
done:
    if (sites != small) free(sites);
    free(frames);
    free(ports);
    free(gaps);
    return pending && status == TC_DECIDED_ADMITTED ? TC_DECIDED_INTERRUPTED : status;
}

/* The steps at one part of the subject, by the rules that can fit there.
 * INCOMPLETE tells that a rule is left undecided. */
static TcDecision contract_rules(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcTerm subject, const PartVisit *visit, TcTerm part, Focus focus, bool equational,
                                 TcPlaces places, const bool *only, TcContextMoves **moves, bool *incomplete,
                                 uint64_t *remaining) {
    RulesAt rules = rules_at(terms, program, part, equational);
    if (rules.index && !rules.index->any[equational]) return TC_DECIDED_DECLINED;
    Place *place;
    TcDecision reached = open_place(terms, program, subject, focus, false, false, &place, remaining);
    TcDecision status = TC_DECIDED_DECLINED;
    if (reached == TC_DECIDED_INTERRUPTED && *remaining) *incomplete = true;
    else if (reached != TC_DECIDED_ADMITTED && reached != TC_DECIDED_DECLINED) status = reached;
    uint32_t rule;
    bool meets_unit;
    while ((status == TC_DECIDED_DECLINED || status == TC_DECIDED_ADMITTED) && next_rule(&rules, &rule, &meets_unit)) {
        if (only && !only[rule]) continue;
        size_t start = (*moves)->count;
        if (program->collections && meets_unit) {
            TcDecision fired = unit_contexts(terms, program, how, subject, focus.root_sort, rule, visit, part,
                                             focus.path, focus.depth, places, focus.table, focus.scope, moves, remaining);
            if (fired == TC_DECIDED_INTERRUPTED && *remaining) *incomplete = true;
            else if (fired != TC_DECIDED_ADMITTED) { status = fired; break; }
            if ((*moves)->count > start) status = TC_DECIDED_ADMITTED;
            start = (*moves)->count;
        }
        if (reached != TC_DECIDED_ADMITTED) continue;
        TcDecision fired = contract_place(terms, program, rule, how, place, true, 0, false, 0, places, moves, remaining);
        if (fired == TC_DECIDED_DECLINED || fired == TC_DECIDED_STORE_REFUSED) continue;
        if (fired == TC_DECIDED_INTERRUPTED && *remaining) { *incomplete = true; continue; }
        if (fired == TC_DECIDED_ADMITTED && program->collections && (*moves)->count > start) {
            fired = singleton_contexts(terms, program, how, subject, focus.root_sort, rule, visit, part,
                                       focus.path, focus.depth, places, focus.table, focus.scope, moves, remaining);
            if (fired == TC_DECIDED_INTERRUPTED && *remaining) { *incomplete = true; fired = TC_DECIDED_ADMITTED; }
        }
        status = fired;
    }
    close_place(place);
    return status;
}

TcContextMoves *tc_labeled_moves_in(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                    bool equational, TcPlaces places, bool witness, TcPremiseTable *table,
                                    TcOpenScope scope, const bool *only, uint64_t *remaining) {
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) return NULL;
    moves->witness = witness;
    PartVisit *visit = NULL;
    TcContextSelector *path = NULL;
    size_t depth = 0, capacity = 0;
    TcTerm part = subject;
    bool opens_body = false;
    bool incomplete = false;
    TcDecision status = TC_DECIDED_DECLINED;
    for (;;) {
        if (part) {
            if (!opens_body || equational) {
                Focus focus = {.path = path, .depth = depth, .scope = scope, .sort = sort, .root_sort = sort,
                               .table = table};
                TcDecision here = contract_rules(terms, program, how, subject, visit, part, focus, equational,
                                                 places, only, &moves, &incomplete, remaining);
                if (here == TC_DECIDED_ADMITTED) status = here;
                else if (here != TC_DECIDED_DECLINED) { status = here; goto done; }
            }
            if (depth == capacity) {
                if (capacity > SIZE_MAX / 2 / sizeof(*visit)) { status = TC_DECIDED_NO_MEMORY; break; }
                size_t next = capacity ? 2 * capacity : 16;
                PartVisit *visits = realloc(visit, next * sizeof(*visit));
                if (!visits) { status = TC_DECIDED_NO_MEMORY; break; }
                visit = visits;
                TcContextSelector *positions = realloc(path, next * sizeof(*path));
                if (!positions) { status = TC_DECIDED_NO_MEMORY; break; }
                path = positions;
                capacity = next;
            }
            visit[depth] = (PartVisit){.part = part, .next = 1, .opens_body = opens_body};
        }
        PartVisit *frame = &visit[depth];
        uint32_t count = tc_kind(terms, frame->part) == TC_EXPRESSION ? tc_length(terms, frame->part) : 0;
        part = 0;
        while (frame->keep_next || frame->next < count) {
            bool keep = frame->keep_next != 0;
            uint32_t item = keep ? frame->keep_next : frame->next++;
            frame->keep_next = 0;
            if (child_allowed(terms, program, frame->part, item, equational, places, frame->opens_body, &opens_body)) {
                if (!*remaining) { status = TC_DECIDED_INTERRUPTED; goto done; }
                --*remaining;
                if (!keep && can_keep(terms, program, frame->part)) frame->keep_next = item;
                path[depth++] = (TcContextSelector){.port = item - 1, .keep = keep};
                part = tc_item(terms, frame->part, item);
                break;
            }
        }
        if (!part) {
            if (!depth) break;
            --depth;
        }
    }
done:
    free(visit);
    free(path);
    moves->status = incomplete && (status == TC_DECIDED_ADMITTED || status == TC_DECIDED_DECLINED) ?
        TC_DECIDED_INTERRUPTED : status;
    return moves;
}

/* ============================================================================
 * Incremental Contextual Run Engine (Zipper-DeltaRun)
 * ============================================================================ */

static bool z_has_collection_inside(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    if (!term || tc_kind(terms, term) != TC_EXPRESSION) return false;
    uint32_t n = tc_length(terms, term);
    if (!n) return false;
    TcTerm head = tc_item(terms, term, 0);
    if (head == program->cancellation.outer ||
        tc_collection_law(program->collection, program->collections, head) != NULL ||
        (tc_kind(terms, head) != TC_STRING && tc_builtin_collection_kind(terms, head) != TC_NOT_COLLECTION))
        return true;
    for (uint32_t i = 1; i < n; ++i)
        if (z_has_collection_inside(terms, program, tc_item(terms, term, i))) return true;
    return false;
}

typedef struct {
    TcTerm local;
    TcKeyExtractor ext;
} ZKeyCandidate;

typedef struct {
    ZKeyCandidate *items;
    size_t count, cap;
} ZKeyCandList;

static bool z_key_cand_push(ZKeyCandList *list, ZKeyCandidate cand) {
    if (list->count == list->cap) {
        size_t next = list->cap ? list->cap * 2 : 8;
        if (next > SIZE_MAX / sizeof(*list->items)) return false;
        ZKeyCandidate *grown = realloc(list->items, next * sizeof(*grown));
        if (!grown) return false;
        list->items = grown;
        list->cap = next;
    }
    list->items[list->count++] = cand;
    return true;
}

static bool z_unit_can_match_head(const TcTerms *terms, const TcCollectionLaw *law, TcTerm head) {
    if (!law || !law->unit) return false;
    if (law->unit == head) return true;
    if (tc_kind(terms, law->unit) == TC_EXPRESSION && tc_length(terms, law->unit) > 0)
        return tc_item(terms, law->unit, 0) == head;
    return false;
}

static bool z_collect_inner_keys(const TcTerms *terms, const ProgramView *program,
                                 TcTerm cur, TcKeyExtractor base, uint8_t depth,
                                 ZKeyCandList *out) {
    if (tc_kind(terms, cur) == TC_LOCAL) {
        if (depth == 0) return true;
        base.inner_len = depth;
        return z_key_cand_push(out, (ZKeyCandidate){.local = cur, .ext = base});
    }
    if (depth >= TC_KEY_MAX_DEPTH || tc_kind(terms, cur) != TC_EXPRESSION ||
        tc_binder_tag(terms, cur) != TC_SYNTAX)
        return true;
    uint32_t n = tc_length(terms, cur);
    if (n < 2) return true;
    TcTerm head = tc_item(terms, cur, 0);
    if (!tc_collection_firm_head(terms, program, head)) return true;
    if (depth == 0) {
        base.inner_head = head;
        base.inner_arity = n;
    }
    base.inner_heads[depth] = head;
    base.inner_arities[depth] = n;
    for (uint32_t i = 1; i < n && i <= UINT16_MAX; ++i) {
        base.inner_path[depth] = (uint16_t)i;
        if (!z_collect_inner_keys(terms, program, tc_item(terms, cur, i), base,
                                  (uint8_t)(depth + 1), out))
            return false;
    }
    return true;
}

static bool z_collect_field_keys(const TcTerms *terms, const ProgramView *program,
                                 TcTerm cur, TcKeyExtractor base, uint8_t depth,
                                 ZKeyCandList *out) {
    if (tc_kind(terms, cur) == TC_LOCAL) {
        if (depth == 0) return true;
        base.mode = TC_KEY_DIRECT;
        base.outer_len = depth;
        return z_key_cand_push(out, (ZKeyCandidate){.local = cur, .ext = base});
    }
    if (tc_kind(terms, cur) != TC_EXPRESSION || tc_binder_tag(terms, cur) != TC_SYNTAX)
        return true;
    uint32_t n = tc_length(terms, cur);
    if (n < 2) return true;
    TcTerm head = tc_item(terms, cur, 0);
    /* Check if this expression is a nested declared collection carrier (1-nested-carrier path). */
    const TcCollectionLaw *inner_law = tc_collection_law(program->collection, program->collections, head);
    if (inner_law) {
        uint32_t inner_idx = (uint32_t)(inner_law - program->collection);
        TcKeyExtractor nested = base;
        nested.mode = TC_KEY_NESTED_CARRIER;
        nested.outer_len = depth;
        nested.inner_law_idx = inner_idx;
        for (uint32_t j = 1; j < n; ++j) {
            TcTerm inner_f = tc_item(terms, cur, j);
            if (tc_collection_rest_term(terms, inner_f)) continue;
            if (tc_member_mode(terms, program, inner_f, inner_law) != TC_FIXED_MEMBER) continue;
            if (tc_kind(terms, inner_f) != TC_EXPRESSION || tc_length(terms, inner_f) < 2 ||
                tc_binder_tag(terms, inner_f) != TC_SYNTAX)
                continue;
            TcTerm ih = tc_item(terms, inner_f, 0);
            if (!tc_collection_firm_head(terms, program, ih)) continue;
            if (z_unit_can_match_head(terms, inner_law, ih)) continue;
            if (!z_collect_inner_keys(terms, program, inner_f, nested, 0, out)) return false;
        }
        return true;
    }
    if (depth >= TC_KEY_MAX_DEPTH || !tc_collection_firm_head(terms, program, head)) return true;
    if (depth == 0) {
        base.outer_head = head;
        base.outer_arity = n;
    }
    base.outer_heads[depth] = head;
    base.outer_arities[depth] = n;
    for (uint32_t i = 1; i < n && i <= UINT16_MAX; ++i) {
        base.outer_path[depth] = (uint16_t)i;
        if (!z_collect_field_keys(terms, program, tc_item(terms, cur, i), base,
                                  (uint8_t)(depth + 1), out))
            return false;
    }
    return true;
}

static TcKeyExtractor z_const_extractor(const TcTerms *terms, const ProgramView *program, TcTerm field) {
    TcKeyExtractor ext = {.mode = TC_KEY_CONST, .outer_arity = UINT32_MAX};
    TcKind k = tc_kind(terms, field);
    if (k == TC_SYMBOL || k == TC_STRING || k == TC_INTEGER) {
        if (tc_collection_firm_head(terms, program, field)) {
            ext.outer_head = field;
            ext.outer_arity = 0;
        }
        return ext;
    }
    if (k == TC_EXPRESSION && tc_length(terms, field) > 0 && tc_binder_tag(terms, field) == TC_SYNTAX) {
        TcTerm h = tc_item(terms, field, 0);
        if (tc_collection_firm_head(terms, program, h)) {
            ext.outer_head = h;
            ext.outer_arity = tc_length(terms, field);
        } else {
            const TcCollectionLaw *claw = tc_collection_law(program->collection, program->collections, h);
            if (claw && !claw->flatten && !claw->unit) {
                ext.outer_head = h;
                ext.outer_arity = UINT32_MAX;
            }
        }
    }
    return ext;
}

static void free_carrier_plans(TcRuleLeft *left) {
    if (!left || !left->carriers) return;
    for (size_t i = 0; i < left->carrier_count; ++i) free(left->carriers[i].rules);
    free(left->carriers);
    left->carriers = NULL;
    left->carrier_count = 0;
}

static bool build_carrier_plans(const TcTerms *terms, const ProgramView *program, TcRuleLeft *left) {
    free_carrier_plans(left);
    if (!program->collections) return true;
    TcCarrierPlan *carriers = calloc(program->collections, sizeof(*carriers));
    if (!carriers) return false;
    left->carriers = carriers;
    left->carrier_count = program->collections;
    for (size_t ci = 0; ci < program->collections; ++ci) {
        const TcCollectionLaw *law = &program->collection[ci];
        TcCarrierPlan *cp = &carriers[ci];
        cp->law_idx = (uint32_t)ci;
        cp->head = law->head;
        cp->kind = law->kind;
        cp->flatten = law->flatten;
        for (size_t pi = 0; pi < program->ports; ++pi) {
            TcContextPort p = program->port[pi];
            if (p.equational || p.head != law->head) continue;
            cp->descend_any = true;
            if (!p.body && p.port == UINT32_MAX) cp->descend_all = true;
        }
        cp->allows_cuts = law->flatten && (law->kind == TC_VECTOR ? cp->descend_any : cp->descend_all);
        size_t cap = 0;
        for (size_t ri = 0; ri < program->rules; ++ri) {
            const TcStoredRule *stored = &program->rule[ri];
            if (!stored->contextual || stored->direction != TC_REWRITE) continue;
            TcTerm pat = stored->takes ? program->term[stored->terms] : 0;
            TcTerm fh = pat ? fixed_head(terms, program, pat) : 0;
            if (fh && fh != law->head) {
                TcTerm unit_h = law->unit ? fixed_head(terms, program, law->unit) : 0;
                if (!law->unit || (unit_h && unit_h != fh)) continue;
            }
            if (cp->rule_count == cap) {
                size_t next = cap ? cap * 2 : 8;
                if (next > SIZE_MAX / sizeof(*cp->rules)) { free_carrier_plans(left); return false; }
                TcCarrierRulePlan *grown = realloc(cp->rules, next * sizeof(*grown));
                if (!grown) { free_carrier_plans(left); return false; }
                cp->rules = grown;
                cap = next;
            }
            TcCarrierRulePlan rp = {.rule = (uint32_t)ri, .kind = TC_PLAN_GENERAL, .allows_cuts = cp->allows_cuts};
            bool pat_carrier = pat && tc_kind(terms, pat) == TC_EXPRESSION &&
                               tc_length(terms, pat) >= 2 && tc_item(terms, pat, 0) == law->head;
            bool simple_rule = pat_carrier && (law->kind == TC_BAG || law->kind == TC_SET) &&
                               stored->takes == 1 && stored->makes == 1 &&
                               stored->reads == 0 && stored->tells == 0 && stored->check_count == 0 &&
                               !uses_sort_scheme(terms, stored) && !stored->open_sort &&
                               stored->sort == stored->target_sort;
            if (simple_rule) {
                uint32_t plen = tc_length(terms, pat);
                bool has_rest = tc_collection_rest_term(terms, tc_item(terms, pat, plen - 1));
                uint32_t k = plen - 1 - (uint32_t)has_rest;
                bool all_fixed = k >= 1 && k <= TC_JOIN_MAX_SLOTS;
                for (uint32_t fi = 1; all_fixed && fi <= k; ++fi) {
                    TcTerm fld = tc_item(terms, pat, fi);
                    if (tc_collection_rest_term(terms, fld) ||
                        tc_member_mode(terms, program, fld, law) != TC_FIXED_MEMBER)
                        all_fixed = false;
                }
                bool pr = has_rest && passes_rest(terms, program, (uint32_t)ri, law);
                if (all_fixed && k == 1 && pr) {
                    rp.kind = TC_PLAN_SINGLE;
                    rp.passes_rest = true;
                    rp.arity = 1;
                    rp.rest_local = tc_item(terms, tc_item(terms, pat, plen - 1), 1);
                    rp.slot[0] = z_const_extractor(terms, program, tc_item(terms, pat, 1));
                    rp.has_nested_collection_in_lhs = z_has_collection_inside(terms, program, tc_item(terms, pat, 1));
                } else if (all_fixed && k >= 2 && (pr || (!has_rest && cp->allows_cuts))) {
                    ZKeyCandList cands[TC_JOIN_MAX_SLOTS] = {{0}};
                    bool ok_c = true;
                    for (uint32_t si = 0; ok_c && si < k; ++si) {
                        TcKeyExtractor init = {0};
                        ok_c = z_collect_field_keys(terms, program, tc_item(terms, pat, 1 + si), init, 0, &cands[si]);
                    }
                    if (!ok_c) {
                        for (uint32_t si = 0; si < k; ++si) free(cands[si].items);
                        free_carrier_plans(left);
                        return false;
                    }
                    TcTerm best_local = 0;
                    uint32_t best_slots = 0, best_direct = 0;
                    for (uint32_t si = 0; si < k; ++si) {
                        for (size_t cj = 0; cj < cands[si].count; ++cj) {
                            TcTerm loc = cands[si].items[cj].local;
                            uint32_t covered = 0, directs = 0;
                            for (uint32_t sj = 0; sj < k; ++sj) {
                                bool has_any = false, has_dir = false;
                                for (size_t ck = 0; ck < cands[sj].count; ++ck) {
                                    if (cands[sj].items[ck].local == loc) {
                                        has_any = true;
                                        if (cands[sj].items[ck].ext.mode == TC_KEY_DIRECT) has_dir = true;
                                    }
                                }
                                if (has_any) ++covered;
                                if (has_dir) ++directs;
                            }
                            if (covered >= 2 &&
                                (covered > best_slots || (covered == best_slots && directs > best_direct))) {
                                best_local = loc;
                                best_slots = covered;
                                best_direct = directs;
                            }
                        }
                    }
                    bool all_indexed = true;
                    for (uint32_t si = 0; si < k; ++si) {
                        bool matched_loc = false;
                        if (best_local) {
                            size_t pick = SIZE_MAX;
                            for (size_t cj = 0; cj < cands[si].count; ++cj) {
                                if (cands[si].items[cj].local != best_local) continue;
                                if (pick == SIZE_MAX ||
                                    (cands[si].items[cj].ext.mode == TC_KEY_DIRECT &&
                                     cands[si].items[pick].ext.mode != TC_KEY_DIRECT))
                                    pick = cj;
                            }
                            if (pick != SIZE_MAX) {
                                rp.slot[si] = cands[si].items[pick].ext;
                                matched_loc = true;
                            }
                        }
                        if (!matched_loc) {
                            rp.slot[si] = z_const_extractor(terms, program, tc_item(terms, pat, 1 + si));
                            if (!best_local && !rp.slot[si].outer_head) all_indexed = false;
                        }
                    }
                    for (uint32_t si = 0; si < k; ++si) free(cands[si].items);
                    if (best_local || all_indexed) {
                        rp.kind = TC_PLAN_JOIN;
                        rp.passes_rest = pr;
                        rp.arity = k;
                        rp.join_local = best_local;
                        rp.has_shared_key = best_local != 0;
                        if (pr) {
                            rp.rest_local = tc_item(terms, tc_item(terms, pat, plen - 1), 1);
                        }
                        for (uint32_t si = 0; si < k; ++si)
                            if (z_has_collection_inside(terms, program, tc_item(terms, pat, 1 + si)))
                                rp.has_nested_collection_in_lhs = true;
                    }
                }
            }
            if (rp.kind == TC_PLAN_GENERAL) ++cp->general_count;
            cp->rules[cp->rule_count++] = rp;
        }
    }
    return true;
}

/* ---- ZipperLexDelta C Engine ----------------------------------------------- */

typedef enum {
    TC_ZFRAME_RIGID,
    TC_ZFRAME_LAM,
    TC_ZFRAME_BAG,
    TC_ZFRAME_SET,
    TC_ZFRAME_VEC
} TcZFrameKind;

typedef struct {
    TcZFrameKind kind;
    TcTerm parent;
    TcTerm hole_old;
    uint32_t item;
    uint32_t law_idx;
    bool keep;
} TcZipperFrame;

typedef enum {
    TC_EDIT_TERM,
    TC_EDIT_BAG,
    TC_EDIT_SET,
    TC_EDIT_VEC
} TcEditKind;

enum { TC_EDIT_INLINE = 4 };

typedef struct {
    TcEditKind kind;
    uint32_t law_idx;
    TcTerm old_term;
    TcTerm new_term;
    uint32_t vec_index;
    uint32_t vec_len;
    uint32_t nt, nm;
    uint32_t t_off, m_off;
    TcTerm t_inline[TC_EDIT_INLINE];
    TcTerm m_inline[TC_EDIT_INLINE];
} TcLocalEdit;

typedef struct {
    uint32_t frame_off;
    uint32_t depth;
    TcLocalEdit edit;
    uint32_t orig_path_off;
    uint32_t orig_depth;
    uint32_t rule;
    uint8_t phase;      /* 0=unit, 1=whole, 2=cut, 3=singleton */
    bool is_cut;
    bool from_join;
    uint32_t join_plan_idx;
    uint32_t join_law_idx;
    uint8_t match_k;
    TcTerm match_tuple[TC_JOIN_MAX_SLOTS];
    uint32_t retain_mask;
    uint32_t local_move_idx;
    TcTerm raw_rhs_term;
    TcSpelling local_spelling;
} TcZipperMove;

typedef struct {
    TcTerm *terms_buf;
    size_t terms_len, terms_cap;
    TcZipperFrame *frames_buf;
    size_t frames_len, frames_cap;
    TcContextSelector *sels_buf;
    size_t sels_len, sels_cap;
} ZMoveArena;

static void z_arena_reset(ZMoveArena *a) {
    a->terms_len = 0;
    a->frames_len = 0;
    a->sels_len = 0;
}

static void z_arena_free(ZMoveArena *a) {
    free(a->terms_buf);
    free(a->frames_buf);
    free(a->sels_buf);
    *a = (ZMoveArena){0};
}

static bool z_arena_push_terms(ZMoveArena *a, const TcTerm *src, uint32_t n, uint32_t *out_off) {
    if (!n) { *out_off = 0; return true; }
    if (a->terms_len > UINT32_MAX - n) return false;
    if (a->terms_len + n > a->terms_cap) {
        size_t cap = a->terms_cap ? a->terms_cap * 2 : 64;
        while (cap < a->terms_len + n) {
            if (cap > SIZE_MAX / 2 / sizeof(*a->terms_buf)) return false;
            cap *= 2;
        }
        TcTerm *grown = realloc(a->terms_buf, cap * sizeof(*grown));
        if (!grown) return false;
        a->terms_buf = grown;
        a->terms_cap = cap;
    }
    *out_off = (uint32_t)a->terms_len;
    memcpy(a->terms_buf + a->terms_len, src, (size_t)n * sizeof(*src));
    a->terms_len += n;
    return true;
}

static bool z_arena_push_frames(ZMoveArena *a, const TcZipperFrame *src, uint32_t n, uint32_t *out_off) {
    if (!n) { *out_off = 0; return true; }
    if (a->frames_len > UINT32_MAX - n) return false;
    if (a->frames_len + n > a->frames_cap) {
        size_t cap = a->frames_cap ? a->frames_cap * 2 : 64;
        while (cap < a->frames_len + n) {
            if (cap > SIZE_MAX / 2 / sizeof(*a->frames_buf)) return false;
            cap *= 2;
        }
        TcZipperFrame *grown = realloc(a->frames_buf, cap * sizeof(*grown));
        if (!grown) return false;
        a->frames_buf = grown;
        a->frames_cap = cap;
    }
    *out_off = (uint32_t)a->frames_len;
    memcpy(a->frames_buf + a->frames_len, src, (size_t)n * sizeof(*src));
    a->frames_len += n;
    return true;
}

static bool z_arena_push_sels(ZMoveArena *a, const TcContextSelector *src, uint32_t n, uint32_t *out_off) {
    if (!n) { *out_off = 0; return true; }
    if (a->sels_len > UINT32_MAX - n) return false;
    if (a->sels_len + n > a->sels_cap) {
        size_t cap = a->sels_cap ? a->sels_cap * 2 : 64;
        while (cap < a->sels_len + n) {
            if (cap > SIZE_MAX / 2 / sizeof(*a->sels_buf)) return false;
            cap *= 2;
        }
        TcContextSelector *grown = realloc(a->sels_buf, cap * sizeof(*grown));
        if (!grown) return false;
        a->sels_buf = grown;
        a->sels_cap = cap;
    }
    *out_off = (uint32_t)a->sels_len;
    memcpy(a->sels_buf + a->sels_len, src, (size_t)n * sizeof(*src));
    a->sels_len += n;
    return true;
}

static inline const TcTerm *z_edit_t(const ZMoveArena *a, const TcLocalEdit *e) {
    return e->nt <= TC_EDIT_INLINE ? e->t_inline : (a->terms_buf + e->t_off);
}

static inline const TcTerm *z_edit_m(const ZMoveArena *a, const TcLocalEdit *e) {
    return e->nm <= TC_EDIT_INLINE ? e->m_inline : (a->terms_buf + e->m_off);
}

static bool z_edit_set_tm(ZMoveArena *a, TcLocalEdit *e,
                          const TcTerm *t, uint32_t nt, const TcTerm *m, uint32_t nm) {
    e->nt = nt;
    e->nm = nm;
    e->t_off = e->m_off = 0;
    if (nt <= TC_EDIT_INLINE) {
        if (nt) memcpy(e->t_inline, t, (size_t)nt * sizeof(*t));
    } else if (!z_arena_push_terms(a, t, nt, &e->t_off)) {
        return false;
    }
    if (nm <= TC_EDIT_INLINE) {
        if (nm) memcpy(e->m_inline, m, (size_t)nm * sizeof(*m));
    } else if (!z_arena_push_terms(a, m, nm, &e->m_off)) {
        return false;
    }
    return true;
}

static inline TcKind z_norm_kind(TcKind k) {
    return k == TC_BIG_INTEGER ? TC_INTEGER : k;
}

static inline void z_carrier_members(const TcTerms *terms, TcTerm carrier, const TcCollectionLaw *law,
                                     uint32_t *out_count, bool *out_is_carrier) {
    if (tc_kind(terms, carrier) == TC_EXPRESSION && tc_length(terms, carrier) > 0 &&
        tc_item(terms, carrier, 0) == law->head) {
        *out_is_carrier = true;
        *out_count = tc_length(terms, carrier) - 1;
    } else if (law->unit && carrier == law->unit) {
        *out_is_carrier = false;
        *out_count = 0;
    } else if (law->flatten) {
        *out_is_carrier = false;
        *out_count = 1;
    } else {
        *out_is_carrier = false;
        *out_count = 0;
    }
}

static inline TcTerm z_carrier_at(const TcTerms *terms, TcTerm carrier, bool is_carrier, uint32_t idx) {
    return is_carrier ? tc_item(terms, carrier, 1 + idx) : carrier;
}

static uint32_t z_sorted_find_first(const TcTerms *terms, TcTerm carrier, bool is_carrier,
                                    uint32_t n, TcTerm target, bool *found) {
    uint32_t lo = 0, hi = n;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        TcTerm val = z_carrier_at(terms, carrier, is_carrier, mid);
        if (tc_term_order(terms, val, target) < 0) lo = mid + 1;
        else hi = mid;
    }
    if (lo < n && z_carrier_at(terms, carrier, is_carrier, lo) == target) {
        if (found) *found = true;
        return lo;
    }
    if (found) *found = false;
    return lo;
}

static bool z_set_contains(const TcTerms *terms, TcTerm parent_set, bool is_carrier,
                           uint32_t n, TcTerm target) {
    bool found = false;
    (void)z_sorted_find_first(terms, parent_set, is_carrier, n, target, &found);
    return found;
}

/* Exact bagDeltaCmp: 4-way merge over (T1, M1, T2, M2) + O(|T|) backward upper-tail scan on B. */
static int z_bag_delta_cmp(const TcTerms *terms, TcTerm parent_bag, const TcCollectionLaw *law,
                           const TcTerm *t1, uint32_t nt1, const TcTerm *m1, uint32_t nm1,
                           const TcTerm *t2, uint32_t nt2, const TcTerm *m2, uint32_t nm2) {
    uint32_t im1 = 0, it2 = 0, im2 = 0, it1 = 0;
    uint32_t np = 0;
    bool is_carrier = false;
    bool have_parent = false;
    while (im1 < nm1 || it2 < nt2 || im2 < nm2 || it1 < nt1) {
        TcTerm cur = 0;
        if (im1 < nm1) cur = m1[im1];
        if (it2 < nt2 && (!cur || tc_term_order(terms, t2[it2], cur) < 0)) cur = t2[it2];
        if (im2 < nm2 && (!cur || tc_term_order(terms, m2[im2], cur) < 0)) cur = m2[im2];
        if (it1 < nt1 && (!cur || tc_term_order(terms, t1[it1], cur) < 0)) cur = t1[it1];
        uint32_t pos = 0, neg = 0;
        while (im1 < nm1 && m1[im1] == cur) { ++im1; ++pos; }
        while (it2 < nt2 && t2[it2] == cur) { ++it2; ++pos; }
        while (im2 < nm2 && m2[im2] == cur) { ++im2; ++neg; }
        while (it1 < nt1 && t1[it1] == cur) { ++it1; ++neg; }
        if (pos == neg) continue;
        if (!have_parent) {
            z_carrier_members(terms, parent_bag, law, &np, &is_carrier);
            have_parent = true;
        }
        if (pos > neg) {
            if (nm2 > 0 && tc_term_order(terms, m2[nm2 - 1], cur) > 0) return -1;
            uint32_t it2_b = nt2, bi = np;
            while (bi > 0) {
                TcTerm bval = z_carrier_at(terms, parent_bag, is_carrier, bi - 1);
                if (tc_term_order(terms, bval, cur) <= 0) break;
                while (it2_b > 0 && tc_term_order(terms, t2[it2_b - 1], bval) > 0) --it2_b;
                uint32_t t2_c = 0;
                while (it2_b > 0 && t2[it2_b - 1] == bval) { --it2_b; ++t2_c; }
                uint32_t b_c = 0;
                while (bi > 0 && z_carrier_at(terms, parent_bag, is_carrier, bi - 1) == bval) {
                    --bi;
                    if (++b_c > t2_c) return -1;
                }
            }
            return 1;
        }
        if (nm1 > 0 && tc_term_order(terms, m1[nm1 - 1], cur) > 0) return 1;
        uint32_t it1_b = nt1, bi = np;
        while (bi > 0) {
            TcTerm bval = z_carrier_at(terms, parent_bag, is_carrier, bi - 1);
            if (tc_term_order(terms, bval, cur) <= 0) break;
            while (it1_b > 0 && tc_term_order(terms, t1[it1_b - 1], bval) > 0) --it1_b;
            uint32_t t1_c = 0;
            while (it1_b > 0 && t1[it1_b - 1] == bval) { --it1_b; ++t1_c; }
            uint32_t b_c = 0;
            while (bi > 0 && z_carrier_at(terms, parent_bag, is_carrier, bi - 1) == bval) {
                --bi;
                if (++b_c > t1_c) return 1;
            }
        }
        return -1;
    }
    return 0;
}

/* Exact setDeltaCmp: 4-way merge + O(log n) membership + O(|T|) backward upper-tail scan on S. */
static int z_set_delta_cmp(const TcTerms *terms, TcTerm parent_set, const TcCollectionLaw *law,
                           const TcTerm *t1, uint32_t nt1, const TcTerm *m1, uint32_t nm1,
                           const TcTerm *t2, uint32_t nt2, const TcTerm *m2, uint32_t nm2) {
    uint32_t ns = 0;
    bool is_carrier = false;
    z_carrier_members(terms, parent_set, law, &ns, &is_carrier);
    uint32_t it1 = 0, im1 = 0, it2 = 0, im2 = 0;
    while (it1 < nt1 || im1 < nm1 || it2 < nt2 || im2 < nm2) {
        TcTerm cur = 0;
        if (it1 < nt1) cur = t1[it1];
        if (im1 < nm1 && (!cur || tc_term_order(terms, m1[im1], cur) < 0)) cur = m1[im1];
        if (it2 < nt2 && (!cur || tc_term_order(terms, t2[it2], cur) < 0)) cur = t2[it2];
        if (im2 < nm2 && (!cur || tc_term_order(terms, m2[im2], cur) < 0)) cur = m2[im2];
        bool in_t1 = false, in_m1 = false, in_t2 = false, in_m2 = false;
        while (it1 < nt1 && t1[it1] == cur) { ++it1; in_t1 = true; }
        while (im1 < nm1 && m1[im1] == cur) { ++im1; in_m1 = true; }
        while (it2 < nt2 && t2[it2] == cur) { ++it2; in_t2 = true; }
        while (im2 < nm2 && m2[im2] == cur) { ++im2; in_m2 = true; }
        bool need_s = (!in_m1 && !in_t1) || (!in_m2 && !in_t2);
        bool in_s = need_s ? z_set_contains(terms, parent_set, is_carrier, ns, cur) : false;
        bool s1 = in_m1 || (in_s && !in_t1);
        bool s2 = in_m2 || (in_s && !in_t2);
        if (s1 == s2) continue;
        if (s1 && !s2) {
            if (nm2 > 0 && tc_term_order(terms, m2[nm2 - 1], cur) > 0) return -1;
            uint32_t it2_b = nt2, si = ns;
            while (si > 0) {
                TcTerm sval = z_carrier_at(terms, parent_set, is_carrier, si - 1);
                if (tc_term_order(terms, sval, cur) <= 0) break;
                --si;
                while (it2_b > 0 && tc_term_order(terms, t2[it2_b - 1], sval) > 0) --it2_b;
                bool removed = false;
                while (it2_b > 0 && t2[it2_b - 1] == sval) { --it2_b; removed = true; }
                if (!removed) return -1;
            }
            return 1;
        }
        if (nm1 > 0 && tc_term_order(terms, m1[nm1 - 1], cur) > 0) return 1;
        uint32_t it1_b = nt1, si = ns;
        while (si > 0) {
            TcTerm sval = z_carrier_at(terms, parent_set, is_carrier, si - 1);
            if (tc_term_order(terms, sval, cur) <= 0) break;
            --si;
            while (it1_b > 0 && tc_term_order(terms, t1[it1_b - 1], sval) > 0) --it1_b;
            bool removed = false;
            while (it1_b > 0 && t1[it1_b - 1] == sval) { --it1_b; removed = true; }
            if (!removed) return 1;
        }
        return -1;
    }
    return 0;
}

static inline TcTerm z_vec_window_at(const TcTerms *terms, TcTerm parent_vec, bool is_carrier,
                                     uint32_t p, uint32_t idx, uint32_t len,
                                     const TcTerm *repl, uint32_t nr, uint32_t q, uint32_t k) {
    uint32_t pre = idx - p;
    if (k < pre) return z_carrier_at(terms, parent_vec, is_carrier, p + k);
    k -= pre;
    if (k < nr) return repl[k];
    k -= nr;
    uint32_t post = q - (idx + len);
    if (k < post) return z_carrier_at(terms, parent_vec, is_carrier, idx + len + k);
    return z_carrier_at(terms, parent_vec, is_carrier, q + (k - post));
}

/* Exact vecDeltaCmp via virtual 3-segment cursor without allocation. */
static int z_vec_delta_cmp(const TcTerms *terms, TcTerm parent_vec, const TcCollectionLaw *law,
                           uint32_t i1, uint32_t l1, const TcTerm *r1, uint32_t nr1,
                           uint32_t i2, uint32_t l2, const TcTerm *r2, uint32_t nr2) {
    uint32_t n = 0;
    bool is_carrier = false;
    z_carrier_members(terms, parent_vec, law, &n, &is_carrier);
    uint32_t p = i1 < i2 ? i1 : i2;
    uint32_t e1 = i1 + l1, e2 = i2 + l2;
    uint32_t q = e1 > e2 ? e1 : e2;
    uint32_t m1_len = (i1 - p) + nr1 + (q - e1);
    uint32_t m2_len = (i2 - p) + nr2 + (q - e2);
    uint32_t suf = n - q;
    uint32_t tot1 = m1_len + suf, tot2 = m2_len + suf;
    uint32_t k = 0;
    while (k < tot1 && k < tot2) {
        if (k >= m1_len && k >= m2_len && (k - m1_len) == (k - m2_len)) return 0;
        TcTerm a = z_vec_window_at(terms, parent_vec, is_carrier, p, i1, l1, r1, nr1, q, k);
        TcTerm b = z_vec_window_at(terms, parent_vec, is_carrier, p, i2, l2, r2, nr2, q, k);
        int c = tc_term_order(terms, a, b);
        if (c) return c;
        ++k;
    }
    return tot1 < tot2 ? -1 : tot1 > tot2 ? 1 : 0;
}

static bool z_may_collapse_len(const TcCollectionLaw *law, uint32_t len) {
    return (law->flatten && len <= 1) || (!law->flatten && len == 0 && law->unit != 0);
}

static bool z_triggers_carrier(const TcTerms *terms, const TcCollectionLaw *law, TcTerm val) {
    if (law->unit && val == law->unit) return true;
    return law->flatten && tc_kind(terms, val) == TC_EXPRESSION &&
           tc_length(terms, val) > 0 && tc_item(terms, val, 0) == law->head;
}

static int z_edit_direction(const TcTerms *terms, const ProgramView *program,
                            const ZMoveArena *arena, const TcLocalEdit *e) {
    switch (e->kind) {
    case TC_EDIT_TERM:
        return tc_term_order(terms, e->new_term, e->old_term);
    case TC_EDIT_BAG:
        return z_bag_delta_cmp(terms, e->old_term, &program->collection[e->law_idx],
                               z_edit_t(arena, e), e->nt, z_edit_m(arena, e), e->nm,
                               NULL, 0, NULL, 0);
    case TC_EDIT_SET:
        return z_set_delta_cmp(terms, e->old_term, &program->collection[e->law_idx],
                               z_edit_t(arena, e), e->nt, z_edit_m(arena, e), e->nm,
                               NULL, 0, NULL, 0);
    case TC_EDIT_VEC:
        return z_vec_delta_cmp(terms, e->old_term, &program->collection[e->law_idx],
                               e->vec_index, e->vec_len, z_edit_m(arena, e), e->nm,
                               e->vec_index, 0, NULL, 0);
    }
    return 0;
}

static TcTerm z_materialize_edit(TcTerms *terms, const ProgramView *program,
                                 const ZMoveArena *arena, const TcLocalEdit *e) {
    switch (e->kind) {
    case TC_EDIT_TERM:
        return e->new_term;
    case TC_EDIT_BAG:
    case TC_EDIT_SET:
        return tc_collection_apply_delta(terms, e->old_term, &program->collection[e->law_idx],
                                         z_edit_t(arena, e), e->nt, z_edit_m(arena, e), e->nm);
    case TC_EDIT_VEC:
        return tc_collection_apply_vec_splice(terms, e->old_term, &program->collection[e->law_idx],
                                              e->vec_index, e->vec_len, z_edit_m(arena, e), e->nm);
    }
    return 0;
}

static TcTerm z_raw_plug_frame(TcTerms *terms, const ProgramView *program,
                               const TcZipperFrame *f, TcTerm child) {
    switch (f->kind) {
    case TC_ZFRAME_LAM:
        return tc_binding_form(terms, TC_BINDER_LAMBDA, &child, 1);
    case TC_ZFRAME_RIGID: {
        uint32_t n = tc_length(terms, f->parent);
        if (f->item >= n) return 0;
        TcTerm local[8];
        TcTerm *args = n <= 8 ? local : malloc((size_t)n * sizeof(*args));
        if (!args) return 0;
        for (uint32_t i = 0; i < n; ++i)
            args[i] = i == f->item ? child : tc_item(terms, f->parent, i);
        TcTerm res = tc_expression(terms, args, n);
        if (args != local) free(args);
        return res;
    }
    case TC_ZFRAME_BAG:
    case TC_ZFRAME_SET: {
        const TcCollectionLaw *law = &program->collection[f->law_idx];
        TcTerm taken = f->hole_old;
        return tc_collection_apply_delta(terms, f->parent, law, &taken, f->keep ? 0 : 1, &child, 1);
    }
    case TC_ZFRAME_VEC:
        return tc_collection_apply_vec_splice(terms, f->parent, &program->collection[f->law_idx],
                                              f->item - 1, 1, &child, 1);
    }
    return 0;
}

static TcTerm z_plug_suffix_new(TcTerms *terms, const ProgramView *program,
                                const ZMoveArena *arena,
                                const TcZipperFrame *frames, uint32_t start, uint32_t depth,
                                const TcLocalEdit *e) {
    TcTerm cur = z_materialize_edit(terms, program, arena, e);
    for (uint32_t i = depth; cur && i > start; --i)
        cur = z_raw_plug_frame(terms, program, &frames[i - 1], cur);
    return cur;
}

/* Streaming comparison of an existing expression `expr` (whose head matches law->head)
 * against a virtual bag/set/vec delta without materializing the delta. */
static int z_cmp_expr_vs_bag_delta(const TcTerms *terms, TcTerm expr, TcTerm parent_bag,
                                   const TcCollectionLaw *law,
                                   const TcTerm *taken, uint32_t nt,
                                   const TcTerm *made, uint32_t nm) {
    uint32_t en = tc_length(terms, expr) - 1;
    uint32_t np = 0;
    bool is_carrier = false;
    z_carrier_members(terms, parent_bag, law, &np, &is_carrier);
    uint32_t ei = 0, ip = 0, it = 0, im = 0;
    for (;;) {
        while (ip < np) {
            TcTerm p = z_carrier_at(terms, parent_bag, is_carrier, ip);
            while (it < nt && tc_term_order(terms, taken[it], p) < 0) ++it;
            if (it < nt && taken[it] == p) { ++ip; ++it; continue; }
            break;
        }
        bool has_d = (ip < np || im < nm);
        if (!has_d) return ei < en ? 1 : 0;
        if (ei >= en) return -1;
        TcTerm dval;
        if (ip < np && im < nm) {
            TcTerm p = z_carrier_at(terms, parent_bag, is_carrier, ip);
            if (tc_term_order(terms, p, made[im]) <= 0) { dval = p; ++ip; }
            else { dval = made[im++]; }
        } else if (ip < np) {
            dval = z_carrier_at(terms, parent_bag, is_carrier, ip++);
        } else {
            dval = made[im++];
        }
        int c = tc_term_order(terms, tc_item(terms, expr, 1 + ei), dval);
        if (c) return c;
        ++ei;
    }
}

static int z_cmp_expr_vs_set_delta(const TcTerms *terms, TcTerm expr, TcTerm parent_set,
                                   const TcCollectionLaw *law,
                                   const TcTerm *taken, uint32_t nt,
                                   const TcTerm *made, uint32_t nm) {
    uint32_t en = tc_length(terms, expr) - 1;
    uint32_t ns = 0;
    bool is_carrier = false;
    z_carrier_members(terms, parent_set, law, &ns, &is_carrier);
    uint32_t ei = 0, ip = 0, it = 0, im = 0;
    TcTerm last = 0;
    bool has_last = false;
    for (;;) {
        while (ip < ns) {
            TcTerm p = z_carrier_at(terms, parent_set, is_carrier, ip);
            while (it < nt && tc_term_order(terms, taken[it], p) < 0) ++it;
            if (it < nt && taken[it] == p) { ++ip; continue; }
            break;
        }
        TcTerm dval = 0;
        if (ip < ns && im < nm) {
            TcTerm p = z_carrier_at(terms, parent_set, is_carrier, ip);
            if (tc_term_order(terms, p, made[im]) <= 0) { dval = p; ++ip; }
            else { dval = made[im++]; }
        } else if (ip < ns) {
            dval = z_carrier_at(terms, parent_set, is_carrier, ip++);
        } else if (im < nm) {
            dval = made[im++];
        } else {
            return ei < en ? 1 : 0;
        }
        if (has_last && dval == last) continue;
        last = dval;
        has_last = true;
        if (ei >= en) return -1;
        int c = tc_term_order(terms, tc_item(terms, expr, 1 + ei), dval);
        if (c) return c;
        ++ei;
    }
}

static int z_cmp_expr_vs_vec_delta(const TcTerms *terms, TcTerm expr, TcTerm parent_vec,
                                   const TcCollectionLaw *law,
                                   uint32_t idx, uint32_t len, const TcTerm *repl, uint32_t nr) {
    uint32_t en = tc_length(terms, expr) - 1;
    uint32_t n = 0;
    bool is_carrier = false;
    z_carrier_members(terms, parent_vec, law, &n, &is_carrier);
    uint32_t tot = (n - len) + nr;
    uint32_t k = 0;
    while (k < en && k < tot) {
        TcTerm dval;
        if (k < idx) dval = z_carrier_at(terms, parent_vec, is_carrier, k);
        else if (k < idx + nr) dval = repl[k - idx];
        else dval = z_carrier_at(terms, parent_vec, is_carrier, idx + len + (k - idx - nr));
        int c = tc_term_order(terms, tc_item(terms, expr, 1 + k), dval);
        if (c) return c;
        ++k;
    }
    return en < tot ? -1 : en > tot ? 1 : 0;
}

static int z_cmp_term_vs_edit(TcTerms *terms, const ProgramView *program,
                              const ZMoveArena *arena, TcTerm t, const TcLocalEdit *e) {
    if (e->kind == TC_EDIT_TERM) return tc_term_order(terms, t, e->new_term);
    TcKind tk = z_norm_kind(tc_kind(terms, t));
    if (tk != TC_EXPRESSION) return tk < TC_EXPRESSION ? -1 : 1;
    if (tc_length(terms, t) == 0) return -1;
    const TcCollectionLaw *law = &program->collection[e->law_idx];
    if (tc_is_number(terms, t) && tc_digits_name(terms, law->head)) {
        TcTerm mat = z_materialize_edit(terms, program, arena, e);
        return mat ? tc_term_order(terms, t, mat) : 0;
    }
    int hc = tc_term_order(terms, tc_item(terms, t, 0), law->head);
    if (hc) return hc;
    if (e->kind == TC_EDIT_BAG)
        return z_cmp_expr_vs_bag_delta(terms, t, e->old_term, law,
                                       z_edit_t(arena, e), e->nt, z_edit_m(arena, e), e->nm);
    if (e->kind == TC_EDIT_SET)
        return z_cmp_expr_vs_set_delta(terms, t, e->old_term, law,
                                       z_edit_t(arena, e), e->nt, z_edit_m(arena, e), e->nm);
    return z_cmp_expr_vs_vec_delta(terms, t, e->old_term, law,
                                   e->vec_index, e->vec_len, z_edit_m(arena, e), e->nm);
}

static int z_cmp_term_vs_path(TcTerms *terms, const ProgramView *program,
                              const ZMoveArena *arena, TcTerm t,
                              const TcZipperFrame *frames, uint32_t pos, uint32_t depth,
                              const TcLocalEdit *e) {
    if (pos == depth) return z_cmp_term_vs_edit(terms, program, arena, t, e);
    const TcZipperFrame *f = &frames[pos];
    TcKind tk = z_norm_kind(tc_kind(terms, t));
    if (tk != TC_EXPRESSION) return tk < TC_EXPRESSION ? -1 : 1;
    uint32_t tn = tc_length(terms, t);
    if (tn == 0) return -1;
    TcTerm fhead = tc_item(terms, f->parent, 0);
    if (tc_is_number(terms, t) && tc_digits_name(terms, fhead)) {
        TcTerm mat = z_plug_suffix_new(terms, program, arena, frames, pos, depth, e);
        return mat ? tc_term_order(terms, t, mat) : 0;
    }
    int hc = tc_term_order(terms, tc_item(terms, t, 0), fhead);
    if (hc) return hc;
    if (f->kind == TC_ZFRAME_LAM) {
        if (tn < 2) return -1;
        int bc = z_cmp_term_vs_path(terms, program, arena, tc_item(terms, t, 1), frames, pos + 1, depth, e);
        if (bc) return bc;
        return tn > 2 ? 1 : 0;
    }
    if (f->kind == TC_ZFRAME_RIGID || f->kind == TC_ZFRAME_VEC) {
        uint32_t pn = tc_length(terms, f->parent);
        uint32_t lim = tn < pn ? tn : pn;
        for (uint32_t i = 1; i < lim; ++i) {
            int c;
            if (i == f->item)
                c = z_cmp_term_vs_path(terms, program, arena, tc_item(terms, t, i), frames, pos + 1, depth, e);
            else
                c = tc_term_order(terms, tc_item(terms, t, i), tc_item(terms, f->parent, i));
            if (c) return c;
        }
        return tn < pn ? -1 : tn > pn ? 1 : 0;
    }
    TcTerm new_child = z_plug_suffix_new(terms, program, arena, frames, pos + 1, depth, e);
    if (!new_child) return 0;
    const TcCollectionLaw *law = &program->collection[f->law_idx];
    TcTerm old_child = f->hole_old;
    if (f->kind == TC_ZFRAME_BAG)
        return z_cmp_expr_vs_bag_delta(terms, t, f->parent, law, &old_child, 1, &new_child, 1);
    return z_cmp_expr_vs_set_delta(terms, t, f->parent, law, &old_child, 1, &new_child, 1);
}

static int z_compare_same_site(TcTerms *terms, const ProgramView *program,
                               const ZMoveArena *a1, const TcLocalEdit *e1,
                               const ZMoveArena *a2, const TcLocalEdit *e2) {
    if (e1->kind == TC_EDIT_TERM)
        return z_cmp_term_vs_edit(terms, program, a2, e1->new_term, e2);
    if (e2->kind == TC_EDIT_TERM)
        return -z_cmp_term_vs_edit(terms, program, a1, e2->new_term, e1);
    if (e1->kind == TC_EDIT_BAG && e2->kind == TC_EDIT_BAG)
        return z_bag_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               z_edit_t(a1, e1), e1->nt, z_edit_m(a1, e1), e1->nm,
                               z_edit_t(a2, e2), e2->nt, z_edit_m(a2, e2), e2->nm);
    if (e1->kind == TC_EDIT_SET && e2->kind == TC_EDIT_SET)
        return z_set_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               z_edit_t(a1, e1), e1->nt, z_edit_m(a1, e1), e1->nm,
                               z_edit_t(a2, e2), e2->nt, z_edit_m(a2, e2), e2->nm);
    if (e1->kind == TC_EDIT_VEC && e2->kind == TC_EDIT_VEC)
        return z_vec_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               e1->vec_index, e1->vec_len, z_edit_m(a1, e1), e1->nm,
                               e2->vec_index, e2->vec_len, z_edit_m(a2, e2), e2->nm);
    return 0;
}

static int z_compare_ancestor_descendant(TcTerms *terms, const ProgramView *program,
                                         const ZMoveArena *a1, const TcLocalEdit *e1,
                                         const ZMoveArena *a2, const TcZipperFrame *f2s,
                                         uint32_t pos2, uint32_t depth2, const TcLocalEdit *e2) {
    if (e1->kind == TC_EDIT_TERM)
        return z_cmp_term_vs_path(terms, program, a2, e1->new_term, f2s, pos2, depth2, e2);
    const TcZipperFrame *f2 = &f2s[pos2];
    TcTerm new2 = z_plug_suffix_new(terms, program, a2, f2s, pos2 + 1, depth2, e2);
    if (!new2) return 0;
    if (e1->kind == TC_EDIT_BAG && f2->kind == TC_ZFRAME_BAG) {
        TcTerm old2 = f2->hole_old;
        return z_bag_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               z_edit_t(a1, e1), e1->nt, z_edit_m(a1, e1), e1->nm,
                               &old2, 1, &new2, 1);
    }
    if (e1->kind == TC_EDIT_SET && f2->kind == TC_ZFRAME_SET) {
        TcTerm old2 = f2->hole_old;
        return z_set_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               z_edit_t(a1, e1), e1->nt, z_edit_m(a1, e1), e1->nm,
                               &old2, 1, &new2, 1);
    }
    if (e1->kind == TC_EDIT_VEC && f2->kind == TC_ZFRAME_VEC)
        return z_vec_delta_cmp(terms, e1->old_term, &program->collection[e1->law_idx],
                               e1->vec_index, e1->vec_len, z_edit_m(a1, e1), e1->nm,
                               f2->item - 1, 1, &new2, 1);
    return 0;
}

/* Exact liftedDeltaCmp over outermost-first lifted spines. */
static int z_lifted_delta_cmp(TcTerms *terms, const ProgramView *program,
                              const ZMoveArena *a1, const TcZipperMove *m1,
                              const ZMoveArena *a2, const TcZipperMove *m2) {
    const TcZipperFrame *f1s = m1->depth ? (a1->frames_buf + m1->frame_off) : NULL;
    const TcZipperFrame *f2s = m2->depth ? (a2->frames_buf + m2->frame_off) : NULL;
    uint32_t d = 0;
    while (d < m1->depth && d < m2->depth) {
        const TcZipperFrame *f1 = &f1s[d];
        const TcZipperFrame *f2 = &f2s[d];
        if (f1->kind == TC_ZFRAME_LAM && f2->kind == TC_ZFRAME_LAM) {
            ++d;
            continue;
        }
        if ((f1->kind == TC_ZFRAME_RIGID && f2->kind == TC_ZFRAME_RIGID) ||
            (f1->kind == TC_ZFRAME_VEC && f2->kind == TC_ZFRAME_VEC)) {
            if (f1->item == f2->item) { ++d; continue; }
            if (f1->item < f2->item) {
                int dir1 = z_edit_direction(terms, program, a1, &m1->edit);
                if (dir1) return dir1;
                return -z_edit_direction(terms, program, a2, &m2->edit);
            }
            int dir2 = z_edit_direction(terms, program, a2, &m2->edit);
            if (dir2) return -dir2;
            return z_edit_direction(terms, program, a1, &m1->edit);
        }
        if (f1->kind == TC_ZFRAME_BAG && f2->kind == TC_ZFRAME_BAG) {
            if (f1->hole_old == f2->hole_old) { ++d; continue; }
            TcTerm old1 = f1->hole_old, old2 = f2->hole_old;
            TcTerm new1 = z_plug_suffix_new(terms, program, a1, f1s, d + 1, m1->depth, &m1->edit);
            TcTerm new2 = z_plug_suffix_new(terms, program, a2, f2s, d + 1, m2->depth, &m2->edit);
            if (!new1 || !new2) return 0;
            return z_bag_delta_cmp(terms, f1->parent, &program->collection[f1->law_idx],
                                   &old1, 1, &new1, 1, &old2, 1, &new2, 1);
        }
        if (f1->kind == TC_ZFRAME_SET && f2->kind == TC_ZFRAME_SET) {
            if (f1->hole_old == f2->hole_old) { ++d; continue; }
            TcTerm old1 = f1->hole_old, old2 = f2->hole_old;
            TcTerm new1 = z_plug_suffix_new(terms, program, a1, f1s, d + 1, m1->depth, &m1->edit);
            TcTerm new2 = z_plug_suffix_new(terms, program, a2, f2s, d + 1, m2->depth, &m2->edit);
            if (!new1 || !new2) return 0;
            return z_set_delta_cmp(terms, f1->parent, &program->collection[f1->law_idx],
                                   &old1, 1, &new1, 1, &old2, 1, &new2, 1);
        }
        return 0;
    }
    if (d == m1->depth && d == m2->depth)
        return z_compare_same_site(terms, program, a1, &m1->edit, a2, &m2->edit);
    if (d == m1->depth)
        return z_compare_ancestor_descendant(terms, program, a1, &m1->edit, a2, f2s, d, m2->depth, &m2->edit);
    return -z_compare_ancestor_descendant(terms, program, a2, &m2->edit, a1, f1s, d, m1->depth, &m1->edit);
}

static bool z_open_terms_to_buf(const TcTerms *terms, const TcCollectionLaw *law,
                                const TcTerm *src, uint32_t n, bool sort_and_dedup,
                                TcTerm **out, uint32_t *out_n) {
    uint32_t total = 0;
    for (uint32_t i = 0; i < n; ++i) {
        TcMemberSpan sp = tc_member_span(terms, law, src[i]);
        if (sp.count > UINT32_MAX - total) return false;
        total += sp.count;
    }
    if (!total) { *out = NULL; *out_n = 0; return true; }
    TcTerm *buf = malloc((size_t)total * sizeof(*buf));
    if (!buf) return false;
    uint32_t k = 0;
    for (uint32_t i = 0; i < n; ++i) {
        TcMemberSpan sp = tc_member_span(terms, law, src[i]);
        if (sp.splice) {
            for (uint32_t j = 0; j < sp.count; ++j) buf[k++] = tc_item(terms, src[i], j + 1);
        } else if (sp.count) {
            buf[k++] = src[i];
        }
    }
    if (sort_and_dedup && k > 1) {
        if (!tc_sort_terms(terms, buf, k)) { free(buf); return false; }
        if (law->kind == TC_SET) {
            uint32_t kept = 0;
            for (uint32_t i = 0; i < k; ++i)
                if (!kept || buf[kept - 1] != buf[i]) buf[kept++] = buf[i];
            k = kept;
        }
    }
    *out = buf;
    *out_n = k;
    return true;
}

static bool z_lift_term(TcTerms *terms, const ProgramView *program, ZMoveArena *arena,
                        TcZipperFrame *frames, uint32_t *io_depth,
                        TcTerm old_term, TcTerm new_term, TcLocalEdit *out_edit) {
    uint32_t depth = *io_depth;
    while (depth > 0) {
        const TcZipperFrame *f = &frames[depth - 1];
        if (f->kind == TC_ZFRAME_LAM) break;
        if (f->kind == TC_ZFRAME_RIGID) {
            if (program->cancellation.outer != 0 &&
                tc_length(terms, f->parent) == 2 &&
                tc_item(terms, f->parent, 0) == program->cancellation.outer &&
                tc_kind(terms, new_term) == TC_EXPRESSION &&
                tc_length(terms, new_term) == 2 &&
                tc_item(terms, new_term, 0) == program->cancellation.inner) {
                old_term = f->parent;
                new_term = tc_item(terms, new_term, 1);
                --depth;
                continue;
            }
            break;
        }
        const TcCollectionLaw *law = &program->collection[f->law_idx];
        if (f->kind == TC_ZFRAME_BAG) {
            if (!z_triggers_carrier(terms, law, new_term)) break;
            TcTerm *mbuf = NULL;
            uint32_t nm = 0;
            if (!z_open_terms_to_buf(terms, law, &new_term, 1, true, &mbuf, &nm)) return false;
            uint32_t np = 0;
            bool is_c = false;
            z_carrier_members(terms, f->parent, law, &np, &is_c);
            uint32_t est = (np > 0 ? np - 1 : 0) + nm;
            if (z_may_collapse_len(law, est)) {
                TcTerm col = tc_collection_apply_delta(terms, f->parent, law, &old_term, 1, mbuf, nm);
                if (!col) { free(mbuf); return false; }
                if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                    tc_item(terms, col, 0) != law->head) {
                    free(mbuf);
                    old_term = f->parent;
                    new_term = col;
                    --depth;
                    continue;
                }
            }
            *out_edit = (TcLocalEdit){.kind = TC_EDIT_BAG, .law_idx = f->law_idx, .old_term = f->parent};
            bool ok = z_edit_set_tm(arena, out_edit, &old_term, 1, mbuf, nm);
            free(mbuf);
            if (!ok) return false;
            *io_depth = depth - 1;
            return true;
        }
        if (f->kind == TC_ZFRAME_SET) {
            uint32_t ns = 0;
            bool is_c = false;
            z_carrier_members(terms, f->parent, law, &ns, &is_c);
            bool collides = (new_term != old_term) && z_set_contains(terms, f->parent, is_c, ns, new_term);
            if (!z_triggers_carrier(terms, law, new_term) && !collides) break;
            TcTerm *mbuf = NULL;
            uint32_t nm = 0;
            if (!z_open_terms_to_buf(terms, law, &new_term, 1, true, &mbuf, &nm)) return false;
            uint32_t rest_card = ns > 0 ? ns - 1 : 0;
            uint32_t est = rest_card > nm ? rest_card : nm;
            if (z_may_collapse_len(law, est)) {
                TcTerm col = tc_collection_apply_delta(terms, f->parent, law, &old_term, 1, mbuf, nm);
                if (!col) { free(mbuf); return false; }
                if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                    tc_item(terms, col, 0) != law->head) {
                    free(mbuf);
                    old_term = f->parent;
                    new_term = col;
                    --depth;
                    continue;
                }
            }
            *out_edit = (TcLocalEdit){.kind = TC_EDIT_SET, .law_idx = f->law_idx, .old_term = f->parent};
            bool ok = z_edit_set_tm(arena, out_edit, &old_term, 1, mbuf, nm);
            free(mbuf);
            if (!ok) return false;
            *io_depth = depth - 1;
            return true;
        }
        if (f->kind == TC_ZFRAME_VEC) {
            if (!z_triggers_carrier(terms, law, new_term)) break;
            TcTerm *rbuf = NULL;
            uint32_t nr = 0;
            if (!z_open_terms_to_buf(terms, law, &new_term, 1, false, &rbuf, &nr)) return false;
            uint32_t n = 0;
            bool is_c = false;
            z_carrier_members(terms, f->parent, law, &n, &is_c);
            uint32_t est = (n > 0 ? n - 1 : 0) + nr;
            if (z_may_collapse_len(law, est)) {
                TcTerm col = tc_collection_apply_vec_splice(terms, f->parent, law, f->item - 1, 1, rbuf, nr);
                if (!col) { free(rbuf); return false; }
                if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                    tc_item(terms, col, 0) != law->head) {
                    free(rbuf);
                    old_term = f->parent;
                    new_term = col;
                    --depth;
                    continue;
                }
            }
            *out_edit = (TcLocalEdit){.kind = TC_EDIT_VEC, .law_idx = f->law_idx,
                                      .old_term = f->parent, .vec_index = f->item - 1, .vec_len = 1};
            bool ok = z_edit_set_tm(arena, out_edit, NULL, 0, rbuf, nr);
            free(rbuf);
            if (!ok) return false;
            *io_depth = depth - 1;
            return true;
        }
        break;
    }
    *out_edit = (TcLocalEdit){.kind = TC_EDIT_TERM, .old_term = old_term, .new_term = new_term};
    *io_depth = depth;
    return true;
}

static bool z_has_set_frame(const TcZipperFrame *frames, uint32_t depth) {
    for (uint32_t i = 0; i < depth; ++i)
        if (frames[i].kind == TC_ZFRAME_SET) return true;
    return false;
}

/* Full spine-ascent lifting: keep==true outer set lift -> liftLocalEdit -> liftSetCollisions. */
static TcDecision z_lift_move(TcTerms *terms, const ProgramView *program, ZMoveArena *arena,
                              const TcZipperFrame *in_frames, uint32_t in_depth,
                              const TcLocalEdit *in_edit,
                              TcZipperFrame *work_frames, uint32_t *out_depth, TcLocalEdit *out_edit,
                              uint64_t *remaining) {
    if (in_depth) memcpy(work_frames, in_frames, (size_t)in_depth * sizeof(*in_frames));
    uint32_t depth = in_depth;
    TcLocalEdit edit = *in_edit;
    /* Immediate lift to outermost keep == true TC_ZFRAME_SET frame, if any. */
    for (uint32_t k = 0; k < depth; ++k) {
        if (work_frames[k].kind == TC_ZFRAME_SET && work_frames[k].keep) {
            TcTerm sub_new = z_plug_suffix_new(terms, program, arena, work_frames, k + 1, depth, &edit);
            if (!sub_new) return TC_DECIDED_NO_MEMORY;
            if (depth > k + 1) {
                TcDecision nst = tc_normalize_value(terms, sub_new, false, program, &sub_new, remaining);
                if (nst != TC_DECIDED_ADMITTED) return nst;
            }
            const TcCollectionLaw *law = &program->collection[work_frames[k].law_idx];
            TcTerm *mbuf = NULL;
            uint32_t nm = 0;
            if (!z_open_terms_to_buf(terms, law, &sub_new, 1, true, &mbuf, &nm))
                return TC_DECIDED_NO_MEMORY;
            edit = (TcLocalEdit){.kind = TC_EDIT_SET, .law_idx = work_frames[k].law_idx,
                                 .old_term = work_frames[k].parent};
            bool ok = z_edit_set_tm(arena, &edit, NULL, 0, mbuf, nm);
            free(mbuf);
            if (!ok) return TC_DECIDED_NO_MEMORY;
            depth = k;
            break;
        }
    }
    /* liftLocalEdit */
    if (edit.kind == TC_EDIT_TERM) {
        if (!z_lift_term(terms, program, arena, work_frames, &depth, edit.old_term, edit.new_term, &edit))
            return TC_DECIDED_NO_MEMORY;
    } else if (edit.kind == TC_EDIT_BAG) {
        const TcCollectionLaw *law = &program->collection[edit.law_idx];
        uint32_t np = 0;
        bool is_c = false;
        z_carrier_members(terms, edit.old_term, law, &np, &is_c);
        uint32_t est = (np >= edit.nt ? np - edit.nt : 0) + edit.nm;
        if (z_may_collapse_len(law, est)) {
            TcTerm col = z_materialize_edit(terms, program, arena, &edit);
            if (!col) return TC_DECIDED_NO_MEMORY;
            if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                tc_item(terms, col, 0) != law->head) {
                if (!z_lift_term(terms, program, arena, work_frames, &depth, edit.old_term, col, &edit))
                    return TC_DECIDED_NO_MEMORY;
            }
        }
    } else if (edit.kind == TC_EDIT_SET) {
        const TcCollectionLaw *law = &program->collection[edit.law_idx];
        uint32_t ns = 0;
        bool is_c = false;
        z_carrier_members(terms, edit.old_term, law, &ns, &is_c);
        uint32_t rem = ns >= edit.nt ? ns - edit.nt : 0;
        uint32_t est = rem > edit.nm ? rem : edit.nm;
        if (z_may_collapse_len(law, est)) {
            TcTerm col = z_materialize_edit(terms, program, arena, &edit);
            if (!col) return TC_DECIDED_NO_MEMORY;
            if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                tc_item(terms, col, 0) != law->head) {
                if (!z_lift_term(terms, program, arena, work_frames, &depth, edit.old_term, col, &edit))
                    return TC_DECIDED_NO_MEMORY;
            }
        }
    } else if (edit.kind == TC_EDIT_VEC) {
        const TcCollectionLaw *law = &program->collection[edit.law_idx];
        uint32_t n = 0;
        bool is_c = false;
        z_carrier_members(terms, edit.old_term, law, &n, &is_c);
        uint32_t est = (n >= edit.vec_len ? n - edit.vec_len : 0) + edit.nm;
        if (z_may_collapse_len(law, est)) {
            TcTerm col = z_materialize_edit(terms, program, arena, &edit);
            if (!col) return TC_DECIDED_NO_MEMORY;
            if (tc_kind(terms, col) != TC_EXPRESSION || !tc_length(terms, col) ||
                tc_item(terms, col, 0) != law->head) {
                if (!z_lift_term(terms, program, arena, work_frames, &depth, edit.old_term, col, &edit))
                    return TC_DECIDED_NO_MEMORY;
            }
        }
    }
    /* liftSetCollisions: O(1) instant bypass when no TC_ZFRAME_SET exists on the spine. */
    while (z_has_set_frame(work_frames, depth)) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        TcTerm cur_old = edit.old_term;
        TcTerm cur_new = z_materialize_edit(terms, program, arena, &edit);
        if (!cur_new) return TC_DECIDED_NO_MEMORY;
        bool collided = false;
        for (uint32_t idx = depth; idx > 0; --idx) {
            const TcZipperFrame *f = &work_frames[idx - 1];
            if (f->kind == TC_ZFRAME_SET) {
                const TcCollectionLaw *law = &program->collection[f->law_idx];
                uint32_t ns = 0;
                bool is_c = false;
                z_carrier_members(terms, f->parent, law, &ns, &is_c);
                if (cur_new != cur_old && z_set_contains(terms, f->parent, is_c, ns, cur_new)) {
                    uint32_t next_depth = idx;
                    if (!z_lift_term(terms, program, arena, work_frames, &next_depth, cur_old, cur_new, &edit))
                        return TC_DECIDED_NO_MEMORY;
                    depth = next_depth;
                    collided = true;
                    break;
                }
            }
            cur_old = f->parent;
            cur_new = z_raw_plug_frame(terms, program, f, cur_new);
            if (!cur_new) return TC_DECIDED_NO_MEMORY;
        }
        if (!collided) break;
    }
    *out_depth = depth;
    *out_edit = edit;
    return TC_DECIDED_ADMITTED;
}

/* Exact tc_labeled_moves_in traversal tie-break for equal successors (TcSpelling parity). */
static int z_orig_order_cmp(const TcTerms *terms, const ZMoveArena *a1, const TcZipperMove *m1,
                            const ZMoveArena *a2, const TcZipperMove *m2) {
    const TcContextSelector *p1 = m1->orig_depth ? (a1->sels_buf + m1->orig_path_off) : NULL;
    const TcContextSelector *p2 = m2->orig_depth ? (a2->sels_buf + m2->orig_path_off) : NULL;
    uint32_t lim = m1->orig_depth < m2->orig_depth ? m1->orig_depth : m2->orig_depth;
    for (uint32_t i = 0; i < lim; ++i) {
        if (p1[i].port != p2[i].port) return p1[i].port < p2[i].port ? -1 : 1;
        if (p1[i].keep != p2[i].keep) return !p1[i].keep ? -1 : 1;
    }
    if (m1->orig_depth != m2->orig_depth) return m1->orig_depth < m2->orig_depth ? -1 : 1;
    if (m1->rule != m2->rule) return m1->rule < m2->rule ? -1 : 1;
    if (m1->phase != m2->phase) return m1->phase < m2->phase ? -1 : 1;
    if (m1->from_join && m2->from_join && m1->match_k == m2->match_k) {
        for (uint8_t i = 0; i < m1->match_k; ++i) {
            if (m1->match_tuple[i] != m2->match_tuple[i]) {
                int c = tc_term_order(terms, m1->match_tuple[i], m2->match_tuple[i]);
                if (c) return m1->is_cut ? -c : c;
            }
        }
        if (m1->retain_mask != m2->retain_mask)
            return m1->retain_mask < m2->retain_mask ? -1 : 1;
    }
    if (m1->edit.kind == TC_EDIT_VEC && m2->edit.kind == TC_EDIT_VEC) {
        if (m1->edit.vec_index != m2->edit.vec_index)
            return m1->edit.vec_index < m2->edit.vec_index ? -1 : 1;
        if (m1->edit.vec_len != m2->edit.vec_len)
            return m1->edit.vec_len < m2->edit.vec_len ? -1 : 1;
    }
    if (!m1->from_join && !m2->from_join && m1->local_move_idx != m2->local_move_idx)
        return m1->local_move_idx < m2->local_move_idx ? -1 : 1;
    return 0;
}

/* ---- Per-Bag Incremental Cache & Subtree Cache ----------------------------- */

enum {
    Z_MAX_BAG_CACHE = 256,
    Z_MAX_SUBTREE_CACHE = 4096,
    Z_MAX_CACHED_SUB_MOVES = 64,
    Z_MAX_SCOPE_BINDERS = 32
};

typedef struct {
    TcTerm member;
    uint32_t count;
    uint32_t match_head;      /* 1-based head in inv_nodes, 0 = empty */
    uint32_t active_mem_pos;  /* position in active_members[], UINT32_MAX if inert */
    bool active_checked;
    bool active_opens_body;
    bool occupied;
} ZBagMemberSlot;

typedef struct {
    uint32_t match_idx;
    uint32_t next; /* 1-based next in inv_nodes (or free list), 0 = end */
    uint64_t gen;
} ZInvNode;

typedef struct {
    TcTerm member;
    uint32_t count;
} ZBucketItem;

typedef struct {
    uint32_t plan_idx;
    uint32_t slot;
    TcTerm key;
    ZBucketItem *items;
    uint32_t count, cap;
    bool occupied;
} ZKeyBucket;

typedef struct {
    uint32_t plan_idx;
    uint32_t rule;
    bool is_cut;
    bool dead;
    uint8_t k;
    uint8_t distinct_k;
    uint64_t gen;
    TcTerm tuple[TC_JOIN_MAX_SLOTS];
    uint32_t nt, nm;
    TcTerm taken[TC_JOIN_MAX_SLOTS];
    TcTerm made_inline[TC_EDIT_INLINE];
    TcTerm *made_heap;
    TcTerm raw_rhs_term;
    uint32_t retain_mask;
    uint32_t active_pos; /* index in active_matches[] */
} ZCachedJoinMatch;

typedef struct {
    uint32_t plan_idx;
    uint8_t k;
    TcTerm tuple[TC_JOIN_MAX_SLOTS];
    bool occupied;
} ZTupleSeenSlot;

typedef struct {
    TcTerm bag_term;
    TcTerm sort;
    uint32_t law_idx;
    uint32_t scope_hash;
    uint32_t scope_len;
    TcTerm scope_sorts[Z_MAX_SCOPE_BINDERS];
    uint32_t total_members;
    /* Open-addressed member multiplicity & inverted-list table */
    ZBagMemberSlot *mem_slots;
    size_t mem_cap, mem_used;
    /* Inverted list node pool with generation tags & free-list recycling */
    ZInvNode *inv_nodes;
    size_t inv_len, inv_cap;
    uint32_t inv_free_head;
    uint32_t inv_free_count;
    uint32_t inv_stale_count;
    uint64_t next_match_gen;
    /* Active (non-inert) distinct members */
    TcTerm *active_members;
    bool *active_opens;
    uint32_t active_mem_count, active_mem_cap;
    /* Open-addressed key buckets: (plan_idx, slot, key) -> ZBucketItem[] */
    ZKeyBucket *buckets;
    size_t bucket_cap, bucket_used;
    /* Cached join/single matches + compact live list + free list */
    ZCachedJoinMatch *matches;
    uint32_t matches_len, matches_cap;
    uint32_t *active_matches;
    uint32_t active_match_count, active_match_cap;
    uint32_t *free_matches;
    uint32_t free_match_count, free_match_cap;
    /* Deduplication set for (plan_idx, tuple) */
    ZTupleSeenSlot *seen_tuples;
    size_t seen_cap, seen_used;
} ZBagCacheEntry;

typedef struct {
    TcTerm subterm;
    TcTerm sort;
    uint32_t scope_hash;
    uint32_t scope_len;
    TcTerm scope_sorts[Z_MAX_SCOPE_BINDERS];
    bool opens_body;
    bool has_moves;
    bool moves_cached;
    bool occupied;
    TcZipperMove *moves;
    uint32_t move_count;
    ZMoveArena arena;
} ZSubtreeEntry;

typedef struct {
    TcTerm mini_lhs;
    TcTerm mini_rhs;
    TcSpelling mini_products;
    uint32_t rest_rhs_pos;
    bool built;
    bool products_built;
    bool empty_rhs;
} ZRuleMini;

typedef struct {
    TcTerm bag_prev;
    TcTerm bag_next;
    TcTerm sort;
    uint32_t law_idx;
    uint32_t scope_hash;
    uint32_t scope_len;
    TcTerm scope_sorts[Z_MAX_SCOPE_BINDERS];
    uint32_t nt, nm;
    TcTerm *taken;
    TcTerm *made;
} ZSpineBagDelta;

struct TcZipperRun {
    TcTermReader reader;
    TcTerms *terms;
    ProgramView program;
    TcInterpretation how;
    uint64_t collections;
    TcTerm tuple_head;
    TcBinder *binder;
    TcRuleLeft owned_left;
    bool uses_owned_left;
    bool typed_rewrites;
    bool has_unit_rules;
    bool has_singleton_laws;
    bool *rule_matches_unit;
    bool unit_checked;
    ZRuleMini *rule_mini;
    size_t rule_mini_count;
    bool initial_formed_ok;
    TcTerm last_root;
    TcTerm last_root_sort;
    /* Reusable private names for binder depths 0..Z_MAX_SCOPE_BINDERS-1 */
    TcTerm binder_vars[Z_MAX_SCOPE_BINDERS];
    uint32_t binder_var_count;
    /* Bag cache (flat hash table of pointers; bag_table_used tracks live + tombstones) */
    ZBagCacheEntry **bag_table;
    size_t bag_table_cap, bag_table_count, bag_table_used;
    /* Subtree cache */
    ZSubtreeEntry *sub_table;
    size_t sub_table_cap, sub_table_count;
    /* Per-step execution scratch & schedule state */
    bool step_rotating;
    bool step_fallback;
    bool step_oom;
    bool step_interrupted;
    TcTerm cur_subject;
    TcSpelling cur_subject_sp;
    TcTerm cur_root_sort;
    /* Canonical best-slot with dual-arena swap (O(1) peak memory) */
    bool has_best;
    TcZipperMove best_move;
    ZMoveArena best_arena;
    ZMoveArena cand_arena;
    /* Rotating candidate list */
    TcZipperMove *rot_moves;
    size_t rot_count, rot_cap;
    size_t *rot_order;
    size_t rot_order_cap;
    ZMoveArena rot_arena;
    /* Active DFS stacks (outermost-first) */
    TcZipperFrame *dfs_frames;
    TcContextSelector *dfs_sels;
    TcZipperFrame *lift_work;
    size_t dfs_cap;
    /* Open binder scope during DFS */
    TcSortEntry open_scope[Z_MAX_SCOPE_BINDERS];
    uint32_t open_scope_count;
    TcTerm scope_sorts[Z_MAX_SCOPE_BINDERS];
    uint32_t scope_depth;
    uint32_t scope_hash;
    /* Spine bag deltas collected during single-winner materialization */
    ZSpineBagDelta *spine_deltas;
    size_t spine_delta_count, spine_delta_cap;
};

static inline uint64_t z_mix64(uint64_t x) {
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static uint32_t z_hash_scope(const TcTerm *sorts, uint32_t len) {
    uint64_t h = UINT64_C(0x517cc1b727220a95) ^ len;
    for (uint32_t i = 0; i < len; ++i)
        h = z_mix64(h ^ sorts[i]);
    return (uint32_t)(h ^ (h >> 32));
}

static bool z_scope_eq(const TcTerm *a, uint32_t alen, const TcTerm *b, uint32_t blen) {
    if (alen != blen) return false;
    for (uint32_t i = 0; i < alen; ++i)
        if (a[i] != b[i]) return false;
    return true;
}

static const TcRuleLeft *z_get_rule_left(TcZipperRun *run) {
    const TcRuleIndex *idx = rule_index(run->terms, &run->program);
    if (idx && idx->left) return idx->left;
    if (!run->uses_owned_left) {
        if (!build_carrier_plans(run->terms, &run->program, &run->owned_left)) return NULL;
        run->uses_owned_left = true;
    }
    return &run->owned_left;
}

static const TcCarrierPlan *z_find_carrier_plan(TcZipperRun *run, TcTerm head) {
    const TcRuleLeft *rl = z_get_rule_left(run);
    if (!rl) return NULL;
    for (size_t i = 0; i < rl->carrier_count; ++i)
        if (rl->carriers[i].head == head) return &rl->carriers[i];
    return NULL;
}

/* ---- ZBagCacheEntry memory management & table ops -------------------------- */

static void z_bag_entry_free(ZBagCacheEntry *e) {
    if (!e) return;
    free(e->mem_slots);
    free(e->inv_nodes);
    free(e->active_members);
    free(e->active_opens);
    if (e->buckets) {
        for (size_t i = 0; i < e->bucket_cap; ++i) free(e->buckets[i].items);
        free(e->buckets);
    }
    if (e->matches) {
        for (uint32_t i = 0; i < e->matches_len; ++i) free(e->matches[i].made_heap);
        free(e->matches);
    }
    free(e->active_matches);
    free(e->free_matches);
    free(e->seen_tuples);
    free(e);
}

static void z_clear_bag_cache(TcZipperRun *run) {
    if (run->bag_table) {
        for (size_t i = 0; i < run->bag_table_cap; ++i) {
            if (run->bag_table[i] && run->bag_table[i] != (ZBagCacheEntry *)(uintptr_t)1)
                z_bag_entry_free(run->bag_table[i]);
            run->bag_table[i] = NULL;
        }
    }
    run->bag_table_count = 0;
    run->bag_table_used = 0;
}

static void z_clear_subtree_cache(TcZipperRun *run) {
    if (run->sub_table) {
        for (size_t i = 0; i < run->sub_table_cap; ++i) {
            if (run->sub_table[i].occupied) {
                free(run->sub_table[i].moves);
                z_arena_free(&run->sub_table[i].arena);
                run->sub_table[i] = (ZSubtreeEntry){0};
            }
        }
    }
    run->sub_table_count = 0;
}

static void z_clear_spine_deltas(TcZipperRun *run) {
    for (size_t i = 0; i < run->spine_delta_count; ++i) {
        free(run->spine_deltas[i].taken);
        free(run->spine_deltas[i].made);
    }
    run->spine_delta_count = 0;
}

static void z_run_clear_term_caches(TcZipperRun *run) {
    z_clear_bag_cache(run);
    z_clear_subtree_cache(run);
    z_clear_spine_deltas(run);
    run->tuple_head = 0;
    run->last_root = 0;
    run->last_root_sort = 0;
    run->initial_formed_ok = false;
    run->binder_var_count = 0;
    run->unit_checked = false;
    if (run->rule_mini) {
        for (size_t i = 0; i < run->rule_mini_count; ++i)
            run->rule_mini[i] = (ZRuleMini){0};
    }
    if (run->binder) tc_binder_forget_recycled(run->binder);
}

static void z_run_collected(TcTermReader *reader) {
    TcZipperRun *run = (TcZipperRun *)reader;
    z_run_clear_term_caches(run);
    run->collections = run->terms->collections;
}

static uint64_t z_bag_key_hash(TcTerm bag_term, uint32_t law_idx, TcTerm sort, uint32_t scope_hash) {
    return z_mix64(((uint64_t)bag_term << 32) | law_idx) ^
           z_mix64(((uint64_t)sort << 32) | scope_hash);
}

static bool z_bag_table_rehash(TcZipperRun *run, size_t new_cap) {
    ZBagCacheEntry **tbl = calloc(new_cap, sizeof(*tbl));
    if (!tbl) return false;
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < run->bag_table_cap; ++i) {
        ZBagCacheEntry *e = run->bag_table[i];
        if (!e || e == (ZBagCacheEntry *)(uintptr_t)1) continue;
        size_t pos = (size_t)z_bag_key_hash(e->bag_term, e->law_idx, e->sort, e->scope_hash) & mask;
        while (tbl[pos]) pos = (pos + 1) & mask;
        tbl[pos] = e;
    }
    free(run->bag_table);
    run->bag_table = tbl;
    run->bag_table_cap = new_cap;
    run->bag_table_used = run->bag_table_count;
    return true;
}

static ZBagCacheEntry *z_bag_cache_get(const TcZipperRun *run, TcTerm bag_term, uint32_t law_idx,
                                       TcTerm sort, uint32_t scope_hash,
                                       const TcTerm *scope_sorts, uint32_t scope_len) {
    if (!run->bag_table_cap || !run->bag_table_count) return NULL;
    size_t mask = run->bag_table_cap - 1;
    size_t pos = (size_t)z_bag_key_hash(bag_term, law_idx, sort, scope_hash) & mask;
    for (;;) {
        ZBagCacheEntry *e = run->bag_table[pos];
        if (!e) return NULL;
        if (e != (ZBagCacheEntry *)(uintptr_t)1 &&
            e->bag_term == bag_term && e->law_idx == law_idx && e->sort == sort &&
            e->scope_hash == scope_hash &&
            z_scope_eq(e->scope_sorts, e->scope_len, scope_sorts, scope_len))
            return e;
        pos = (pos + 1) & mask;
    }
}

static ZBagCacheEntry *z_bag_cache_take(TcZipperRun *run, TcTerm bag_term, uint32_t law_idx,
                                        TcTerm sort, uint32_t scope_hash,
                                        const TcTerm *scope_sorts, uint32_t scope_len) {
    if (!run->bag_table_cap || !run->bag_table_count) return NULL;
    size_t mask = run->bag_table_cap - 1;
    size_t pos = (size_t)z_bag_key_hash(bag_term, law_idx, sort, scope_hash) & mask;
    for (;;) {
        ZBagCacheEntry *e = run->bag_table[pos];
        if (!e) return NULL;
        if (e != (ZBagCacheEntry *)(uintptr_t)1 &&
            e->bag_term == bag_term && e->law_idx == law_idx && e->sort == sort &&
            e->scope_hash == scope_hash &&
            z_scope_eq(e->scope_sorts, e->scope_len, scope_sorts, scope_len)) {
            run->bag_table[pos] = (ZBagCacheEntry *)(uintptr_t)1;
            --run->bag_table_count;
            return e;
        }
        pos = (pos + 1) & mask;
    }
}

static bool z_bag_cache_put(TcZipperRun *run, ZBagCacheEntry *e) {
    if (run->bag_table_count >= Z_MAX_BAG_CACHE) z_clear_bag_cache(run);
    if (!run->bag_table_cap || (run->bag_table_used + 1) * 2 >= run->bag_table_cap) {
        size_t cap = !run->bag_table_cap ? 32 :
                     (run->bag_table_count * 4 < run->bag_table_cap
                          ? run->bag_table_cap
                          : run->bag_table_cap * 2);
        if (!z_bag_table_rehash(run, cap)) return false;
    }
    size_t mask = run->bag_table_cap - 1;
    size_t pos = (size_t)z_bag_key_hash(e->bag_term, e->law_idx, e->sort, e->scope_hash) & mask;
    size_t first_tomb = SIZE_MAX;
    for (;;) {
        ZBagCacheEntry *cur = run->bag_table[pos];
        if (!cur) {
            if (first_tomb != SIZE_MAX) {
                pos = first_tomb;
            } else {
                ++run->bag_table_used;
            }
            run->bag_table[pos] = e;
            ++run->bag_table_count;
            return true;
        }
        if (cur == (ZBagCacheEntry *)(uintptr_t)1) {
            if (first_tomb == SIZE_MAX) first_tomb = pos;
        } else if (cur->bag_term == e->bag_term && cur->law_idx == e->law_idx &&
                   cur->sort == e->sort && cur->scope_hash == e->scope_hash &&
                   z_scope_eq(cur->scope_sorts, cur->scope_len, e->scope_sorts, e->scope_len)) {
            if (cur != e) z_bag_entry_free(cur);
            run->bag_table[pos] = e;
            return true;
        }
        pos = (pos + 1) & mask;
    }
}

/* ---- Per-Bag member_counts, buckets, tuple_seen, and match ops ------------- */

static ZBagMemberSlot *z_bag_member_find(ZBagCacheEntry *e, TcTerm m, bool create) {
    if (!e->mem_cap || (create && (e->mem_used + 1) * 2 >= e->mem_cap)) {
        size_t new_cap = e->mem_cap ? e->mem_cap * 2 : 32;
        ZBagMemberSlot *ns = calloc(new_cap, sizeof(*ns));
        if (!ns) return NULL;
        size_t mask = new_cap - 1;
        for (size_t i = 0; i < e->mem_cap; ++i) {
            if (!e->mem_slots[i].occupied) continue;
            size_t p = (size_t)z_mix64(e->mem_slots[i].member) & mask;
            while (ns[p].occupied) p = (p + 1) & mask;
            ns[p] = e->mem_slots[i];
        }
        free(e->mem_slots);
        e->mem_slots = ns;
        e->mem_cap = new_cap;
    }
    size_t mask = e->mem_cap - 1;
    size_t p = (size_t)z_mix64(m) & mask;
    for (;;) {
        if (!e->mem_slots[p].occupied) {
            if (!create) return NULL;
            e->mem_slots[p] = (ZBagMemberSlot){.member = m, .active_mem_pos = UINT32_MAX, .occupied = true};
            ++e->mem_used;
            return &e->mem_slots[p];
        }
        if (e->mem_slots[p].member == m) return &e->mem_slots[p];
        p = (p + 1) & mask;
    }
}

static uint32_t z_bag_member_count(ZBagCacheEntry *e, TcTerm m) {
    ZBagMemberSlot *s = z_bag_member_find(e, m, false);
    return s ? s->count : 0;
}

static bool z_bag_active_mem_add(ZBagCacheEntry *e, ZBagMemberSlot *s, bool opens_body) {
    if (s->active_mem_pos != UINT32_MAX) return true;
    if (e->active_mem_count == e->active_mem_cap) {
        uint32_t cap = e->active_mem_cap ? e->active_mem_cap * 2 : 8;
        TcTerm *am = realloc(e->active_members, (size_t)cap * sizeof(*am));
        bool *ao = am ? realloc(e->active_opens, (size_t)cap * sizeof(*ao)) : NULL;
        if (!am || !ao) {
            if (am) e->active_members = am;
            return false;
        }
        e->active_members = am;
        e->active_opens = ao;
        e->active_mem_cap = cap;
    }
    uint32_t pos = e->active_mem_count++;
    e->active_members[pos] = s->member;
    e->active_opens[pos] = opens_body;
    s->active_mem_pos = pos;
    s->active_opens_body = opens_body;
    return true;
}

static void z_bag_active_mem_remove(ZBagCacheEntry *e, ZBagMemberSlot *s) {
    uint32_t pos = s->active_mem_pos;
    if (pos == UINT32_MAX) return;
    uint32_t last = --e->active_mem_count;
    if (pos != last) {
        TcTerm moved = e->active_members[last];
        bool moved_open = e->active_opens[last];
        e->active_members[pos] = moved;
        e->active_opens[pos] = moved_open;
        ZBagMemberSlot *ms = z_bag_member_find(e, moved, false);
        if (ms) ms->active_mem_pos = pos;
    }
    s->active_mem_pos = UINT32_MAX;
}

static uint64_t z_bucket_hash(uint32_t plan_idx, uint32_t slot, TcTerm key) {
    return z_mix64(((uint64_t)plan_idx << 32) | slot) ^ z_mix64(key);
}

static ZKeyBucket *z_bucket_find(ZBagCacheEntry *e, uint32_t plan_idx, uint32_t slot,
                                 TcTerm key, bool create) {
    if (!e->bucket_cap || (create && (e->bucket_used + 1) * 2 >= e->bucket_cap)) {
        size_t new_cap = e->bucket_cap ? e->bucket_cap * 2 : 32;
        ZKeyBucket *nb = calloc(new_cap, sizeof(*nb));
        if (!nb) return NULL;
        size_t mask = new_cap - 1;
        for (size_t i = 0; i < e->bucket_cap; ++i) {
            if (!e->buckets[i].occupied) continue;
            size_t p = (size_t)z_bucket_hash(e->buckets[i].plan_idx, e->buckets[i].slot,
                                             e->buckets[i].key) & mask;
            while (nb[p].occupied) p = (p + 1) & mask;
            nb[p] = e->buckets[i];
        }
        free(e->buckets);
        e->buckets = nb;
        e->bucket_cap = new_cap;
    }
    size_t mask = e->bucket_cap - 1;
    size_t p = (size_t)z_bucket_hash(plan_idx, slot, key) & mask;
    for (;;) {
        if (!e->buckets[p].occupied) {
            if (!create) return NULL;
            e->buckets[p] = (ZKeyBucket){.plan_idx = plan_idx, .slot = slot, .key = key, .occupied = true};
            ++e->bucket_used;
            return &e->buckets[p];
        }
        if (e->buckets[p].plan_idx == plan_idx && e->buckets[p].slot == slot &&
            e->buckets[p].key == key)
            return &e->buckets[p];
        p = (p + 1) & mask;
    }
}

static bool z_bucket_set_member(ZKeyBucket *b, TcTerm m, uint32_t count) {
    for (uint32_t i = 0; i < b->count; ++i) {
        if (b->items[i].member == m) {
            if (count == 0) {
                b->items[i] = b->items[--b->count];
            } else {
                b->items[i].count = count;
            }
            return true;
        }
    }
    if (count == 0) return true;
    if (b->count == b->cap) {
        uint32_t cap = b->cap ? b->cap * 2 : 4;
        ZBucketItem *grown = realloc(b->items, (size_t)cap * sizeof(*grown));
        if (!grown) return false;
        b->items = grown;
        b->cap = cap;
    }
    b->items[b->count++] = (ZBucketItem){.member = m, .count = count};
    return true;
}

static uint64_t z_tuple_hash(uint32_t plan_idx, const TcTerm *tuple, uint8_t k) {
    uint64_t h = z_mix64(((uint64_t)plan_idx << 8) | k);
    for (uint8_t i = 0; i < k; ++i) h = z_mix64(h ^ tuple[i]);
    return h;
}

static bool z_tuple_seen_rehash(ZBagCacheEntry *e, size_t new_cap) {
    ZTupleSeenSlot *ns = calloc(new_cap, sizeof(*ns));
    if (!ns) return false;
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < e->seen_cap; ++i) {
        if (!e->seen_tuples[i].occupied) continue;
        size_t p = (size_t)z_tuple_hash(e->seen_tuples[i].plan_idx, e->seen_tuples[i].tuple,
                                        e->seen_tuples[i].k) & mask;
        while (ns[p].occupied) p = (p + 1) & mask;
        ns[p] = e->seen_tuples[i];
    }
    free(e->seen_tuples);
    e->seen_tuples = ns;
    e->seen_cap = new_cap;
    return true;
}

static bool z_tuple_seen_insert(ZBagCacheEntry *e, uint32_t plan_idx, const TcTerm *tuple,
                                uint8_t k, bool *already) {
    if (!e->seen_cap || (e->seen_used + 1) * 2 >= e->seen_cap) {
        if (!z_tuple_seen_rehash(e, e->seen_cap ? e->seen_cap * 2 : 32)) return false;
    }
    size_t mask = e->seen_cap - 1;
    size_t p = (size_t)z_tuple_hash(plan_idx, tuple, k) & mask;
    for (;;) {
        if (!e->seen_tuples[p].occupied) {
            ZTupleSeenSlot slot = {.plan_idx = plan_idx, .k = k, .occupied = true};
            memcpy(slot.tuple, tuple, (size_t)k * sizeof(*tuple));
            e->seen_tuples[p] = slot;
            ++e->seen_used;
            *already = false;
            return true;
        }
        if (e->seen_tuples[p].plan_idx == plan_idx && e->seen_tuples[p].k == k &&
            memcmp(e->seen_tuples[p].tuple, tuple, (size_t)k * sizeof(*tuple)) == 0) {
            *already = true;
            return true;
        }
        p = (p + 1) & mask;
    }
}

static void z_tuple_seen_clear(ZBagCacheEntry *e) {
    if (e->seen_tuples && e->seen_cap)
        memset(e->seen_tuples, 0, e->seen_cap * sizeof(*e->seen_tuples));
    e->seen_used = 0;
}

static void z_bag_sweep_inv_nodes(ZBagCacheEntry *e) {
    for (size_t i = 0; i < e->mem_cap; ++i) {
        if (!e->mem_slots[i].occupied) continue;
        uint32_t *link = &e->mem_slots[i].match_head;
        while (*link) {
            uint32_t nid = *link;
            ZInvNode *nd = &e->inv_nodes[nid - 1];
            uint32_t mid = nd->match_idx;
            if (e->matches[mid].dead || e->matches[mid].gen != nd->gen) {
                *link = nd->next;
                nd->next = e->inv_free_head;
                e->inv_free_head = nid;
                ++e->inv_free_count;
            } else {
                link = &nd->next;
            }
        }
    }
    e->inv_stale_count = 0;
}

static bool z_bag_add_match(ZBagCacheEntry *e, const ZCachedJoinMatch *src, const TcTerm *made) {
    /* Collect distinct tuple members up front. */
    TcTerm distinct_mems[TC_JOIN_MAX_SLOTS];
    uint8_t distinct_k = 0;
    for (uint8_t i = 0; i < src->k; ++i) {
        TcTerm mem = src->tuple[i];
        bool dup = false;
        for (uint8_t j = 0; j < distinct_k; ++j)
            if (distinct_mems[j] == mem) { dup = true; break; }
        if (!dup) distinct_mems[distinct_k++] = mem;
    }
    /* Pre-allocate ALL resources BEFORE mutating match count, free list, or inverted lists (OOM-safe). */
    if (e->free_match_count == 0 && e->matches_len == e->matches_cap) {
        if (e->matches_cap > UINT32_MAX / 2) return false;
        uint32_t cap = e->matches_cap ? e->matches_cap * 2 : 16;
        ZCachedJoinMatch *gm = realloc(e->matches, (size_t)cap * sizeof(*gm));
        if (!gm) return false;
        memset(gm + e->matches_cap, 0, (size_t)(cap - e->matches_cap) * sizeof(*gm));
        e->matches = gm;
        e->matches_cap = cap;
    }
    if (e->active_match_count == e->active_match_cap) {
        if (e->active_match_cap > UINT32_MAX / 2) return false;
        uint32_t cap = e->active_match_cap ? e->active_match_cap * 2 : 16;
        uint32_t *ga = realloc(e->active_matches, (size_t)cap * sizeof(*ga));
        if (!ga) return false;
        e->active_matches = ga;
        e->active_match_cap = cap;
    }
    for (uint8_t i = 0; i < distinct_k; ++i) {
        if (!z_bag_member_find(e, distinct_mems[i], true)) return false;
    }
    if (e->inv_free_count < distinct_k) {
        size_t need_new = (size_t)(distinct_k - e->inv_free_count);
        if (e->inv_len + need_new > e->inv_cap &&
            e->inv_stale_count >= e->mem_cap && e->inv_stale_count * 2 >= e->inv_len) {
            z_bag_sweep_inv_nodes(e);
        }
        if (e->inv_free_count < distinct_k) {
            need_new = (size_t)(distinct_k - e->inv_free_count);
            if (e->inv_len + need_new > e->inv_cap) {
                size_t cap = e->inv_cap ? e->inv_cap * 2 : 32;
                while (cap < e->inv_len + need_new) {
                    if (cap > SIZE_MAX / 2 / sizeof(*e->inv_nodes)) return false;
                    cap *= 2;
                }
                ZInvNode *gi = realloc(e->inv_nodes, cap * sizeof(*gi));
                if (!gi) return false;
                e->inv_nodes = gi;
                e->inv_cap = cap;
            }
        }
    }
    TcTerm *made_heap = NULL;
    if (src->nm > TC_EDIT_INLINE) {
        made_heap = malloc((size_t)src->nm * sizeof(*made));
        if (!made_heap) return false;
        memcpy(made_heap, made, (size_t)src->nm * sizeof(*made));
    }
    /* Infallible commit: zero allocations below this point. */
    uint32_t mid = e->free_match_count > 0 ? e->free_matches[--e->free_match_count] : e->matches_len++;
    uint64_t mgen = ++e->next_match_gen;
    ZCachedJoinMatch m = *src;
    m.dead = false;
    m.gen = mgen;
    m.distinct_k = distinct_k;
    m.made_heap = made_heap;
    if (m.nm <= TC_EDIT_INLINE && m.nm)
        memcpy(m.made_inline, made, (size_t)m.nm * sizeof(*made));
    m.active_pos = e->active_match_count;
    e->active_matches[e->active_match_count++] = mid;
    e->matches[mid] = m;
    for (uint8_t i = 0; i < distinct_k; ++i) {
        ZBagMemberSlot *ms = z_bag_member_find(e, distinct_mems[i], false);
        uint32_t node_id;
        if (e->inv_free_head) {
            node_id = e->inv_free_head;
            e->inv_free_head = e->inv_nodes[node_id - 1].next;
            --e->inv_free_count;
        } else {
            node_id = (uint32_t)e->inv_len + 1;
            ++e->inv_len;
        }
        e->inv_nodes[node_id - 1] = (ZInvNode){.match_idx = mid, .next = ms->match_head, .gen = mgen};
        ms->match_head = node_id;
    }
    return true;
}

static bool z_bag_kill_match(ZBagCacheEntry *e, uint32_t mid) {
    ZCachedJoinMatch *m = &e->matches[mid];
    if (m->dead) return true;
    m->dead = true;
    e->inv_stale_count += m->distinct_k;
    free(m->made_heap);
    m->made_heap = NULL;
    uint32_t pos = m->active_pos;
    uint32_t last = --e->active_match_count;
    if (pos != last) {
        uint32_t moved_id = e->active_matches[last];
        e->active_matches[pos] = moved_id;
        e->matches[moved_id].active_pos = pos;
    }
    if (e->free_match_count == e->free_match_cap) {
        uint32_t cap = e->free_match_cap ? e->free_match_cap * 2 : 16;
        uint32_t *gf = realloc(e->free_matches, (size_t)cap * sizeof(*gf));
        if (!gf) return false;
        e->free_matches = gf;
        e->free_match_cap = cap;
    }
    e->free_matches[e->free_match_count++] = mid;
    return true;
}

/* ---- Generic Key Extraction (Direct / 1-Nested-Carrier / Const) ------------ */

static bool z_key_is_rigid(TcTerms *terms, TcTerm key, uint32_t binders) {
    if (!tc_ground(terms, key)) return false;
    if (!tc_has_binding(terms, key)) return true;
    if (!tc_indices_within(terms, key, binders)) return false;
    uint8_t flags = terms->node[key].binder_flags;
    return (flags & TC_INFO_KNOWN) != 0 &&
           !(flags & (TC_INFO_HAS_APPLICATION | TC_INFO_HAS_BUILDER));
}

typedef struct {
    TcTerm local[8];
    TcTerm *heap;
    uint32_t count, cap;
} ZKeyList;

static void z_key_list_free(ZKeyList *kl) {
    free(kl->heap);
    kl->heap = NULL;
    kl->count = kl->cap = 0;
}

static inline const TcTerm *z_key_list_data(const ZKeyList *kl) {
    return kl->heap ? kl->heap : kl->local;
}

static bool z_key_list_add_unique(ZKeyList *kl, TcTerm k) {
    const TcTerm *data = z_key_list_data(kl);
    for (uint32_t i = 0; i < kl->count; ++i)
        if (data[i] == k) return true;
    if (!kl->heap && kl->count < 8) {
        kl->local[kl->count++] = k;
        return true;
    }
    if (!kl->heap) {
        kl->cap = 16;
        kl->heap = malloc((size_t)kl->cap * sizeof(*kl->heap));
        if (!kl->heap) return false;
        memcpy(kl->heap, kl->local, 8 * sizeof(*kl->heap));
    } else if (kl->count == kl->cap) {
        uint32_t cap = kl->cap * 2;
        TcTerm *grown = realloc(kl->heap, (size_t)cap * sizeof(*grown));
        if (!grown) return false;
        kl->heap = grown;
        kl->cap = cap;
    }
    kl->heap[kl->count++] = k;
    return true;
}

static bool z_follow_rigid_path(const TcTerms *terms, TcTerm start,
                                const TcTerm *heads, const uint32_t *arities,
                                const uint16_t *path, uint8_t len, TcTerm *out) {
    TcTerm cur = start;
    for (uint8_t d = 0; d < len; ++d) {
        if (tc_kind(terms, cur) != TC_EXPRESSION || tc_binder_tag(terms, cur) != TC_SYNTAX)
            return false;
        uint32_t n = tc_length(terms, cur);
        if (n != arities[d] || tc_item(terms, cur, 0) != heads[d] || path[d] >= n)
            return false;
        cur = tc_item(terms, cur, path[d]);
    }
    *out = cur;
    return true;
}

static bool z_extract_keys(TcZipperRun *run, const TcKeyExtractor *ext, TcTerm member,
                           uint32_t binders, ZKeyList *out, bool *non_rigid) {
    const TcTerms *terms = run->terms;
    if (ext->mode == TC_KEY_CONST) {
        if (ext->outer_head == 0) return z_key_list_add_unique(out, 0);
        if (ext->outer_arity == 0) {
            return member == ext->outer_head ? z_key_list_add_unique(out, 0) : true;
        }
        if (tc_kind(terms, member) != TC_EXPRESSION || tc_length(terms, member) == 0 ||
            tc_binder_tag(terms, member) != TC_SYNTAX)
            return true;
        if (tc_item(terms, member, 0) != ext->outer_head) return true;
        if (ext->outer_arity != UINT32_MAX && tc_length(terms, member) != ext->outer_arity)
            return true;
        return z_key_list_add_unique(out, 0);
    }
    if (ext->mode == TC_KEY_DIRECT) {
        TcTerm key = 0;
        if (!z_follow_rigid_path(terms, member, ext->outer_heads, ext->outer_arities,
                                 ext->outer_path, ext->outer_len, &key))
            return true;
        if (!z_key_is_rigid(run->terms, key, binders)) { *non_rigid = true; return true; }
        return z_key_list_add_unique(out, key);
    }
    /* TC_KEY_NESTED_CARRIER */
    TcTerm inner_term = member;
    if (ext->outer_len > 0) {
        if (!z_follow_rigid_path(terms, member, ext->outer_heads, ext->outer_arities,
                                 ext->outer_path, ext->outer_len, &inner_term))
            return true;
    }
    const TcCollectionLaw *ilaw = &run->program.collection[ext->inner_law_idx];
    uint32_t in_count = 0;
    bool in_is_c = false;
    z_carrier_members(terms, inner_term, ilaw, &in_count, &in_is_c);
    for (uint32_t j = 0; j < in_count; ++j) {
        TcTerm im = z_carrier_at(terms, inner_term, in_is_c, j);
        TcTerm key = 0;
        if (!z_follow_rigid_path(terms, im, ext->inner_heads, ext->inner_arities,
                                 ext->inner_path, ext->inner_len, &key))
            continue;
        if (!z_key_is_rigid(run->terms, key, binders)) { *non_rigid = true; return true; }
        if (!z_key_list_add_unique(out, key)) return false;
    }
    return true;
}

/* ---- Mini-Rule Builder & Tuple Firing -------------------------------------- */

static bool z_ensure_tuple_head(TcZipperRun *run) {
    if (run->tuple_head) return true;
    run->tuple_head = tc_symbol(run->terms, "@zipper_join", 12);
    return run->tuple_head != 0;
}

static bool z_ensure_binder_var(TcZipperRun *run, uint32_t level) {
    if (level >= Z_MAX_SCOPE_BINDERS) return false;
    while (run->binder_var_count <= level) {
        TcTerm v = tc_private_name(run->terms);
        if (!v) return false;
        run->binder_vars[run->binder_var_count++] = v;
    }
    return true;
}

static TcTerm z_open_under_binders_spelled(TcZipperRun *run, TcTerm term_db, uint32_t b,
                                           TcSpelling *io_sp, uint64_t *remaining,
                                           TcDecision *status) {
    *status = TC_DECIDED_ADMITTED;
    if (!b || !tc_has_binding(run->terms, term_db)) return term_db;
    if (!run->binder) run->binder = tc_binder_new(run->terms);
    if (!run->binder) { *status = TC_DECIDED_NO_MEMORY; return 0; }
    TcTerm opened = tc_binder_instantiate(run->binder, term_db, run->binder_vars, b);
    if (!opened) { *status = TC_DECIDED_NO_MEMORY; return 0; }
    if (io_sp && *io_sp) tc_remember_spelling(run->terms, opened, *io_sp);
    if (run->program.collections > 0 || run->program.cancellation.outer) {
        TcTerm norm = 0;
        *status = tc_normalize_presented(run->terms, opened, false, &run->program,
                                         &norm, io_sp, remaining);
        if (*status != TC_DECIDED_ADMITTED) return 0;
        if (io_sp && *io_sp) tc_remember_spelling(run->terms, norm, *io_sp);
        return norm;
    }
    return opened;
}

static TcTerm z_open_under_binders(TcZipperRun *run, TcTerm term_db, uint32_t b,
                                   uint64_t *remaining, TcDecision *status) {
    return z_open_under_binders_spelled(run, term_db, b, NULL, remaining, status);
}

static TcTerm z_capture_under_binders_spelled(TcZipperRun *run, TcTerm term_open, uint32_t b,
                                              TcSpelling *io_sp, uint64_t *remaining,
                                              TcDecision *status) {
    *status = TC_DECIDED_ADMITTED;
    if (!b) return term_open;
    TcTerm cap = tc_binder_capture(run->terms, run->binder_vars, b, term_open);
    if (!cap) { *status = TC_DECIDED_NO_MEMORY; return 0; }
    for (uint32_t i = 0; i < b; ++i) cap = tc_item(run->terms, cap, 1);
    if (run->program.collections > 0 || run->program.cancellation.outer) {
        TcTerm norm = 0;
        *status = tc_normalize_presented(run->terms, cap, false, &run->program,
                                         &norm, io_sp, remaining);
        if (*status != TC_DECIDED_ADMITTED) return 0;
        return norm;
    }
    return cap;
}

static TcTerm z_capture_under_binders(TcZipperRun *run, TcTerm term_open, uint32_t b,
                                      uint64_t *remaining, TcDecision *status) {
    return z_capture_under_binders_spelled(run, term_open, b, NULL, remaining, status);
}

static bool z_ensure_rule_mini(TcZipperRun *run, const TcCarrierRulePlan *rp,
                               const TcCollectionLaw *law, ZRuleMini *out) {
    ZRuleMini *slot = &run->rule_mini[rp->rule];
    if (slot->built && (!run->terms->spelling || !rp->passes_rest || slot->empty_rhs || slot->products_built)) {
        *out = *slot;
        return true;
    }
    if (!z_ensure_tuple_head(run)) return false;
    const TcStoredRule *stored = &run->program.rule[rp->rule];
    TcTerm pat = run->program.term[stored->terms];
    TcTerm rhs = run->program.term[stored->terms + 1];
    TcTerm mini_lhs = slot->built ? slot->mini_lhs : 0;
    if (!mini_lhs) {
        TcTerm lhs_args[1 + TC_JOIN_MAX_SLOTS];
        lhs_args[0] = run->tuple_head;
        for (uint32_t i = 0; i < rp->arity; ++i)
            lhs_args[1 + i] = tc_item(run->terms, pat, 1 + i);
        mini_lhs = tc_expression(run->terms, lhs_args, 1 + rp->arity);
        if (!mini_lhs) return false;
    }
    TcTerm mini_rhs = rhs;
    bool empty_rhs = false;
    uint32_t rest_rhs_pos = 1;
    TcSpelling mini_products = 0;
    bool products_built = false;
    if (rp->passes_rest) {
        uint32_t rn = tc_length(run->terms, rhs);
        TcTerm local[16];
        TcTerm *rargs = rn <= 16 ? local : malloc((size_t)rn * sizeof(*rargs));
        if (!rargs) return false;
        rargs[0] = law->head;
        uint32_t out_r = 1;
        TcSpelling rhs_prod = run->terms->spelling
            ? tc_spell_get(run->terms, stored->products, 0, 0, tc_spelling(run->terms, rhs))
            : 0;
        TcSpelling sp_local[16];
        TcSpelling *msp = NULL;
        if (rhs_prod) {
            msp = rn <= 16 ? sp_local : malloc((size_t)rn * sizeof(*msp));
            if (!msp) { if (rargs != local) free(rargs); return false; }
            msp[0] = tc_spell_child(run->terms, rhs_prod, 0);
        }
        bool found_rest = false;
        for (uint32_t i = 1; i < rn; ++i) {
            TcTerm c = tc_item(run->terms, rhs, i);
            if (!found_rest && tc_collection_rest_term(run->terms, c) &&
                tc_item(run->terms, c, 1) == rp->rest_local) {
                rest_rhs_pos = out_r;
                found_rest = true;
                continue;
            }
            if (msp) msp[out_r] = tc_spell_child(run->terms, rhs_prod, i);
            rargs[out_r++] = c;
        }
        if (!found_rest) rest_rhs_pos = out_r;
        if (out_r == 1) {
            empty_rhs = true;
            mini_rhs = law->unit ? law->unit : tc_expression(run->terms, rargs, 1);
        } else {
            mini_rhs = tc_expression(run->terms, rargs, out_r);
            if (mini_rhs && msp) {
                TcSpelling mr_sp = tc_spell_like(run->terms, mini_rhs, rhs_prod, msp, out_r);
                if (mr_sp) mini_products = tc_spell_cons(run->terms, 0, 0, mr_sp);
            }
        }
        products_built = run->terms->spelling != NULL;
        if (msp && msp != sp_local) free(msp);
        if (rargs != local) free(rargs);
        if (!mini_rhs || run->terms->failed) return false;
    }
    *slot = (ZRuleMini){.mini_lhs = mini_lhs, .mini_rhs = mini_rhs,
                        .mini_products = mini_products, .rest_rhs_pos = rest_rhs_pos,
                        .built = true, .products_built = products_built, .empty_rhs = empty_rhs};
    *out = *slot;
    return true;
}

static TcDecision z_fire_join_tuple(TcZipperRun *run, ZBagCacheEntry *entry,
                                    const TcCarrierPlan *cp, uint32_t plan_idx,
                                    const TcTerm *tuple, uint64_t *remaining) {
    if (!*remaining) return TC_DECIDED_INTERRUPTED;
    const TcCarrierRulePlan *rp = &cp->rules[plan_idx];
    const TcCollectionLaw *law = &run->program.collection[cp->law_idx];
    const TcStoredRule *stored = &run->program.rule[rp->rule];
    TcOpenScope open_sc = {run->open_scope, run->open_scope_count};
    TcTerm place_sort = entry->sort;
    if (stored->sort) {
        if (!place_sort) {
            TcDecision ost = TC_DECIDED_ADMITTED;
            TcTerm bag_open = z_open_under_binders(run, entry->bag_term, run->scope_depth, remaining, &ost);
            if (ost != TC_DECIDED_ADMITTED) return ost;
            place_sort = tc_formation_sort(run->terms, &run->program, bag_open,
                                           open_sc.name, open_sc.count, remaining);
        }
        if (place_sort && stored->sort != place_sort) return TC_DECIDED_DECLINED;
    }
    uint8_t k = (uint8_t)rp->arity;
    bool already = false;
    if (!z_tuple_seen_insert(entry, plan_idx, tuple, k, &already)) return TC_DECIDED_NO_MEMORY;
    if (already) return TC_DECIDED_DECLINED;
    ZRuleMini mini = {0};
    if (!z_ensure_rule_mini(run, rp, law, &mini)) return TC_DECIDED_NO_MEMORY;
    TcTerm subj_args[1 + TC_JOIN_MAX_SLOTS];
    subj_args[0] = run->tuple_head;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint8_t i = 0; i < k; ++i) {
        subj_args[1 + i] = z_open_under_binders(run, tuple[i], run->scope_depth, remaining, &status);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    TcTerm subj_tuple = tc_expression(run->terms, subj_args, 1u + k);
    if (!subj_tuple) return TC_DECIDED_NO_MEMORY;
    TcTerm rule_terms[2] = {mini.mini_lhs, mini.mini_rhs};
    TcStoredRule mini_rule = *stored;
    mini_rule.terms = 0;
    mini_rule.same = 0;
    mini_rule.products = rp->passes_rest ? mini.mini_products : stored->products;
    ProgramView view_prog = run->program;
    view_prog.rule = &mini_rule;
    view_prog.rules = 1;
    view_prog.index = NULL;
    view_prog.term = rule_terms;
    view_prog.terms = 2;
    TcCollectionSearch search = {0};
    bool did_one = false;
    TcDecision overall = TC_DECIDED_DECLINED;
    for (;;) {
        TcTerm matched_view = 0;
        if (!rp->has_nested_collection_in_lhs) {
            if (did_one) break;
            did_one = true;
            matched_view = subj_tuple;
        } else {
            status = tc_collection_next(run->terms, &search, mini.mini_lhs, subj_tuple,
                                        &run->program, open_sc.name, open_sc.count,
                                        &matched_view, remaining);
            if (status == TC_DECIDED_DECLINED) break;
            if (status != TC_DECIDED_ADMITTED) { overall = status; break; }
            if (search.needs_formation) {
                run->step_fallback = true;
                overall = TC_DECIDED_DECLINED;
                break;
            }
        }
        PartStore store = {.part = matched_view, .program = &view_prog, .scope = open_sc,
                           .how = &run->how, .locals = stored->locals};
        TcStoreOps ops = {.store = &store, .open = part_open, .next = part_next,
                          .close = part_close, .import = part_import, .commit = part_commit};
        uint64_t fcount = 0;
        status = tc_find_firings_in_view(run->terms, &view_prog, 0, &run->how, &ops, false,
                                         &fcount, remaining, NULL);
        if (status == TC_DECIDED_INTERRUPTED) {
            if (!*remaining) { overall = TC_DECIDED_INTERRUPTED; break; }
            run->step_fallback = true;
            break;
        }
        if (status == TC_DECIDED_NO_MEMORY || status == TC_DECIDED_HOST_ERROR ||
            status == TC_DECIDED_INVALIDATED || run->terms->failed) {
            overall = TC_DECIDED_NO_MEMORY;
            break;
        }
        if (status != TC_DECIDED_ADMITTED || fcount == 0) continue;
        if (stored->sort && !place_sort) {
            run->step_fallback = true;
            overall = TC_DECIDED_DECLINED;
            break;
        }
        TcTerm raw_made = store.replacement;
        if (!tc_ground(run->terms, raw_made)) {
            run->step_fallback = true;
            break;
        }
        TcTerm norm_made = 0;
        status = tc_normalize_value(run->terms, raw_made, true, &run->program, &norm_made, remaining);
        if (status == TC_DECIDED_DECLINED) continue;
        if (status != TC_DECIDED_ADMITTED) { overall = status; break; }
        TcTerm t_sort = stored->target_sort ? stored->target_sort : stored->sort;
        if (t_sort && !(rp->passes_rest && mini.empty_rhs && !law->unit)) {
            if (rp->passes_rest) {
                TcDecision ost = TC_DECIDED_ADMITTED;
                TcTerm bag_open = z_open_under_binders(run, entry->bag_term, run->scope_depth,
                                                       remaining, &ost);
                if (ost != TC_DECIDED_ADMITTED) { overall = ost; break; }
                TcTerm head_sort = tc_formation_sort(run->terms, &run->program, bag_open,
                                                     open_sc.name, open_sc.count, remaining);
                if (head_sort != t_sort) {
                    run->step_fallback = true;
                    overall = TC_DECIDED_DECLINED;
                    break;
                }
            }
            status = tc_formed_in(run->terms, &run->program, norm_made, t_sort, open_sc, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status == TC_DECIDED_INTERRUPTED) {
                if (!*remaining) { overall = TC_DECIDED_INTERRUPTED; break; }
                run->step_fallback = true;
                break;
            }
            if (status != TC_DECIDED_ADMITTED) { overall = status; break; }
        }
        TcTerm norm_db = z_capture_under_binders(run, norm_made, run->scope_depth, remaining, &status);
        if (status != TC_DECIDED_ADMITTED) { overall = status; break; }
        TcTerm *mbuf = NULL;
        uint32_t nm = 0;
        if (rp->passes_rest && mini.empty_rhs) {
            nm = 0;
        } else if (rp->passes_rest) {
            /* Unwrap synthetic outer law->head directly (handles both flattening and non-flattening!). */
            if (law->unit && norm_db == law->unit) {
                nm = 0;
            } else if (tc_kind(run->terms, norm_db) == TC_EXPRESSION &&
                       tc_length(run->terms, norm_db) >= 1 &&
                       tc_item(run->terms, norm_db, 0) == law->head) {
                nm = tc_length(run->terms, norm_db) - 1;
                if (nm > 0) {
                    mbuf = malloc((size_t)nm * sizeof(*mbuf));
                    if (!mbuf) { overall = TC_DECIDED_NO_MEMORY; break; }
                    for (uint32_t j = 0; j < nm; ++j)
                        mbuf[j] = tc_item(run->terms, norm_db, 1 + j);
                }
            } else {
                mbuf = malloc(sizeof(*mbuf));
                if (!mbuf) { overall = TC_DECIDED_NO_MEMORY; break; }
                mbuf[0] = norm_db;
                nm = 1;
            }
        } else if (!z_open_terms_to_buf(run->terms, law, &norm_db, 1, true, &mbuf, &nm)) {
            overall = TC_DECIDED_NO_MEMORY;
            break;
        }
        if (law->kind == TC_BAG) {
            ZCachedJoinMatch jm = {.plan_idx = plan_idx, .rule = rp->rule,
                                   .is_cut = !rp->passes_rest, .k = k, .nt = k, .nm = nm,
                                   .raw_rhs_term = norm_db, .retain_mask = 0};
            memcpy(jm.tuple, tuple, (size_t)k * sizeof(*tuple));
            memcpy(jm.taken, tuple, (size_t)k * sizeof(*tuple));
            if (k > 1 && !tc_sort_terms(run->terms, jm.taken, k)) {
                free(mbuf);
                overall = TC_DECIDED_NO_MEMORY;
                break;
            }
            if (!z_bag_add_match(entry, &jm, mbuf)) {
                free(mbuf);
                overall = TC_DECIDED_NO_MEMORY;
                break;
            }
            overall = TC_DECIDED_ADMITTED;
        } else {
            /* TC_SET: unique sorted elements U of tuple; emit all 2^|U| retention masks. */
            TcTerm uniq[TC_JOIN_MAX_SLOTS];
            memcpy(uniq, tuple, (size_t)k * sizeof(*tuple));
            if (k > 1 && !tc_sort_terms(run->terms, uniq, k)) {
                free(mbuf);
                overall = TC_DECIDED_NO_MEMORY;
                break;
            }
            uint32_t nu = 0;
            for (uint8_t i = 0; i < k; ++i)
                if (!nu || uniq[nu - 1] != uniq[i]) uniq[nu++] = uniq[i];
            if (!rp->passes_rest && nu == 1 && entry->total_members > 1) {
                free(mbuf);
                continue;
            }
            uint32_t masks = UINT32_C(1) << nu;
            for (uint32_t rmask = 0; rmask < masks; ++rmask) {
                ZCachedJoinMatch jm = {.plan_idx = plan_idx, .rule = rp->rule,
                                       .is_cut = !rp->passes_rest, .k = k, .nm = nm,
                                       .raw_rhs_term = norm_db, .retain_mask = rmask};
                memcpy(jm.tuple, tuple, (size_t)k * sizeof(*tuple));
                uint32_t nt_sub = 0;
                for (uint32_t ui = 0; ui < nu; ++ui)
                    if (!(rmask & (UINT32_C(1) << ui))) jm.taken[nt_sub++] = uniq[ui];
                jm.nt = nt_sub;
                if (!z_bag_add_match(entry, &jm, mbuf)) {
                    free(mbuf);
                    overall = TC_DECIDED_NO_MEMORY;
                    goto done;
                }
            }
            overall = TC_DECIDED_ADMITTED;
        }
        free(mbuf);
    }
done:
    tc_collection_search_free(&search);
    return overall;
}

static TcDecision z_probe_join_slots(TcZipperRun *run, ZBagCacheEntry *entry,
                                     const TcCarrierPlan *cp, uint32_t plan_idx,
                                     uint32_t fixed_slot, TcTerm fixed_mem, uint32_t fixed_old_cnt,
                                     TcTerm shared_key, uint32_t cur_slot, TcTerm *cur_tuple,
                                     uint64_t *remaining) {
    const TcCarrierRulePlan *rp = &cp->rules[plan_idx];
    if (cur_slot == rp->arity) {
        if (fixed_slot != UINT32_MAX) {
            uint32_t copies = 0;
            for (uint32_t i = 0; i < rp->arity; ++i)
                if (cur_tuple[i] == fixed_mem) ++copies;
            if (cp->kind == TC_BAG && copies <= fixed_old_cnt) return TC_DECIDED_DECLINED;
        }
        return z_fire_join_tuple(run, entry, cp, plan_idx, cur_tuple, remaining);
    }
    if (cur_slot == fixed_slot) {
        cur_tuple[cur_slot] = fixed_mem;
        if (cp->kind == TC_BAG) {
            uint32_t used = 0;
            for (uint32_t i = 0; i <= cur_slot; ++i)
                if (cur_tuple[i] == fixed_mem) ++used;
            if (used > z_bag_member_count(entry, fixed_mem)) return TC_DECIDED_DECLINED;
        }
        return z_probe_join_slots(run, entry, cp, plan_idx, fixed_slot, fixed_mem,
                                  fixed_old_cnt, shared_key, cur_slot + 1, cur_tuple, remaining);
    }
    TcTerm lookup_key = rp->slot[cur_slot].mode == TC_KEY_CONST ? 0 : shared_key;
    ZKeyBucket *b = z_bucket_find(entry, plan_idx, cur_slot, lookup_key, false);
    if (!b || !b->count) return TC_DECIDED_DECLINED;
    /* Snapshot bucket members on stack/heap so any bucket table growth can never invalidate pointers. */
    TcTerm local_items[16];
    uint32_t n = b->count;
    TcTerm *snap = n <= 16 ? local_items : malloc((size_t)n * sizeof(*snap));
    if (!snap) return TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 0; i < n; ++i) snap[i] = b->items[i].member;
    TcDecision overall = TC_DECIDED_DECLINED;
    for (uint32_t i = 0; i < n; ++i) {
        if (!*remaining) { overall = TC_DECIDED_INTERRUPTED; break; }
        TcTerm cand = snap[i];
        if (fixed_slot != UINT32_MAX && fixed_old_cnt == 0 && cur_slot < fixed_slot && cand == fixed_mem)
            continue;
        if (cp->kind == TC_BAG) {
            uint32_t used = 1;
            for (uint32_t j = 0; j < cur_slot; ++j)
                if (cur_tuple[j] == cand) ++used;
            if (used > z_bag_member_count(entry, cand)) continue;
        }
        cur_tuple[cur_slot] = cand;
        TcDecision st = z_probe_join_slots(run, entry, cp, plan_idx, fixed_slot, fixed_mem,
                                           fixed_old_cnt, shared_key, cur_slot + 1, cur_tuple, remaining);
        if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) { overall = st; break; }
        if (run->step_fallback) break;
        if (st == TC_DECIDED_ADMITTED) overall = TC_DECIDED_ADMITTED;
    }
    if (snap != local_items) free(snap);
    return overall;
}

static TcDecision z_bag_index_member_buckets(TcZipperRun *run, ZBagCacheEntry *entry,
                                             const TcCarrierPlan *cp, TcTerm m, uint32_t new_count) {
    for (size_t pi = 0; pi < cp->rule_count; ++pi) {
        const TcCarrierRulePlan *rp = &cp->rules[pi];
        if (rp->kind == TC_PLAN_GENERAL) continue;
        for (uint32_t si = 0; si < rp->arity; ++si) {
            ZKeyList kl = {0};
            bool non_rigid = false;
            if (!z_extract_keys(run, &rp->slot[si], m, run->scope_depth, &kl, &non_rigid)) {
                z_key_list_free(&kl);
                return TC_DECIDED_NO_MEMORY;
            }
            if (non_rigid) {
                z_key_list_free(&kl);
                run->step_fallback = true;
                return TC_DECIDED_DECLINED;
            }
            const TcTerm *keys = z_key_list_data(&kl);
            for (uint32_t ki = 0; ki < kl.count; ++ki) {
                ZKeyBucket *b = z_bucket_find(entry, (uint32_t)pi, si, keys[ki], new_count > 0);
                if (!b && new_count > 0) { z_key_list_free(&kl); return TC_DECIDED_NO_MEMORY; }
                if (b && !z_bucket_set_member(b, m, new_count)) {
                    z_key_list_free(&kl);
                    return TC_DECIDED_NO_MEMORY;
                }
            }
            z_key_list_free(&kl);
        }
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision z_bag_probe_member(TcZipperRun *run, ZBagCacheEntry *entry,
                                     const TcCarrierPlan *cp, TcTerm m, uint32_t old_count,
                                     uint64_t *remaining) {
    for (size_t pi = 0; pi < cp->rule_count; ++pi) {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        const TcCarrierRulePlan *rp = &cp->rules[pi];
        if (rp->kind == TC_PLAN_GENERAL) continue;
        if (rp->kind == TC_PLAN_SINGLE) {
            if (old_count > 0) continue;
            ZKeyList kl = {0};
            bool non_rigid = false;
            if (!z_extract_keys(run, &rp->slot[0], m, run->scope_depth, &kl, &non_rigid)) {
                z_key_list_free(&kl);
                return TC_DECIDED_NO_MEMORY;
            }
            bool matches_slot = kl.count > 0;
            z_key_list_free(&kl);
            if (non_rigid) { run->step_fallback = true; return TC_DECIDED_DECLINED; }
            if (!matches_slot) continue;
            TcTerm one[1] = {m};
            TcDecision st = z_fire_join_tuple(run, entry, cp, (uint32_t)pi, one, remaining);
            if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) return st;
            if (run->step_fallback) return TC_DECIDED_DECLINED;
            continue;
        }
        /* TC_PLAN_JOIN */
        for (uint32_t si = 0; si < rp->arity; ++si) {
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            ZKeyList kl = {0};
            bool non_rigid = false;
            if (!z_extract_keys(run, &rp->slot[si], m, run->scope_depth, &kl, &non_rigid)) {
                z_key_list_free(&kl);
                return TC_DECIDED_NO_MEMORY;
            }
            if (non_rigid) { z_key_list_free(&kl); run->step_fallback = true; return TC_DECIDED_DECLINED; }
            const TcTerm *keys = z_key_list_data(&kl);
            for (uint32_t ki = 0; ki < kl.count; ++ki) {
                if (!*remaining) { z_key_list_free(&kl); return TC_DECIDED_INTERRUPTED; }
                TcTerm cur_tuple[TC_JOIN_MAX_SLOTS];
                TcTerm skey = keys[ki];
                if (rp->slot[si].mode == TC_KEY_CONST && rp->has_shared_key) {
                    uint32_t key_slot = 0;
                    while (key_slot < rp->arity && rp->slot[key_slot].mode == TC_KEY_CONST) ++key_slot;
                    if (key_slot < rp->arity) {
                        for (size_t bi = 0; bi < entry->bucket_cap; ++bi) {
                            if (!entry->buckets[bi].occupied || entry->buckets[bi].plan_idx != (uint32_t)pi ||
                                entry->buckets[bi].slot != key_slot || !entry->buckets[bi].count)
                                continue;
                            if (!*remaining) { z_key_list_free(&kl); return TC_DECIDED_INTERRUPTED; }
                            TcTerm bkey = entry->buckets[bi].key;
                            TcDecision st = z_probe_join_slots(run, entry, cp, (uint32_t)pi, si, m,
                                                               old_count, bkey, 0, cur_tuple, remaining);
                            if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) {
                                z_key_list_free(&kl);
                                return st;
                            }
                            if (run->step_fallback) { z_key_list_free(&kl); return TC_DECIDED_DECLINED; }
                        }
                    }
                } else {
                    TcDecision st = z_probe_join_slots(run, entry, cp, (uint32_t)pi, si, m,
                                                       old_count, skey, 0, cur_tuple, remaining);
                    if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) {
                        z_key_list_free(&kl);
                        return st;
                    }
                    if (run->step_fallback) { z_key_list_free(&kl); return TC_DECIDED_DECLINED; }
                }
            }
            z_key_list_free(&kl);
        }
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision z_bag_build_cold(TcZipperRun *run, const TcCarrierPlan *cp, TcTerm bag_term,
                                   TcTerm sort, uint64_t *remaining, ZBagCacheEntry **out_entry) {
    if (!*remaining) return TC_DECIDED_INTERRUPTED;
    ZBagCacheEntry *e = calloc(1, sizeof(*e));
    if (!e) return TC_DECIDED_NO_MEMORY;
    e->bag_term = bag_term;
    e->sort = sort;
    e->law_idx = cp->law_idx;
    e->scope_hash = run->scope_hash;
    e->scope_len = run->scope_depth;
    if (run->scope_depth)
        memcpy(e->scope_sorts, run->scope_sorts, (size_t)run->scope_depth * sizeof(*e->scope_sorts));
    const TcCollectionLaw *law = &run->program.collection[cp->law_idx];
    uint32_t n = 0;
    bool is_c = false;
    z_carrier_members(run->terms, bag_term, law, &n, &is_c);
    e->total_members = n;
    for (uint32_t i = 0; i < n; ++i) {
        if (!*remaining) { z_bag_entry_free(e); return TC_DECIDED_INTERRUPTED; }
        --*remaining;
        TcTerm m = z_carrier_at(run->terms, bag_term, is_c, i);
        ZBagMemberSlot *ms = z_bag_member_find(e, m, true);
        if (!ms) { z_bag_entry_free(e); return TC_DECIDED_NO_MEMORY; }
        ++ms->count;
    }
    for (size_t i = 0; i < e->mem_cap; ++i) {
        if (!e->mem_slots[i].occupied || !e->mem_slots[i].count) continue;
        if (!*remaining) { z_bag_entry_free(e); return TC_DECIDED_INTERRUPTED; }
        TcDecision st = z_bag_index_member_buckets(run, e, cp, e->mem_slots[i].member, e->mem_slots[i].count);
        if (st != TC_DECIDED_ADMITTED) { z_bag_entry_free(e); return st; }
    }
    /* Probe all TC_PLAN_SINGLE and TC_PLAN_JOIN rules once on initial build. */
    for (size_t pi = 0; pi < cp->rule_count; ++pi) {
        if (!*remaining) { z_bag_entry_free(e); return TC_DECIDED_INTERRUPTED; }
        const TcCarrierRulePlan *rp = &cp->rules[pi];
        if (rp->kind == TC_PLAN_GENERAL) continue;
        if (rp->kind == TC_PLAN_SINGLE) {
            ZKeyBucket *b = z_bucket_find(e, (uint32_t)pi, 0, 0, false);
            if (!b || !b->count) continue;
            TcTerm local_snap[16];
            uint32_t bn = b->count;
            TcTerm *snap = bn <= 16 ? local_snap : malloc((size_t)bn * sizeof(*snap));
            if (!snap) { z_bag_entry_free(e); return TC_DECIDED_NO_MEMORY; }
            for (uint32_t j = 0; j < bn; ++j) snap[j] = b->items[j].member;
            for (uint32_t j = 0; j < bn; ++j) {
                if (!*remaining) {
                    if (snap != local_snap) free(snap);
                    z_bag_entry_free(e);
                    return TC_DECIDED_INTERRUPTED;
                }
                TcTerm one[1] = {snap[j]};
                TcDecision st = z_fire_join_tuple(run, e, cp, (uint32_t)pi, one, remaining);
                if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) {
                    if (snap != local_snap) free(snap);
                    z_bag_entry_free(e);
                    return st;
                }
                if (run->step_fallback) {
                    if (snap != local_snap) free(snap);
                    z_bag_entry_free(e);
                    return TC_DECIDED_DECLINED;
                }
            }
            if (snap != local_snap) free(snap);
            continue;
        }
        /* TC_PLAN_JOIN: iterate distinct keys of the primary keyed slot (or slot 0 if const). */
        uint32_t key_slot = 0;
        if (rp->has_shared_key) {
            while (key_slot < rp->arity && rp->slot[key_slot].mode == TC_KEY_CONST) ++key_slot;
            if (key_slot >= rp->arity) key_slot = 0;
        }
        for (size_t bi = 0; bi < e->bucket_cap; ++bi) {
            if (!e->buckets[bi].occupied || e->buckets[bi].plan_idx != (uint32_t)pi ||
                e->buckets[bi].slot != key_slot || !e->buckets[bi].count)
                continue;
            if (!*remaining) { z_bag_entry_free(e); return TC_DECIDED_INTERRUPTED; }
            TcTerm bkey = e->buckets[bi].key;
            TcTerm cur_tuple[TC_JOIN_MAX_SLOTS];
            TcDecision st = z_probe_join_slots(run, e, cp, (uint32_t)pi, UINT32_MAX, 0, 0,
                                               bkey, 0, cur_tuple, remaining);
            if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_INTERRUPTED) {
                z_bag_entry_free(e);
                return st;
            }
            if (run->step_fallback) { z_bag_entry_free(e); return TC_DECIDED_DECLINED; }
        }
    }
    z_tuple_seen_clear(e);
    if (!z_bag_cache_put(run, e)) { z_bag_entry_free(e); return TC_DECIDED_NO_MEMORY; }
    *out_entry = e;
    return TC_DECIDED_ADMITTED;
}

/* Incremental parent-to-child update (ZipperBagMatches.lean):
 * Drop invalidated matches on T_eff, zero new probes when M_eff == empty! */
static TcDecision z_bag_apply_incremental(TcZipperRun *run, ZBagCacheEntry *e,
                                          const TcCarrierPlan *cp, TcTerm bag_next,
                                          const TcTerm *taken, uint32_t nt,
                                          const TcTerm *made, uint32_t nm,
                                          uint64_t *remaining) {
    /* Cancel common elements between sorted taken and sorted made. */
    TcTerm t_local[16], m_local[16];
    TcTerm *t_eff = nt <= 16 ? t_local : malloc((size_t)(nt ? nt : 1) * sizeof(*t_eff));
    TcTerm *m_eff = nm <= 16 ? m_local : malloc((size_t)(nm ? nm : 1) * sizeof(*m_eff));
    if (!t_eff || !m_eff) {
        if (t_eff != t_local) free(t_eff);
        if (m_eff != m_local) free(m_eff);
        return TC_DECIDED_NO_MEMORY;
    }
    uint32_t nte = 0, nme = 0;
    if (cp->kind == TC_SET) {
        /* Set idempotence: T_eff = {x in T | x in S and x not in M}; M_eff = {x in M | x not in S \ T_eff}. */
        uint32_t it = 0, im = 0;
        while (it < nt) {
            TcTerm x = taken[it++];
            while (it < nt && taken[it] == x) ++it;
            while (im < nm && tc_term_order(run->terms, made[im], x) < 0) ++im;
            bool in_m = (im < nm && made[im] == x);
            if (!in_m && z_bag_member_count(e, x) > 0) t_eff[nte++] = x;
        }
        im = 0;
        while (im < nm) {
            TcTerm x = made[im++];
            while (im < nm && made[im] == x) ++im;
            if (z_bag_member_count(e, x) == 0) m_eff[nme++] = x;
        }
    } else {
        uint32_t it = 0, im = 0;
        while (it < nt && im < nm) {
            int c = tc_term_order(run->terms, taken[it], made[im]);
            if (c == 0) { ++it; ++im; }
            else if (c < 0) t_eff[nte++] = taken[it++];
            else m_eff[nme++] = made[im++];
        }
        while (it < nt) t_eff[nte++] = taken[it++];
        while (im < nm) m_eff[nme++] = made[im++];
    }
    /* Drop phase: O(|T_eff| + invalidated matches), checking generation & bag multiplicity. */
    uint32_t ti = 0;
    while (ti < nte) {
        if (!*remaining) {
            if (t_eff != t_local) free(t_eff);
            if (m_eff != m_local) free(m_eff);
            return TC_DECIDED_INTERRUPTED;
        }
        TcTerm x = t_eff[ti];
        uint32_t rem = 0;
        while (ti < nte && t_eff[ti] == x) { ++ti; ++rem; }
        ZBagMemberSlot *ms = z_bag_member_find(e, x, false);
        if (!ms || ms->count < rem) {
            if (t_eff != t_local) free(t_eff);
            if (m_eff != m_local) free(m_eff);
            return TC_DECIDED_DECLINED;
        }
        ms->count -= rem;
        e->total_members -= rem;
        uint32_t new_cnt = ms->count;
        /* Walk ONLY x's inverted list; unlink dead/gen-mismatched/stale nodes into inv_free_head. */
        uint32_t *link = &ms->match_head;
        while (*link) {
            uint32_t nid = *link;
            ZInvNode *nd = &e->inv_nodes[nid - 1];
            uint32_t mid = nd->match_idx;
            if (e->matches[mid].dead || e->matches[mid].gen != nd->gen) {
                *link = nd->next;
                nd->next = e->inv_free_head;
                e->inv_free_head = nid;
                ++e->inv_free_count;
                if (e->inv_stale_count) --e->inv_stale_count;
                continue;
            }
            uint32_t needed = 0;
            for (uint8_t k = 0; k < e->matches[mid].k; ++k)
                if (e->matches[mid].tuple[k] == x) ++needed;
            if (needed == 0) {
                *link = nd->next;
                nd->next = e->inv_free_head;
                e->inv_free_head = nid;
                ++e->inv_free_count;
                continue;
            }
            bool survives = (cp->kind == TC_SET) ? (new_cnt > 0) : (new_cnt >= needed);
            if (!survives) {
                if (!z_bag_kill_match(e, mid)) {
                    if (t_eff != t_local) free(t_eff);
                    if (m_eff != m_local) free(m_eff);
                    return TC_DECIDED_NO_MEMORY;
                }
                *link = nd->next;
                nd->next = e->inv_free_head;
                e->inv_free_head = nid;
                ++e->inv_free_count;
                if (e->inv_stale_count) --e->inv_stale_count;
            } else {
                link = &nd->next;
            }
        }
        if (new_cnt == 0) {
            z_bag_active_mem_remove(e, ms);
            ms->active_checked = false;
        }
        TcDecision st = z_bag_index_member_buckets(run, e, cp, x, new_cnt);
        if (st != TC_DECIDED_ADMITTED) {
            if (t_eff != t_local) free(t_eff);
            if (m_eff != m_local) free(m_eff);
            return st;
        }
    }
    /* Update bag_term before probing so sort lookup sees bag_next. */
    e->bag_term = bag_next;
    /* Probe phase: ZERO new probes when nme == 0! */
    TcDecision status = TC_DECIDED_ADMITTED;
    if (nme > 0) {
        z_tuple_seen_clear(e);
        uint32_t mi = 0;
        while (mi < nme) {
            if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
            TcTerm x = m_eff[mi];
            uint32_t add = 0;
            while (mi < nme && m_eff[mi] == x) { ++mi; ++add; }
            ZBagMemberSlot *ms = z_bag_member_find(e, x, true);
            if (!ms) { status = TC_DECIDED_NO_MEMORY; break; }
            uint32_t old_cnt = ms->count;
            uint32_t new_cnt = cp->kind == TC_SET ? 1u : (old_cnt + add);
            e->total_members += (new_cnt - old_cnt);
            ms->count = new_cnt;
            status = z_bag_index_member_buckets(run, e, cp, x, new_cnt);
            if (status != TC_DECIDED_ADMITTED) break;
            status = z_bag_probe_member(run, e, cp, x, old_cnt, remaining);
            if (status == TC_DECIDED_NO_MEMORY || status == TC_DECIDED_INTERRUPTED || run->step_fallback)
                break;
            status = TC_DECIDED_ADMITTED;
        }
        z_tuple_seen_clear(e);
    }
    if (t_eff != t_local) free(t_eff);
    if (m_eff != m_local) free(m_eff);
    if (status != TC_DECIDED_ADMITTED || run->step_fallback) return status;
    return TC_DECIDED_ADMITTED;
}

/* ---- Subtree Cache --------------------------------------------------------- */

static uint64_t z_sub_hash(TcTerm subterm, TcTerm sort, uint32_t scope_hash, bool opens_body) {
    return z_mix64(((uint64_t)subterm << 32) | sort) ^
           z_mix64(((uint64_t)scope_hash << 1) | (uint64_t)opens_body);
}

static ZSubtreeEntry *z_sub_cache_get(const TcZipperRun *run, TcTerm subterm, TcTerm sort,
                                      uint32_t scope_hash, const TcTerm *scope_sorts,
                                      uint32_t scope_len, bool opens_body) {
    if (!run->sub_table_cap || !run->sub_table_count) return NULL;
    size_t mask = run->sub_table_cap - 1;
    size_t pos = (size_t)z_sub_hash(subterm, sort, scope_hash, opens_body) & mask;
    for (;;) {
        const ZSubtreeEntry *e = &run->sub_table[pos];
        if (!e->occupied) return NULL;
        if (e->subterm == subterm && e->sort == sort && e->opens_body == opens_body &&
            e->scope_hash == scope_hash &&
            z_scope_eq(e->scope_sorts, e->scope_len, scope_sorts, scope_len))
            return &run->sub_table[pos];
        pos = (pos + 1) & mask;
    }
}

static bool z_sub_table_rehash(TcZipperRun *run, size_t new_cap) {
    ZSubtreeEntry *nt = calloc(new_cap, sizeof(*nt));
    if (!nt) return false;
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < run->sub_table_cap; ++i) {
        if (!run->sub_table[i].occupied) continue;
        size_t pos = (size_t)z_sub_hash(run->sub_table[i].subterm, run->sub_table[i].sort,
                                        run->sub_table[i].scope_hash, run->sub_table[i].opens_body) & mask;
        while (nt[pos].occupied) pos = (pos + 1) & mask;
        nt[pos] = run->sub_table[i];
    }
    free(run->sub_table);
    run->sub_table = nt;
    run->sub_table_cap = new_cap;
    return true;
}

static ZSubtreeEntry *z_sub_cache_alloc(TcZipperRun *run, TcTerm subterm, TcTerm sort,
                                        uint32_t scope_hash, const TcTerm *scope_sorts,
                                        uint32_t scope_len, bool opens_body) {
    if (run->sub_table_count >= Z_MAX_SUBTREE_CACHE) z_clear_subtree_cache(run);
    if (!run->sub_table_cap || (run->sub_table_count + 1) * 2 >= run->sub_table_cap) {
        if (!z_sub_table_rehash(run, run->sub_table_cap ? run->sub_table_cap * 2 : 128)) return NULL;
    }
    size_t mask = run->sub_table_cap - 1;
    size_t pos = (size_t)z_sub_hash(subterm, sort, scope_hash, opens_body) & mask;
    for (;;) {
        ZSubtreeEntry *e = &run->sub_table[pos];
        if (!e->occupied) {
            *e = (ZSubtreeEntry){.subterm = subterm, .sort = sort, .scope_hash = scope_hash,
                                 .scope_len = scope_len, .opens_body = opens_body, .occupied = true};
            if (scope_len) memcpy(e->scope_sorts, scope_sorts, (size_t)scope_len * sizeof(*scope_sorts));
            ++run->sub_table_count;
            return e;
        }
        if (e->subterm == subterm && e->sort == sort && e->opens_body == opens_body &&
            e->scope_hash == scope_hash &&
            z_scope_eq(e->scope_sorts, e->scope_len, scope_sorts, scope_len)) {
            free(e->moves);
            z_arena_free(&e->arena);
            e->moves = NULL;
            e->move_count = 0;
            e->has_moves = false;
            e->moves_cached = false;
            return e;
        }
        pos = (pos + 1) & mask;
    }
}

/* ---- Candidate Recording (Streaming Canonical / Collecting Rotating) ------- */

typedef struct {
    bool recording;
    bool overflow;
    bool saw_root_override;
    uint32_t base_depth;
    TcZipperMove *moves;
    uint32_t count, cap;
    ZMoveArena arena;
} ZSubRecorder;

static bool z_sub_record(ZSubRecorder *rec, const ZMoveArena *src_arena,
                         const TcZipperFrame *raw_frames, uint32_t raw_depth,
                         const TcContextSelector *orig_sels, uint32_t orig_depth,
                         const TcLocalEdit *raw_edit, const TcZipperMove *meta) {
    if (!rec || !rec->recording) return true;
    if (orig_depth < rec->base_depth || raw_depth < rec->base_depth) {
        rec->saw_root_override = true;
        return true;
    }
    if (rec->count >= Z_MAX_CACHED_SUB_MOVES) {
        rec->overflow = true;
        return true;
    }
    if (rec->count == rec->cap) {
        uint32_t cap = rec->cap ? rec->cap * 2 : 8;
        TcZipperMove *gm = realloc(rec->moves, (size_t)cap * sizeof(*gm));
        if (!gm) return false;
        rec->moves = gm;
        rec->cap = cap;
    }
    uint32_t rel_f = raw_depth - rec->base_depth;
    uint32_t rel_o = orig_depth - rec->base_depth;
    TcZipperMove rm = *meta;
    rm.depth = rel_f;
    rm.orig_depth = rel_o;
    rm.frame_off = 0;
    rm.orig_path_off = 0;
    if (rel_f && !z_arena_push_frames(&rec->arena, raw_frames + rec->base_depth, rel_f, &rm.frame_off))
        return false;
    if (rel_o && !z_arena_push_sels(&rec->arena, orig_sels + rec->base_depth, rel_o, &rm.orig_path_off))
        return false;
    rm.edit = *raw_edit;
    if (!z_edit_set_tm(&rec->arena, &rm.edit, z_edit_t(src_arena, raw_edit), raw_edit->nt,
                       z_edit_m(src_arena, raw_edit), raw_edit->nm))
        return false;
    rec->moves[rec->count++] = rm;
    return true;
}

static bool z_ensure_dfs_cap(TcZipperRun *run, size_t need) {
    if (need <= run->dfs_cap) return true;
    size_t cap = run->dfs_cap ? run->dfs_cap * 2 : 32;
    while (cap < need) cap *= 2;
    TcZipperFrame *df = realloc(run->dfs_frames, cap * sizeof(*df));
    TcContextSelector *ds = df ? realloc(run->dfs_sels, cap * sizeof(*ds)) : NULL;
    TcZipperFrame *lw = ds ? realloc(run->lift_work, cap * sizeof(*lw)) : NULL;
    if (!df || !ds || !lw) {
        if (df) run->dfs_frames = df;
        if (ds) run->dfs_sels = ds;
        if (lw) run->lift_work = lw;
        return false;
    }
    run->dfs_frames = df;
    run->dfs_sels = ds;
    run->lift_work = lw;
    run->dfs_cap = cap;
    return true;
}

/* Submit a raw un-lifted candidate move: lifts it, filters TC_STORE_SET no-ops,
 * and folds into streaming best_move (canonical) or appends to rot_moves (rotating). */
static TcDecision z_submit_move(TcZipperRun *run, const TcZipperFrame *raw_frames, uint32_t raw_depth,
                                const TcContextSelector *orig_sels, uint32_t orig_depth,
                                const TcLocalEdit *raw_edit, const TcZipperMove *meta,
                                const ZMoveArena *raw_edit_arena, ZSubRecorder *rec,
                                bool *emitted, uint64_t *remaining) {
    if (rec && rec->recording) {
        if (!z_sub_record(rec, raw_edit_arena, raw_frames, raw_depth, orig_sels, orig_depth,
                          raw_edit, meta)) {
            run->step_oom = true;
            return TC_DECIDED_NO_MEMORY;
        }
    }
    if (emitted) *emitted = true;
    bool frames_is_dfs = raw_frames != NULL && raw_frames == run->dfs_frames;
    bool sels_is_dfs = orig_sels != NULL && orig_sels == run->dfs_sels;
    size_t need_dfs = (size_t)(raw_depth > orig_depth ? raw_depth : orig_depth) + 2;
    if (!z_ensure_dfs_cap(run, need_dfs)) { run->step_oom = true; return TC_DECIDED_NO_MEMORY; }
    if (frames_is_dfs) raw_frames = run->dfs_frames;
    if (sels_is_dfs) orig_sels = run->dfs_sels;
    ZMoveArena *target_arena = run->step_rotating ? &run->rot_arena : &run->cand_arena;
    if (!run->step_rotating) z_arena_reset(target_arena);
    TcLocalEdit copied_edit = *raw_edit;
    if (!z_edit_set_tm(target_arena, &copied_edit, z_edit_t(raw_edit_arena, raw_edit), raw_edit->nt,
                       z_edit_m(raw_edit_arena, raw_edit), raw_edit->nm)) {
        run->step_oom = true;
        return TC_DECIDED_NO_MEMORY;
    }
    uint32_t lifted_depth = 0;
    TcLocalEdit lifted_edit = {0};
    TcDecision lst = z_lift_move(run->terms, &run->program, target_arena, raw_frames, raw_depth,
                                 &copied_edit, run->lift_work, &lifted_depth, &lifted_edit, remaining);
    if (lst == TC_DECIDED_INTERRUPTED) {
        run->step_interrupted = true;
        return TC_DECIDED_INTERRUPTED;
    }
    if (lst == TC_DECIDED_DECLINED) {
        run->step_fallback = true;
        return TC_DECIDED_DECLINED;
    }
    if (lst != TC_DECIDED_ADMITTED) {
        run->step_oom = true;
        return TC_DECIDED_NO_MEMORY;
    }
    if (run->how.store == TC_STORE_SET &&
        z_edit_direction(run->terms, &run->program, target_arena, &lifted_edit) == 0) {
        return TC_DECIDED_ADMITTED;
    }
    TcZipperMove cand = *meta;
    cand.depth = lifted_depth;
    cand.edit = lifted_edit;
    cand.orig_depth = orig_depth;
    cand.frame_off = 0;
    cand.orig_path_off = 0;
    if (lifted_depth && !z_arena_push_frames(target_arena, run->lift_work, lifted_depth, &cand.frame_off)) {
        run->step_oom = true;
        return TC_DECIDED_NO_MEMORY;
    }
    if (orig_depth && !z_arena_push_sels(target_arena, orig_sels, orig_depth, &cand.orig_path_off)) {
        run->step_oom = true;
        return TC_DECIDED_NO_MEMORY;
    }
    if (!run->step_rotating) {
        bool take = !run->has_best;
        if (!take) {
            int cmp = z_lifted_delta_cmp(run->terms, &run->program,
                                         target_arena, &cand, &run->best_arena, &run->best_move);
            if (cmp < 0) take = true;
            else if (cmp == 0 && run->terms->spelling) {
                if (z_orig_order_cmp(run->terms, target_arena, &cand,
                                     &run->best_arena, &run->best_move) < 0)
                    take = true;
            }
        }
        if (take) {
            ZMoveArena tmp = run->best_arena;
            run->best_arena = run->cand_arena;
            run->cand_arena = tmp;
            run->best_move = cand;
            run->has_best = true;
        }
        return TC_DECIDED_ADMITTED;
    }
    if (run->rot_count == run->rot_cap) {
        size_t cap = run->rot_cap ? run->rot_cap * 2 : 32;
        if (cap > SIZE_MAX / sizeof(*run->rot_moves)) { run->step_oom = true; return TC_DECIDED_NO_MEMORY; }
        TcZipperMove *gm = realloc(run->rot_moves, cap * sizeof(*gm));
        if (!gm) { run->step_oom = true; return TC_DECIDED_NO_MEMORY; }
        run->rot_moves = gm;
        run->rot_cap = cap;
    }
    run->rot_moves[run->rot_count++] = cand;
    return TC_DECIDED_ADMITTED;
}

/* ---- Precomputation of unit-matching rules & singleton guards -------------- */

static TcDecision z_ensure_unit_checks(TcZipperRun *run, uint64_t *remaining) {
    if (run->unit_checked) return TC_DECIDED_ADMITTED;
    run->has_unit_rules = false;
    run->has_singleton_laws = false;
    for (size_t ci = 0; ci < run->program.collections; ++ci) {
        const TcCollectionLaw *law = &run->program.collection[ci];
        if ((law->flatten && law->kind == TC_SET) || (!law->flatten && law->unit != 0))
            run->has_singleton_laws = true;
    }
    if (!run->program.collections) {
        run->unit_checked = true;
        return TC_DECIDED_ADMITTED;
    }
    if (!run->rule_matches_unit && run->program.rules > 0) {
        run->rule_matches_unit = calloc(run->program.rules, sizeof(*run->rule_matches_unit));
        if (!run->rule_matches_unit) return TC_DECIDED_NO_MEMORY;
    }
    for (size_t ri = 0; ri < run->program.rules; ++ri) {
        run->rule_matches_unit[ri] = false;
        const TcStoredRule *stored = &run->program.rule[ri];
        if (!stored->contextual || stored->direction != TC_REWRITE || !stored->takes) continue;
        TcTerm pat = run->program.term[stored->terms];
        TcTerm rigid = fixed_head(run->terms, &run->program, pat);
        for (size_t ci = 0; ci < run->program.collections; ++ci) {
            const TcCollectionLaw *law = &run->program.collection[ci];
            if (!law->unit && !law->flatten) continue;
            if (!descends(&run->program, law->head)) continue;
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            TcTerm zero = law->unit ? law->unit : tc_expression(run->terms, &law->head, 1);
            if (!zero) return TC_DECIDED_NO_MEMORY;
            TcTerm zh = fixed_head(run->terms, &run->program, zero);
            if (rigid && (!law->unit || (zh && rigid != zh))) continue;
            TcCollectionSearch probe = {0};
            TcTerm view = 0;
            uint64_t start_fuel = *remaining < 4096 ? *remaining : 4096;
            uint64_t probe_fuel = start_fuel;
            TcDecision st = tc_collection_next(run->terms, &probe, pat, zero, &run->program,
                                               NULL, 0, &view, &probe_fuel);
            tc_collection_search_free(&probe);
            *remaining -= (start_fuel - probe_fuel);
            if (st == TC_DECIDED_NO_MEMORY) return TC_DECIDED_NO_MEMORY;
            if (st == TC_DECIDED_INTERRUPTED && !*remaining) return TC_DECIDED_INTERRUPTED;
            if (st == TC_DECIDED_ADMITTED || st == TC_DECIDED_INTERRUPTED) {
                run->rule_matches_unit[ri] = true;
                run->has_unit_rules = true;
                break;
            }
        }
    }
    run->unit_checked = true;
    return TC_DECIDED_ADMITTED;
}

static bool z_needs_singleton_at_path(const TcZipperRun *run, const TcZipperFrame *frames,
                                      uint32_t depth, TcTerm part) {
    if (!run->has_singleton_laws) return false;
    if (run->program.collections > 1) return true;
    const TcCollectionLaw *law = &run->program.collection[0];
    if (!law->flatten) {
        if (part == law->unit) return true;
        for (uint32_t i = 0; i < depth; ++i)
            if (frames[i].parent == law->unit) return true;
        return false;
    }
    /* Single flattening set law: skipped when every site is either headed by law->head or child of law->head. */
    if (depth == 0) {
        return !(tc_kind(run->terms, part) == TC_EXPRESSION && tc_length(run->terms, part) > 0 &&
                 tc_item(run->terms, part, 0) == law->head);
    }
    for (uint32_t i = 0; i < depth; ++i) {
        if (frames[i].kind != TC_ZFRAME_SET) return true;
    }
    return false;
}

static TcDecision z_run_context_helper(TcZipperRun *run, uint32_t rule, TcTerm part,
                                       uint32_t depth, bool is_unit, ZSubRecorder *rec,
                                       bool *any_emitted, uint64_t *remaining) {
    PartVisit local_v[16];
    PartVisit *visits = depth <= 16 ? local_v : calloc(depth ? depth : 1, sizeof(*visits));
    if (!visits) return TC_DECIDED_NO_MEMORY;
    for (uint32_t i = 0; i < depth; ++i)
        visits[i] = (PartVisit){.part = run->dfs_frames[i].parent};
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) { if (visits != local_v) free(visits); return TC_DECIDED_NO_MEMORY; }
    ProgramView pv = run->program;
    pv.displayed = run->cur_subject;
    pv.spelling = run->cur_subject_sp;
    TcOpenScope root_sc = {0};
    TcDecision st = is_unit
        ? unit_contexts(run->terms, &pv, &run->how, run->cur_subject, run->cur_root_sort,
                        rule, visits, part, run->dfs_sels, depth, TC_DECLARED_PLACES,
                        NULL, root_sc, &moves, remaining)
        : singleton_contexts(run->terms, &pv, &run->how, run->cur_subject, run->cur_root_sort,
                             rule, visits, part, run->dfs_sels, depth, TC_DECLARED_PLACES,
                             NULL, root_sc, &moves, remaining);
    if (visits != local_v) free(visits);
    if (st == TC_DECIDED_INTERRUPTED) {
        tc_contextual_free(moves);
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        run->step_fallback = true;
        return TC_DECIDED_DECLINED;
    }
    if (st == TC_DECIDED_NO_MEMORY) { tc_contextual_free(moves); return st; }
    ZMoveArena empty_a = {0};
    for (size_t i = 0; i < moves->count; ++i) {
        TcContextMove mv = moves->move[i];
        TcLocalEdit ed = {.kind = TC_EDIT_TERM, .old_term = run->cur_subject, .new_term = mv.value};
        TcZipperMove meta = {.rule = rule, .phase = is_unit ? 0 : 3, .local_spelling = mv.spelling};
        if (rec) rec->saw_root_override = true;
        TcDecision sst = z_submit_move(run, NULL, 0, run->dfs_sels, depth, &ed, &meta,
                                       &empty_a, NULL, any_emitted, remaining);
        if (sst != TC_DECIDED_ADMITTED) {
            tc_contextual_free(moves);
            return sst;
        }
    }
    tc_contextual_free(moves);
    return TC_DECIDED_ADMITTED;
}

/* Execute a single rule at `part` (whole part, plus cuts if `with_cuts` is true) via contract_place. */
static TcDecision z_exec_general_rule(TcZipperRun *run, uint32_t rule, TcTerm part, TcTerm sort,
                                      uint32_t depth, bool with_cuts, const TcCollectionLaw *vec_law,
                                      uint32_t vec_law_idx, ZSubRecorder *rec, bool *any_emitted,
                                      uint64_t *remaining) {
    TcDecision st = TC_DECIDED_ADMITTED;
    TcTerm part_open = z_open_under_binders(run, part, run->scope_depth, remaining, &st);
    if (st != TC_DECIDED_ADMITTED) return st;
    Place *place = calloc(1, sizeof(*place));
    if (!place) return TC_DECIDED_NO_MEMORY;
    place->users = 1;
    place->focus.path = place->path = place->few_ports;
    place->focus.frames = place->few_frames;
    place->opened = place->few_sorts;
    place->focus.depth = 0;
    place->focus.sort = sort;
    place->focus.root_sort = run->cur_root_sort;
    place->focus.scope = (TcOpenScope){run->open_scope, run->open_scope_count};
    place->part = part_open;
    place->carrier = part_open;
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) { close_place(place); return TC_DECIDED_NO_MEMORY; }
    moves->witness = vec_law != NULL && run->scope_depth == 0;
    /* Guard sort-changing rules when nested (depth > 0). */
    const TcStoredRule *stored = &run->program.rule[rule];
    if (depth > 0 && !uses_sort_scheme(run->terms, stored) && stored->target_sort != stored->sort) {
        tc_contextual_free(moves);
        close_place(place);
        return TC_DECIDED_DECLINED;
    }
    st = contract_place(run->terms, &run->program, rule, &run->how, place, with_cuts, 0,
                        false, 0, TC_DECLARED_PLACES, &moves, remaining);
    close_place(place);
    if (st == TC_DECIDED_INTERRUPTED) {
        tc_contextual_free(moves);
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        run->step_fallback = true;
        return TC_DECIDED_DECLINED;
    }
    if (st == TC_DECIDED_NO_MEMORY || st == TC_DECIDED_HOST_ERROR || st == TC_DECIDED_INVALIDATED) {
        tc_contextual_free(moves);
        return TC_DECIDED_NO_MEMORY;
    }
    bool fired_here = moves->count > 0;
    ZMoveArena tmp_a = {0};
    for (size_t i = 0; i < moves->count; ++i) {
        TcContextMove mv = moves->move[i];
        TcTerm new_db = z_capture_under_binders(run, mv.value, run->scope_depth, remaining, &st);
        if (st != TC_DECIDED_ADMITTED) { z_arena_free(&tmp_a); tc_contextual_free(moves); return st; }
        TcLocalEdit ed = {.kind = TC_EDIT_TERM, .old_term = part, .new_term = new_db};
        if (vec_law && mv.cut && run->scope_depth == 0 &&
            tc_form_head(run->terms, mv.cut, "segment") && tc_length(run->terms, mv.cut) == 3) {
            int64_t v_start = tc_value(run->terms, tc_item(run->terms, mv.cut, 1));
            int64_t v_len = tc_value(run->terms, tc_item(run->terms, mv.cut, 2));
            if (v_start >= 0 && v_len >= 0 && mv.instance) {
                TcTerm inst_norm = 0;
                TcDecision nst = tc_normalize_value(run->terms, mv.instance, true,
                                                    &run->program, &inst_norm, remaining);
                if (nst == TC_DECIDED_INTERRUPTED || nst == TC_DECIDED_NO_MEMORY) {
                    z_arena_free(&tmp_a);
                    tc_contextual_free(moves);
                    return nst;
                }
                if (nst == TC_DECIDED_ADMITTED) {
                    TcTerm *rbuf = NULL;
                    uint32_t nr = 0;
                    if (z_open_terms_to_buf(run->terms, vec_law, &inst_norm, 1, false, &rbuf, &nr)) {
                        z_arena_reset(&tmp_a);
                        TcLocalEdit ved = {.kind = TC_EDIT_VEC, .law_idx = vec_law_idx,
                                           .old_term = part, .vec_index = (uint32_t)v_start,
                                           .vec_len = (uint32_t)v_len};
                        if (z_edit_set_tm(&tmp_a, &ved, NULL, 0, rbuf, nr)) ed = ved;
                        free(rbuf);
                    }
                }
            }
        }
        TcZipperMove meta = {.rule = rule, .phase = mv.cut ? 2 : 1, .is_cut = mv.cut != 0 || with_cuts,
                             .local_move_idx = (uint32_t)i, .raw_rhs_term = new_db};
        TcDecision sst = z_submit_move(run, run->dfs_frames, depth, run->dfs_sels, depth,
                                       &ed, &meta, &tmp_a, rec, any_emitted, remaining);
        if (sst != TC_DECIDED_ADMITTED) {
            z_arena_free(&tmp_a);
            tc_contextual_free(moves);
            return sst;
        }
    }
    z_arena_free(&tmp_a);
    tc_contextual_free(moves);
    if (fired_here && z_needs_singleton_at_path(run, run->dfs_frames, depth, part)) {
        st = z_run_context_helper(run, rule, part, depth, false, rec, any_emitted, remaining);
        if (st != TC_DECIDED_ADMITTED) return st;
    }
    return TC_DECIDED_ADMITTED;
}

/* ---- Main Recursive Traversal (Bag Cache + Subtree Cache + Binders) -------- */

static bool z_is_builtin_collection(const TcTerms *terms, const ProgramView *program, TcTerm head) {
    if (!head) return false;
    if (tc_collection_law(program->collection, program->collections, head)) return false;
    if (tc_kind(terms, head) == TC_STRING) return false;
    return tc_builtin_collection_kind(terms, head) != TC_NOT_COLLECTION;
}

static bool z_term_has_builtin_collection(const TcTerms *terms, const ProgramView *program, TcTerm term) {
    if (!term || tc_kind(terms, term) != TC_EXPRESSION) return false;
    uint32_t n = tc_length(terms, term);
    if (!n) return false;
    if (tc_binder_tag(terms, term) == TC_SYNTAX &&
        z_is_builtin_collection(terms, program, tc_item(terms, term, 0)))
        return true;
    for (uint32_t i = 0; i < n; ++i)
        if (z_term_has_builtin_collection(terms, program, tc_item(terms, term, i))) return true;
    return false;
}

static TcDecision z_visit_node(TcZipperRun *run, TcTerm part, TcTerm sort, uint32_t depth,
                               bool opens_body, ZSubRecorder *rec, bool *any_emitted,
                               uint64_t *remaining);

static TcDecision z_replay_subtree_entry(TcZipperRun *run, const ZSubtreeEntry *se,
                                         uint32_t depth, ZSubRecorder *rec, bool *any_emitted,
                                         uint64_t *remaining) {
    if (!se->has_moves) return TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < se->move_count; ++i) {
        const TcZipperMove *rm = &se->moves[i];
        uint32_t total_f = depth + rm->depth;
        uint32_t total_o = depth + rm->orig_depth;
        if (!z_ensure_dfs_cap(run, (size_t)(total_f > total_o ? total_f : total_o) + 2))
            return TC_DECIDED_NO_MEMORY;
        if (rm->depth)
            memcpy(run->dfs_frames + depth, se->arena.frames_buf + rm->frame_off,
                   (size_t)rm->depth * sizeof(*run->dfs_frames));
        if (rm->orig_depth)
            memcpy(run->dfs_sels + depth, se->arena.sels_buf + rm->orig_path_off,
                   (size_t)rm->orig_depth * sizeof(*run->dfs_sels));
        TcDecision sst = z_submit_move(run, run->dfs_frames, total_f, run->dfs_sels, total_o,
                                       &rm->edit, rm, &se->arena, rec, any_emitted, remaining);
        if (sst != TC_DECIDED_ADMITTED) return sst;
    }
    return TC_DECIDED_ADMITTED;
}

/* Compute or look up whether a bag member `m` is inert (has_moves == false). */
static TcDecision z_check_member_active(TcZipperRun *run, ZBagCacheEntry *entry,
                                        ZBagMemberSlot *ms, TcTerm bag_term,
                                        const TcCarrierPlan *cp, uint32_t depth,
                                        uint64_t *remaining) {
    if (ms->active_checked) return TC_DECIDED_ADMITTED;
    TcTerm m = ms->member;
    if (tc_collection_rest_term(run->terms, m)) {
        ms->active_checked = true;
        return TC_DECIDED_ADMITTED;
    }
    bool child_opens = false;
    bool is_binder = (tc_binder_tag(run->terms, m) == TC_BINDER_LAMBDA && tc_length(run->terms, m) == 2) ||
                     tc_form_head(run->terms, m, "@bind");
    if (!permits(&run->program, cp->head, 0, is_binder, false, &child_opens)) {
        ms->active_checked = true;
        return TC_DECIDED_ADMITTED;
    }
    const TcContextPort *field = tc_port(&run->program, cp->head, 0, true);
    TcTerm csort = field ? field->sort : tc_element_sort(run->terms, &run->program, cp->head);
    ZSubtreeEntry *se = z_sub_cache_get(run, m, csort, run->scope_hash, run->scope_sorts,
                                        run->scope_depth, child_opens);
    if (se) {
        ms->active_checked = true;
        if (se->has_moves && !z_bag_active_mem_add(entry, ms, child_opens))
            return TC_DECIDED_NO_MEMORY;
        return TC_DECIDED_ADMITTED;
    }
    /* Not yet cached in TcSubtreeCache: mark provisionally active so z_visit_carrier visits it
     * and populates TcSubtreeCache (after which inert members are pruned!). */
    (void)bag_term;
    (void)depth;
    (void)remaining;
    if (!z_bag_active_mem_add(entry, ms, child_opens)) return TC_DECIDED_NO_MEMORY;
    return TC_DECIDED_ADMITTED;
}

static TcDecision z_visit_carrier(TcZipperRun *run, const TcCarrierPlan *cp, TcTerm bag_term,
                                  TcTerm sort, uint32_t depth, ZSubRecorder *rec,
                                  bool *any_emitted, uint64_t *remaining) {
    const TcCollectionLaw *law = &run->program.collection[cp->law_idx];
    if (cp->kind == TC_VECTOR) {
        /* Vector carrier: run rules via general handler (producing TC_EDIT_VEC for cuts) then descend. */
        for (size_t pi = 0; pi < cp->rule_count; ++pi) {
            uint32_t rule = cp->rules[pi].rule;
            if (run->has_unit_rules && run->rule_matches_unit[rule]) {
                TcDecision st = z_run_context_helper(run, rule, bag_term, depth, true, rec, any_emitted, remaining);
                if (st != TC_DECIDED_ADMITTED) return st;
                if (run->step_fallback) return TC_DECIDED_DECLINED;
            }
            TcDecision st = z_exec_general_rule(run, rule, bag_term, sort, depth, true,
                                                law, cp->law_idx, rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED && st != TC_DECIDED_DECLINED) return st;
            if (run->step_fallback) return TC_DECIDED_DECLINED;
        }
        uint32_t n = tc_length(run->terms, bag_term);
        if (!z_ensure_dfs_cap(run, (size_t)depth + 2)) return TC_DECIDED_NO_MEMORY;
        for (uint32_t item = 1; item < n; ++item) {
            bool child_opens = false;
            if (!child_allowed(run->terms, &run->program, bag_term, item, false,
                               TC_DECLARED_PLACES, false, &child_opens))
                continue;
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
            TcTerm child = tc_item(run->terms, bag_term, item);
            const TcContextPort *field = tc_port(&run->program, cp->head, item - 1, true);
            TcTerm csort = field ? field->sort : tc_element_sort(run->terms, &run->program, cp->head);
            run->dfs_frames[depth] = (TcZipperFrame){.kind = TC_ZFRAME_VEC, .parent = bag_term,
                                                     .hole_old = child, .item = item,
                                                     .law_idx = cp->law_idx, .keep = false};
            run->dfs_sels[depth] = (TcContextSelector){.port = item - 1, .keep = false};
            TcDecision st = z_visit_node(run, child, csort, depth + 1, child_opens, rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED) return st;
            if (run->step_fallback) return TC_DECIDED_DECLINED;
        }
        return TC_DECIDED_ADMITTED;
    }
    /* TC_BAG or TC_SET: look up or cold-build ZBagCacheEntry. */
    ZBagCacheEntry *entry = z_bag_cache_get(run, bag_term, cp->law_idx, sort, run->scope_hash,
                                            run->scope_sorts, run->scope_depth);
    if (!entry) {
        TcDecision st = z_bag_build_cold(run, cp, bag_term, sort, remaining, &entry);
        if (st != TC_DECIDED_ADMITTED) return st;
        if (run->step_fallback) return TC_DECIDED_DECLINED;
    }
    /* 1. Unit rules at this bag/set (if any exist in program). */
    if (run->has_unit_rules) {
        for (size_t pi = 0; pi < cp->rule_count; ++pi) {
            uint32_t rule = cp->rules[pi].rule;
            if (!run->rule_matches_unit[rule]) continue;
            TcDecision st = z_run_context_helper(run, rule, bag_term, depth, true, rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED) return st;
            if (run->step_fallback) return TC_DECIDED_DECLINED;
        }
    }
    /* 2. Emit all live cached TC_PLAN_SINGLE / TC_PLAN_JOIN matches in O(live_matches). */
    ZMoveArena local_a = {0};
    bool need_sing = z_needs_singleton_at_path(run, run->dfs_frames, depth, bag_term);
    bool *sing_done = (need_sing && cp->rule_count) ? calloc(cp->rule_count, sizeof(*sing_done)) : NULL;
    if (need_sing && cp->rule_count && !sing_done) return TC_DECIDED_NO_MEMORY;
    for (uint32_t ai = 0; ai < entry->active_match_count; ++ai) {
        if (!*remaining) { free(sing_done); z_arena_free(&local_a); return TC_DECIDED_INTERRUPTED; }
        --*remaining;
        const ZCachedJoinMatch *jm = &entry->matches[entry->active_matches[ai]];
        /* Enforce strict bag containment-with-multiplicity before emitting any cached selection. */
        if (cp->kind == TC_BAG) {
            uint32_t ti = 0;
            while (ti < jm->nt) {
                TcTerm x = jm->taken[ti];
                uint32_t need = 0;
                while (ti < jm->nt && jm->taken[ti] == x) { ++ti; ++need; }
                if (z_bag_member_count(entry, x) < need) {
                    run->step_fallback = true;
                    free(sing_done);
                    z_arena_free(&local_a);
                    return TC_DECIDED_DECLINED;
                }
            }
        }
        const TcTerm *made_ptr = jm->nm <= TC_EDIT_INLINE ? jm->made_inline : jm->made_heap;
        z_arena_reset(&local_a);
        TcLocalEdit ed = {.kind = cp->kind == TC_BAG ? TC_EDIT_BAG : TC_EDIT_SET,
                          .law_idx = cp->law_idx, .old_term = bag_term};
        if (!z_edit_set_tm(&local_a, &ed, jm->taken, jm->nt, made_ptr, jm->nm)) {
            free(sing_done);
            z_arena_free(&local_a);
            return TC_DECIDED_NO_MEMORY;
        }
        TcZipperMove meta = {.rule = jm->rule, .phase = jm->is_cut ? 2 : 1, .is_cut = jm->is_cut,
                             .from_join = true, .join_plan_idx = jm->plan_idx,
                             .join_law_idx = cp->law_idx, .match_k = jm->k,
                             .retain_mask = jm->retain_mask, .raw_rhs_term = jm->raw_rhs_term};
        memcpy(meta.match_tuple, jm->tuple, (size_t)jm->k * sizeof(*jm->tuple));
        TcDecision sst = z_submit_move(run, run->dfs_frames, depth, run->dfs_sels, depth,
                                       &ed, &meta, &local_a, rec, any_emitted, remaining);
        if (sst != TC_DECIDED_ADMITTED) {
            free(sing_done);
            z_arena_free(&local_a);
            return sst;
        }
        if (sing_done && !sing_done[jm->plan_idx]) {
            sing_done[jm->plan_idx] = true;
            TcDecision st = z_run_context_helper(run, jm->rule, bag_term, depth, false,
                                                 rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED) {
                free(sing_done);
                z_arena_free(&local_a);
                return st;
            }
            if (run->step_fallback) {
                free(sing_done);
                z_arena_free(&local_a);
                return TC_DECIDED_DECLINED;
            }
        }
    }
    free(sing_done);
    z_arena_free(&local_a);
    /* 3. Execute TC_PLAN_GENERAL rules on this bag/set (if any exist). */
    if (cp->general_count > 0) {
        for (size_t pi = 0; pi < cp->rule_count; ++pi) {
            if (cp->rules[pi].kind != TC_PLAN_GENERAL) continue;
            TcDecision st = z_exec_general_rule(run, cp->rules[pi].rule, bag_term, sort, depth,
                                                true, NULL, 0, rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED && st != TC_DECIDED_DECLINED) return st;
            if (run->step_fallback) return TC_DECIDED_DECLINED;
        }
    }
    /* 4. Descend into permitted children (skipping inert members in O(0) when descend_all!). */
    if (!cp->descend_any) return TC_DECIDED_ADMITTED;
    uint32_t np = 0;
    bool is_c = false;
    z_carrier_members(run->terms, bag_term, law, &np, &is_c);
    if (!z_ensure_dfs_cap(run, (size_t)depth + 2)) return TC_DECIDED_NO_MEMORY;
    if (cp->descend_all) {
        /* First ensure any unchecked members in entry->mem_slots are checked once. */
        for (size_t mi = 0; mi < entry->mem_cap; ++mi) {
            if (!entry->mem_slots[mi].occupied || !entry->mem_slots[mi].count ||
                entry->mem_slots[mi].active_checked)
                continue;
            TcDecision st = z_check_member_active(run, entry, &entry->mem_slots[mi], bag_term,
                                                  cp, depth, remaining);
            if (st != TC_DECIDED_ADMITTED) return st;
        }
        /* Iterate ONLY active (or newly unchecked) members! Snapshot list in case sub-visits rehash. */
        uint32_t am_n = entry->active_mem_count;
        TcTerm am_local[16];
        bool ao_local[16];
        TcTerm *am_snap = am_n <= 16 ? am_local : malloc((size_t)am_n * sizeof(*am_snap));
        bool *ao_snap = am_n <= 16 ? ao_local : malloc((size_t)am_n * sizeof(*ao_snap));
        if (!am_snap || !ao_snap) {
            if (am_snap != am_local) free(am_snap);
            if (ao_snap != ao_local) free(ao_snap);
            return TC_DECIDED_NO_MEMORY;
        }
        for (uint32_t i = 0; i < am_n; ++i) {
            am_snap[i] = entry->active_members[i];
            ao_snap[i] = entry->active_opens[i];
        }
        const TcContextPort *field = tc_port(&run->program, cp->head, 0, true);
        TcTerm csort = field ? field->sort : tc_element_sort(run->terms, &run->program, cp->head);
        TcZFrameKind fk = cp->kind == TC_BAG ? TC_ZFRAME_BAG : TC_ZFRAME_SET;
        TcDecision st = TC_DECIDED_ADMITTED;
        for (uint32_t i = 0; i < am_n; ++i) {
            TcTerm child = am_snap[i];
            bool child_opens = ao_snap[i];
            bool found = false;
            uint32_t first_idx = z_sorted_find_first(run->terms, bag_term, is_c, np, child, &found);
            if (!found) continue;
            uint32_t item = first_idx + 1;
            bool child_had_move = false;
            for (unsigned pass = 0; pass < (cp->kind == TC_SET ? 2u : 1u); ++pass) {
                bool keep = pass == 1;
                if (!*remaining) { st = TC_DECIDED_INTERRUPTED; break; }
                --*remaining;
                run->dfs_frames[depth] = (TcZipperFrame){.kind = fk, .parent = bag_term,
                                                         .hole_old = child, .item = item,
                                                         .law_idx = cp->law_idx, .keep = keep};
                run->dfs_sels[depth] = (TcContextSelector){.port = item - 1, .keep = keep};
                bool pass_emitted = false;
                st = z_visit_node(run, child, csort, depth + 1, child_opens, rec, &pass_emitted, remaining);
                if (st != TC_DECIDED_ADMITTED || run->step_fallback) break;
                if (pass_emitted) {
                    child_had_move = true;
                    if (any_emitted) *any_emitted = true;
                }
                if (pass == 0 && !child_had_move) break; /* inert child also has 0 moves with keep=true! */
            }
            if (st != TC_DECIDED_ADMITTED || run->step_fallback) break;
            /* Re-fetch entry in case cache cleared/rehashed during deep recursion. */
            ZBagCacheEntry *cur_e = z_bag_cache_get(run, bag_term, cp->law_idx, sort, run->scope_hash,
                                                    run->scope_sorts, run->scope_depth);
            if (cur_e) {
                ZBagMemberSlot *ms = z_bag_member_find(cur_e, child, false);
                if (ms) {
                    ms->active_checked = true;
                    if (!child_had_move) z_bag_active_mem_remove(cur_e, ms);
                }
            }
        }
        if (am_snap != am_local) free(am_snap);
        if (ao_snap != ao_local) free(ao_snap);
        return st;
    }
    /* Specific numeric ports on a bag/set carrier. */
    TcZFrameKind fk = cp->kind == TC_BAG ? TC_ZFRAME_BAG : TC_ZFRAME_SET;
    for (uint32_t i = 0; i < np; ++i) {
        uint32_t item = i + 1;
        bool child_opens = false;
        if (!child_allowed(run->terms, &run->program, bag_term, item, false,
                           TC_DECLARED_PLACES, false, &child_opens))
            continue;
        TcTerm child = z_carrier_at(run->terms, bag_term, is_c, i);
        const TcContextPort *field = tc_port(&run->program, cp->head, i, true);
        TcTerm csort = field ? field->sort : tc_element_sort(run->terms, &run->program, cp->head);
        for (unsigned pass = 0; pass < (cp->kind == TC_SET ? 2u : 1u); ++pass) {
            bool keep = pass == 1;
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            --*remaining;
            run->dfs_frames[depth] = (TcZipperFrame){.kind = fk, .parent = bag_term,
                                                     .hole_old = child, .item = item,
                                                     .law_idx = cp->law_idx, .keep = keep};
            run->dfs_sels[depth] = (TcContextSelector){.port = i, .keep = keep};
            TcDecision st = z_visit_node(run, child, csort, depth + 1, child_opens, rec, any_emitted, remaining);
            if (st != TC_DECIDED_ADMITTED || run->step_fallback) return st;
        }
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision z_visit_node(TcZipperRun *run, TcTerm part, TcTerm sort, uint32_t depth,
                               bool opens_body, ZSubRecorder *parent_rec, bool *any_emitted,
                               uint64_t *remaining) {
    if (!*remaining) return TC_DECIDED_INTERRUPTED;
    if (tc_form_head(run->terms, part, "@bind")) {
        run->step_fallback = true;
        return TC_DECIDED_DECLINED;
    }
    bool need_sing = z_needs_singleton_at_path(run, run->dfs_frames, depth, part);
    bool can_use_subcache = depth > 0 && !run->has_unit_rules && !need_sing &&
                            (!parent_rec || !parent_rec->recording);
    if (can_use_subcache) {
        ZSubtreeEntry *se = z_sub_cache_get(run, part, sort, run->scope_hash,
                                            run->scope_sorts, run->scope_depth, opens_body);
        if (se && (!se->has_moves || se->moves_cached)) {
            if (!se->has_moves) return TC_DECIDED_ADMITTED;
            return z_replay_subtree_entry(run, se, depth, parent_rec, any_emitted, remaining);
        }
    }
    ZSubRecorder local_rec = {.recording = can_use_subcache, .base_depth = depth};
    ZSubRecorder *active_rec = local_rec.recording ? &local_rec : parent_rec;
    bool local_emitted = false;
    TcDecision st = TC_DECIDED_ADMITTED;
    /* Check if `part` is headed by a declared collection carrier or built-in collection. */
    const TcCarrierPlan *cp = NULL;
    if (!opens_body && tc_kind(run->terms, part) == TC_EXPRESSION && tc_length(run->terms, part) > 0 &&
        tc_binder_tag(run->terms, part) == TC_SYNTAX) {
        TcTerm phead = tc_item(run->terms, part, 0);
        cp = z_find_carrier_plan(run, phead);
        if (!cp && z_is_builtin_collection(run->terms, &run->program, phead)) {
            run->step_fallback = true;
            st = TC_DECIDED_DECLINED;
            goto done;
        }
    }
    if (cp) {
        st = z_visit_carrier(run, cp, part, sort, depth, active_rec, &local_emitted, remaining);
    } else {
        /* 1. Try local rules at non-carrier node `part`. */
        if (!opens_body) {
            RulesAt rules = rules_at(run->terms, &run->program, part, false);
            uint32_t rule = 0;
            bool open_flag = false;
            while (next_rule(&rules, &rule, &open_flag)) {
                if (run->has_unit_rules && open_flag && run->rule_matches_unit[rule]) {
                    st = z_run_context_helper(run, rule, part, depth, true, active_rec, &local_emitted, remaining);
                    if (st != TC_DECIDED_ADMITTED || run->step_fallback) goto done;
                }
                st = z_exec_general_rule(run, rule, part, sort, depth, false, NULL, 0,
                                         active_rec, &local_emitted, remaining);
                if (st != TC_DECIDED_ADMITTED && st != TC_DECIDED_DECLINED) goto done;
                if (run->step_fallback) goto done;
                st = TC_DECIDED_ADMITTED;
            }
        }
        /* 2. Descend into permitted children (TC_ZFRAME_LAM or TC_ZFRAME_RIGID). */
        if (tc_kind(run->terms, part) == TC_EXPRESSION) {
            uint32_t cnt = tc_length(run->terms, part);
            TcBinderTag btag = tc_binder_tag(run->terms, part);
            if (!z_ensure_dfs_cap(run, (size_t)depth + 2)) { st = TC_DECIDED_NO_MEMORY; goto done; }
            if (btag == TC_BINDER_LAMBDA) {
                bool child_opens = false;
                if (cnt == 2 && child_allowed(run->terms, &run->program, part, 1, false,
                                              TC_DECLARED_PLACES, opens_body, &child_opens)) {
                    if (!*remaining) { st = TC_DECIDED_INTERRUPTED; goto done; }
                    --*remaining;
                    if (run->scope_depth >= Z_MAX_SCOPE_BINDERS) {
                        run->step_fallback = true;
                        st = TC_DECIDED_DECLINED;
                        goto done;
                    }
                    if (!z_ensure_binder_var(run, run->scope_depth)) { st = TC_DECIDED_NO_MEMORY; goto done; }
                    TcTerm var = run->binder_vars[run->scope_depth];
                    TcTerm domain = 0, range = 0;
                    if (!run->binder) run->binder = tc_binder_new(run->terms);
                    TcDecision ftype = tc_function_scope(run->terms, &run->binder, sort, var,
                                                         &domain, &range, remaining);
                    if (ftype == TC_DECIDED_DECLINED) {
                        if (depth > 0) {
                            ContextFrame prev = {.parent = run->dfs_frames[depth - 1].parent,
                                                 .item = run->dfs_frames[depth - 1].item};
                            domain = opening_sort(run->terms, &run->program, &prev);
                        }
                        range = 0;
                    } else if (ftype != TC_DECIDED_ADMITTED) {
                        st = ftype;
                        goto done;
                    }
                    TcTerm body_db = tc_item(run->terms, part, 1);
                    uint32_t old_sd = run->scope_depth;
                    uint32_t old_osc = run->open_scope_count;
                    uint32_t old_sh = run->scope_hash;
                    if (domain) run->open_scope[run->open_scope_count++] = (TcSortEntry){var, domain};
                    run->scope_sorts[old_sd] = domain;
                    run->scope_depth = old_sd + 1;
                    run->scope_hash = z_hash_scope(run->scope_sorts, run->scope_depth);
                    run->dfs_frames[depth] = (TcZipperFrame){.kind = TC_ZFRAME_LAM, .parent = part,
                                                             .hole_old = body_db, .item = 1,
                                                             .law_idx = UINT32_MAX, .keep = false};
                    run->dfs_sels[depth] = (TcContextSelector){.port = 0, .keep = false};
                    st = z_visit_node(run, body_db, range, depth + 1, child_opens,
                                      active_rec, &local_emitted, remaining);
                    run->scope_depth = old_sd;
                    run->open_scope_count = old_osc;
                    run->scope_hash = old_sh;
                }
            } else if (btag == TC_SYNTAX) {
                TcTerm phead = cnt ? tc_item(run->terms, part, 0) : 0;
                for (uint32_t item = 1; item < cnt; ++item) {
                    bool child_opens = false;
                    if (!child_allowed(run->terms, &run->program, part, item, false,
                                       TC_DECLARED_PLACES, opens_body, &child_opens))
                        continue;
                    if (!*remaining) { st = TC_DECIDED_INTERRUPTED; goto done; }
                    --*remaining;
                    TcTerm child = tc_item(run->terms, part, item);
                    const TcContextPort *field = tc_port(&run->program, phead, item - 1, true);
                    TcTerm csort = field ? field->sort : tc_element_sort(run->terms, &run->program, phead);
                    run->dfs_frames[depth] = (TcZipperFrame){.kind = TC_ZFRAME_RIGID, .parent = part,
                                                             .hole_old = child, .item = item,
                                                             .law_idx = UINT32_MAX, .keep = false};
                    run->dfs_sels[depth] = (TcContextSelector){.port = item - 1, .keep = false};
                    st = z_visit_node(run, child, csort, depth + 1, child_opens,
                                      active_rec, &local_emitted, remaining);
                    if (st != TC_DECIDED_ADMITTED || run->step_fallback) goto done;
                }
            }
        }
    }
done:
    if (local_emitted && any_emitted) *any_emitted = true;
    if (st == TC_DECIDED_ADMITTED && !run->step_fallback && local_rec.recording) {
        ZSubtreeEntry *se = z_sub_cache_alloc(run, part, sort, run->scope_hash,
                                              run->scope_sorts, run->scope_depth, opens_body);
        if (se) {
            se->has_moves = local_emitted;
            if (local_emitted && !local_rec.overflow && !local_rec.saw_root_override) {
                se->moves = local_rec.moves;
                se->move_count = local_rec.count;
                se->arena = local_rec.arena;
                se->moves_cached = true;
                local_rec.moves = NULL;
                local_rec.arena = (ZMoveArena){0};
            }
        }
    }
    free(local_rec.moves);
    z_arena_free(&local_rec.arena);
    return st;
}

/* ---- Single-Winner Materialization, Spine Transfer & O(n) Spelling --------- */

static bool z_push_spine_delta(TcZipperRun *run, TcTerm bag_prev, TcTerm bag_next,
                               uint32_t law_idx, TcTerm sort, const TcTerm *scope_sorts,
                               uint32_t scope_len, const TcTerm *taken, uint32_t nt,
                               const TcTerm *made, uint32_t nm) {
    if (run->spine_delta_count == run->spine_delta_cap) {
        size_t cap = run->spine_delta_cap ? run->spine_delta_cap * 2 : 8;
        ZSpineBagDelta *gs = realloc(run->spine_deltas, cap * sizeof(*gs));
        if (!gs) return false;
        run->spine_deltas = gs;
        run->spine_delta_cap = cap;
    }
    ZSpineBagDelta d = {.bag_prev = bag_prev, .bag_next = bag_next, .sort = sort,
                        .law_idx = law_idx,
                        .scope_hash = z_hash_scope(scope_sorts, scope_len),
                        .scope_len = scope_len, .nt = nt, .nm = nm};
    if (scope_len) memcpy(d.scope_sorts, scope_sorts, (size_t)scope_len * sizeof(*scope_sorts));
    if (nt) {
        d.taken = malloc((size_t)nt * sizeof(*taken));
        if (!d.taken) return false;
        memcpy(d.taken, taken, (size_t)nt * sizeof(*taken));
    }
    if (nm) {
        d.made = malloc((size_t)nm * sizeof(*made));
        if (!d.made) { free(d.taken); return false; }
        memcpy(d.made, made, (size_t)nm * sizeof(*made));
    }
    run->spine_deltas[run->spine_delta_count++] = d;
    return true;
}

/* O(n) linear spelling merge for a bag or set carrier.
 * When `m_after_rest` is non-NULL, ties order [before_rest, parent, after_rest];
 * otherwise ties order [parent[0..insert_before_idx-1], made, parent[insert_before_idx..np-1]]. */
static TcSpelling z_merge_carrier_spelling(TcTerms *terms, TcTerm parent, TcSpelling parent_sp,
                                           TcTerm result, const TcCollectionLaw *law,
                                           const bool *consumed, uint32_t np, bool is_c,
                                           const TcTerm *m_terms, const TcSpelling *m_sps,
                                           const bool *m_after_rest, uint32_t nm,
                                           uint32_t insert_before_idx) {
    if (!terms->spelling || !tc_has_binding(terms, result)) return 0;
    uint32_t rlen = tc_kind(terms, result) == TC_EXPRESSION ? tc_length(terms, result) : 0;
    bool res_is_carrier = rlen > 0 && tc_item(terms, result, 0) == law->head;
    if (!res_is_carrier) {
        /* Collapsed to unit or flattened singleton: preserve exact first-copy order. */
        if (law->unit && result == law->unit) return tc_spelling(terms, result);
        if (m_after_rest) {
            for (uint32_t i = 0; i < nm; ++i)
                if (!m_after_rest[i] && m_terms[i] == result) return m_sps[i];
            for (uint32_t j = 0; j < np; ++j)
                if (!consumed[j] && z_carrier_at(terms, parent, is_c, j) == result)
                    return is_c ? tc_spell_child(terms, parent_sp, 1 + j) : parent_sp;
            for (uint32_t i = 0; i < nm; ++i)
                if (m_after_rest[i] && m_terms[i] == result) return m_sps[i];
        } else {
            for (uint32_t j = 0; j < np && j < insert_before_idx; ++j)
                if (!consumed[j] && z_carrier_at(terms, parent, is_c, j) == result)
                    return is_c ? tc_spell_child(terms, parent_sp, 1 + j) : parent_sp;
            for (uint32_t i = 0; i < nm; ++i)
                if (m_terms[i] == result) return m_sps[i];
            for (uint32_t j = insert_before_idx; j < np; ++j)
                if (!consumed[j] && z_carrier_at(terms, parent, is_c, j) == result)
                    return is_c ? tc_spell_child(terms, parent_sp, 1 + j) : parent_sp;
        }
        return tc_spelling(terms, result);
    }
    TcSpelling local[32];
    TcSpelling *out_sp = rlen <= 32 ? local : calloc(rlen, sizeof(*out_sp));
    if (!out_sp) { terms->failed = true; return 0; }
    out_sp[0] = 0;
    uint32_t out_n = 1;
    uint32_t ip = 0, im = 0;
    TcTerm last_term = 0;
    bool has_last = false;
    for (;;) {
        while (ip < np && consumed[ip]) ++ip;
        TcTerm pick_t = 0;
        TcSpelling pick_sp = 0;
        if (ip < np && im < nm) {
            TcTerm pt = z_carrier_at(terms, parent, is_c, ip);
            TcTerm mt = m_terms[im];
            int c = tc_term_order(terms, pt, mt);
            bool take_p = (c < 0) ||
                          (c == 0 && (m_after_rest ? m_after_rest[im] : (ip < insert_before_idx)));
            if (take_p) {
                pick_t = pt;
                pick_sp = is_c ? tc_spell_child(terms, parent_sp, 1 + ip) : parent_sp;
                ++ip;
            } else {
                pick_t = mt;
                pick_sp = m_sps[im++];
            }
        } else if (ip < np) {
            pick_t = z_carrier_at(terms, parent, is_c, ip);
            pick_sp = is_c ? tc_spell_child(terms, parent_sp, 1 + ip) : parent_sp;
            ++ip;
        } else if (im < nm) {
            pick_t = m_terms[im];
            pick_sp = m_sps[im++];
        } else {
            break;
        }
        if (law->kind == TC_SET && has_last && pick_t == last_term) continue;
        last_term = pick_t;
        has_last = true;
        if (out_n < rlen) out_sp[out_n++] = pick_sp;
    }
    TcSpelling ans = tc_spell_like(terms, result, parent_sp, out_sp, rlen);
    if (out_sp != local) free(out_sp);
    return ans;
}

typedef struct {
    TcTerm term;
    TcSpelling sp;
    bool after_rest;
} ZMadeSpItem;

static bool z_made_sp_push(ZMadeSpItem **items, uint32_t *count, uint32_t *cap,
                           ZMadeSpItem *local_buf, uint32_t local_cap, ZMadeSpItem item) {
    if (*count == *cap) {
        if (*cap > UINT32_MAX / 2) return false;
        uint32_t next = *cap ? *cap * 2 : 16;
        ZMadeSpItem *grown;
        if (*items == local_buf) {
            grown = malloc((size_t)next * sizeof(*grown));
            if (!grown) return false;
            memcpy(grown, local_buf, (size_t)local_cap * sizeof(*grown));
        } else {
            grown = realloc(*items, (size_t)next * sizeof(*grown));
            if (!grown) return false;
        }
        *items = grown;
        *cap = next;
    }
    (*items)[(*count)++] = item;
    return true;
}

static void z_made_sp_stable_sort(const TcTerms *terms, ZMadeSpItem *items, uint32_t n) {
    /* Stable insertion sort by (tc_term_order(term), after_rest); preserves relative order on ties. */
    for (uint32_t i = 1; i < n; ++i) {
        ZMadeSpItem key = items[i];
        uint32_t j = i;
        while (j > 0) {
            int c = tc_term_order(terms, items[j - 1].term, key.term);
            if (c < 0 || (c == 0 && (int)items[j - 1].after_rest <= (int)key.after_rest))
                break;
            items[j] = items[j - 1];
            --j;
        }
        items[j] = key;
    }
}

static TcDecision z_reconstruct_winner_spelling(TcZipperRun *run, const ZMoveArena *arena,
                                                const TcZipperMove *win, TcTerm subject,
                                                TcSpelling root_sp, TcTerm winner_term,
                                                TcSpelling *out_sp, uint64_t *remaining) {
    *out_sp = 0;
    if (!run->terms->spelling || !tc_has_binding(run->terms, winner_term)) return TC_DECIDED_ADMITTED;
    if (win->phase == 0 || win->phase == 3) {
        *out_sp = win->local_spelling;
        return TC_DECIDED_ADMITTED;
    }
    /* Walk original path from (subject, root_sp) to firing site, tracking exact scope & place sort. */
    uint32_t od = win->orig_depth;
    const TcContextSelector *sels = od ? (arena->sels_buf + win->orig_path_off) : NULL;
    typedef struct {
        TcTerm parent;
        uint32_t item;
        bool keep;
        bool is_lam;
        TcSpelling sp;
    } ZOrigFrame;
    ZOrigFrame local_of[16];
    ZOrigFrame *of = od <= 16 ? local_of : calloc(od, sizeof(*of));
    if (!of) return TC_DECIDED_NO_MEMORY;
    TcTerm part = subject;
    TcSpelling part_sp = root_sp;
    TcTerm cur_sort = run->cur_root_sort;
    TcSortEntry rec_scope[Z_MAX_SCOPE_BINDERS];
    uint32_t rec_openings = 0;
    uint32_t nb = 0;
    for (uint32_t i = 0; i < od; ++i) {
        bool is_lam = tc_binder_tag(run->terms, part) == TC_BINDER_LAMBDA;
        uint32_t item = sels[i].port + 1;
        of[i] = (ZOrigFrame){.parent = part, .item = item, .keep = sels[i].keep,
                             .is_lam = is_lam, .sp = part_sp};
        part_sp = tc_spell_child(run->terms, part_sp, item);
        part = tc_item(run->terms, part, item);
        if (is_lam) {
            if (nb >= Z_MAX_SCOPE_BINDERS || !z_ensure_binder_var(run, nb)) {
                if (of != local_of) free(of);
                return TC_DECIDED_NO_MEMORY;
            }
            TcTerm var = run->binder_vars[nb++];
            TcTerm domain = 0, range = 0;
            if (!run->binder) run->binder = tc_binder_new(run->terms);
            if (!run->binder) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            TcDecision ft = tc_function_scope(run->terms, &run->binder, cur_sort, var,
                                              &domain, &range, remaining);
            if (ft == TC_DECIDED_DECLINED) {
                if (i > 0) {
                    ContextFrame prev = {.parent = of[i - 1].parent, .item = of[i - 1].item};
                    domain = opening_sort(run->terms, &run->program, &prev);
                }
                range = 0;
            } else if (ft != TC_DECIDED_ADMITTED) {
                if (of != local_of) free(of);
                return ft;
            }
            if (domain) rec_scope[rec_openings++] = (TcSortEntry){var, domain};
            cur_sort = range;
        } else {
            TcTerm phead = tc_item(run->terms, of[i].parent, 0);
            const TcContextPort *field = tc_port(&run->program, phead, sels[i].port, true);
            cur_sort = field ? field->sort : tc_element_sort(run->terms, &run->program, phead);
        }
    }
    TcOpenScope rec_sc = {rec_scope, rec_openings};
    TcTerm cur_new = 0;
    TcSpelling cur_sp = 0;
    TcDecision st = TC_DECIDED_ADMITTED;
    if (win->from_join) {
        const TcCollectionLaw *law = &run->program.collection[win->join_law_idx];
        const TcCarrierPlan *cp = z_find_carrier_plan(run, law->head);
        const TcCarrierRulePlan *rp = cp ? &cp->rules[win->join_plan_idx] : NULL;
        if (!rp) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
        uint32_t np = 0;
        bool is_c = false;
        z_carrier_members(run->terms, part, law, &np, &is_c);
        bool local_cons[64];
        bool *consumed = np <= 64 ? local_cons : calloc(np ? np : 1, sizeof(*consumed));
        if (!consumed) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
        if (np <= 64 && np) memset(consumed, 0, np * sizeof(*consumed));
        uint32_t m_idx[TC_JOIN_MAX_SLOTS];
        uint8_t k = win->match_k;
        if (law->kind == TC_BAG) {
            bool local_used[64];
            bool *used = np <= 64 ? local_used : calloc(np ? np : 1, sizeof(*used));
            if (!used) {
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                return TC_DECIDED_NO_MEMORY;
            }
            if (np <= 64 && np) memset(used, 0, np * sizeof(*used));
            if (!win->is_cut) {
                for (uint8_t s = 0; s < k; ++s) {
                    m_idx[s] = 0;
                    for (uint32_t j = 0; j < np; ++j) {
                        if (!used[j] && z_carrier_at(run->terms, part, is_c, j) == win->match_tuple[s]) {
                            used[j] = true;
                            consumed[j] = true;
                            m_idx[s] = j;
                            break;
                        }
                    }
                }
            } else {
                for (uint8_t s = k; s-- > 0;) {
                    for (uint32_t j = np; j-- > 0;) {
                        if (!used[j] && z_carrier_at(run->terms, part, is_c, j) == win->match_tuple[s]) {
                            used[j] = true;
                            consumed[j] = true;
                            break;
                        }
                    }
                }
                if (np) memset(used, 0, np * sizeof(*used));
                for (uint8_t s = 0; s < k; ++s) {
                    m_idx[s] = 0;
                    for (uint32_t j = 0; j < np; ++j) {
                        if (consumed[j] && !used[j] &&
                            z_carrier_at(run->terms, part, is_c, j) == win->match_tuple[s]) {
                            used[j] = true;
                            m_idx[s] = j;
                            break;
                        }
                    }
                }
            }
            if (used != local_used) free(used);
        } else {
            TcTerm uniq[TC_JOIN_MAX_SLOTS];
            memcpy(uniq, win->match_tuple, (size_t)k * sizeof(*uniq));
            if (k > 1 && !tc_sort_terms(run->terms, uniq, k)) {
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                return TC_DECIDED_NO_MEMORY;
            }
            uint32_t nu = 0;
            for (uint8_t s = 0; s < k; ++s)
                if (!nu || uniq[nu - 1] != uniq[s]) uniq[nu++] = uniq[s];
            for (uint8_t s = 0; s < k; ++s) {
                bool found = false;
                m_idx[s] = z_sorted_find_first(run->terms, part, is_c, np, win->match_tuple[s], &found);
            }
            for (uint32_t ui = 0; ui < nu; ++ui) {
                if (!(win->retain_mask & (UINT32_C(1) << ui))) {
                    bool found = false;
                    uint32_t idx_u = z_sorted_find_first(run->terms, part, is_c, np, uniq[ui], &found);
                    if (found) consumed[idx_u] = true;
                }
            }
        }
        /* Re-fire ONLY the single winning mini-tuple with spelling & scope enabled! */
        ZRuleMini mini = {0};
        if (!z_ensure_rule_mini(run, rp, law, &mini)) {
            if (consumed != local_cons) free(consumed);
            if (of != local_of) free(of);
            return TC_DECIDED_NO_MEMORY;
        }
        TcTerm subj_args[1 + TC_JOIN_MAX_SLOTS];
        TcSpelling tuple_sps[1 + TC_JOIN_MAX_SLOTS];
        subj_args[0] = run->tuple_head;
        tuple_sps[0] = 0;
        for (uint8_t s = 0; s < k; ++s) {
            TcSpelling msp = is_c ? tc_spell_child(run->terms, part_sp, 1 + m_idx[s]) : part_sp;
            subj_args[1 + s] = z_open_under_binders_spelled(run, win->match_tuple[s], nb,
                                                            &msp, remaining, &st);
            if (st != TC_DECIDED_ADMITTED) {
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                return st;
            }
            tuple_sps[1 + s] = msp;
        }
        TcTerm subj_tuple = tc_expression(run->terms, subj_args, 1u + k);
        TcSpelling view_sp = tc_spell(run->terms, 0, NULL, 0, tuple_sps, 1u + k);
        if (!subj_tuple || run->terms->failed) {
            if (consumed != local_cons) free(consumed);
            if (of != local_of) free(of);
            return TC_DECIDED_NO_MEMORY;
        }
        TcTerm rule_terms[2] = {mini.mini_lhs, mini.mini_rhs};
        const TcStoredRule *stored = &run->program.rule[win->rule];
        TcStoredRule mini_rule = *stored;
        mini_rule.terms = 0;
        mini_rule.same = 0;
        mini_rule.products = rp->passes_rest ? mini.mini_products : stored->products;
        ProgramView view_prog = run->program;
        view_prog.rule = &mini_rule;
        view_prog.rules = 1;
        view_prog.index = NULL;
        view_prog.term = rule_terms;
        view_prog.terms = 2;
        TcSpelling rhs_sp = 0;
        TcTerm win_raw_repl = 0;
        TcSpelling win_raw_sp = 0;
        bool found_rhs = (rp->passes_rest && mini.empty_rhs);
        TcTerm norm_rhs_db = win->raw_rhs_term;
        if (!found_rhs) {
            TcCollectionSearch search = {.source_names = view_sp};
            bool did_one = false;
            TcDecision loop_err = TC_DECIDED_ADMITTED;
            for (;;) {
                TcTerm mv_term = 0;
                TcSpelling mv_sp = view_sp;
                if (!rp->has_nested_collection_in_lhs) {
                    if (did_one) break;
                    did_one = true;
                    mv_term = subj_tuple;
                } else {
                    st = tc_collection_next(run->terms, &search, mini.mini_lhs, subj_tuple,
                                            &run->program, rec_sc.name, rec_sc.count,
                                            &mv_term, remaining);
                    if (st == TC_DECIDED_DECLINED) break;
                    if (st != TC_DECIDED_ADMITTED) { loop_err = st; break; }
                    mv_sp = search.view_names;
                }
                PartStore store = {.part = mv_term, .program = &view_prog, .scope = rec_sc,
                                   .how = &run->how, .locals = stored->locals};
                store.image.port_names = tc_spell_cons(run->terms, 0, 0, mv_sp);
                if (run->terms->failed) { loop_err = TC_DECIDED_NO_MEMORY; break; }
                TcStoreOps ops = {.store = &store, .open = part_open, .next = part_next,
                                  .close = part_close, .import = part_import, .commit = part_commit};
                uint64_t fcount = 0;
                TcDecision fst = tc_find_firings_in_view(run->terms, &view_prog, 0, &run->how, &ops,
                                                         false, &fcount, remaining, &store.image);
                if (fst == TC_DECIDED_INTERRUPTED) {
                    loop_err = !*remaining ? TC_DECIDED_INTERRUPTED : TC_DECIDED_DECLINED;
                    if (*remaining) run->step_fallback = true;
                    break;
                }
                if (fst == TC_DECIDED_NO_MEMORY || fst == TC_DECIDED_HOST_ERROR ||
                    fst == TC_DECIDED_INVALIDATED || run->terms->failed) {
                    loop_err = TC_DECIDED_NO_MEMORY;
                    break;
                }
                if (fst != TC_DECIDED_ADMITTED || fcount == 0) continue;
                TcTerm norm_m = 0;
                TcSpelling raw_sp = tc_spell_get(run->terms, store.image.output_names, 0, 0, 0);
                TcSpelling cand_sp = raw_sp;
                fst = tc_normalize_presented(run->terms, store.replacement, true, &run->program,
                                             &norm_m, &cand_sp, remaining);
                if (fst == TC_DECIDED_INTERRUPTED || fst == TC_DECIDED_NO_MEMORY) {
                    loop_err = fst;
                    break;
                }
                if (fst != TC_DECIDED_ADMITTED) continue;
                TcTerm cap_m = z_capture_under_binders_spelled(run, norm_m, nb, &cand_sp,
                                                               remaining, &fst);
                if (fst == TC_DECIDED_INTERRUPTED || fst == TC_DECIDED_NO_MEMORY) {
                    loop_err = fst;
                    break;
                }
                if (fst != TC_DECIDED_ADMITTED) continue;
                if (cap_m == norm_rhs_db) {
                    rhs_sp = cand_sp;
                    win_raw_repl = store.replacement;
                    win_raw_sp = raw_sp;
                    found_rhs = true;
                    break;
                }
            }
            tc_collection_search_free(&search);
            if (loop_err != TC_DECIDED_ADMITTED) {
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                return loop_err;
            }
            if (!found_rhs) {
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                if (!*remaining) return TC_DECIDED_INTERRUPTED;
                if (run->terms->failed) return TC_DECIDED_NO_MEMORY;
                run->step_fallback = true;
                return TC_DECIDED_DECLINED;
            }
        }
        /* Open made members & per-member spellings (and per-member after_rest order for passes_rest). */
        TcTerm m_local[16];
        TcSpelling msp_local[16];
        bool maft_local[16];
        uint32_t nm = 0;
        TcTerm *m_terms = m_local;
        TcSpelling *m_sps = msp_local;
        bool *m_after = NULL;
        if (!(rp->passes_rest && mini.empty_rhs)) {
            if (rp->passes_rest && tc_kind(run->terms, win_raw_repl) == TC_EXPRESSION &&
                tc_length(run->terms, win_raw_repl) >= 1 &&
                tc_item(run->terms, win_raw_repl, 0) == law->head) {
                ZMadeSpItem sp_local_items[16];
                ZMadeSpItem *sp_items = sp_local_items;
                uint32_t sp_count = 0, sp_cap = 16;
                uint32_t raw_n = tc_length(run->terms, win_raw_repl);
                TcDecision c_err = TC_DECIDED_ADMITTED;
                for (uint32_t ci = 1; ci < raw_n; ++ci) {
                    bool is_after = (ci >= mini.rest_rhs_pos);
                    TcTerm raw_c = tc_item(run->terms, win_raw_repl, ci);
                    TcSpelling c_sp = tc_spell_child(run->terms, win_raw_sp, ci);
                    bool child_rest = tc_collection_rest_term(run->terms, raw_c);
                    if (child_rest) {
                        raw_c = tc_item(run->terms, raw_c, 1);
                        c_sp = tc_spell_child(run->terms, c_sp, 1);
                    }
                    TcTerm c_norm = 0;
                    TcDecision nst = tc_normalize_presented(run->terms, raw_c, true, &run->program,
                                                            &c_norm, &c_sp, remaining);
                    if (nst != TC_DECIDED_ADMITTED) { c_err = nst; break; }
                    TcTerm c_db = z_capture_under_binders_spelled(run, c_norm, nb, &c_sp,
                                                                  remaining, &nst);
                    if (nst != TC_DECIDED_ADMITTED) { c_err = nst; break; }
                    if (law->unit && c_db == law->unit) continue;
                    bool splice_c = (child_rest || law->flatten) &&
                                    tc_kind(run->terms, c_db) == TC_EXPRESSION &&
                                    tc_length(run->terms, c_db) >= 1 &&
                                    tc_item(run->terms, c_db, 0) == law->head;
                    if (splice_c) {
                        uint32_t cn = tc_length(run->terms, c_db) - 1;
                        for (uint32_t j = 0; j < cn; ++j) {
                            ZMadeSpItem it = {.term = tc_item(run->terms, c_db, 1 + j),
                                              .sp = tc_spell_child(run->terms, c_sp, 1 + j),
                                              .after_rest = is_after};
                            if (!z_made_sp_push(&sp_items, &sp_count, &sp_cap, sp_local_items, 16, it)) {
                                c_err = TC_DECIDED_NO_MEMORY;
                                break;
                            }
                        }
                        if (c_err != TC_DECIDED_ADMITTED) break;
                    } else {
                        ZMadeSpItem it = {.term = c_db, .sp = c_sp, .after_rest = is_after};
                        if (!z_made_sp_push(&sp_items, &sp_count, &sp_cap, sp_local_items, 16, it)) {
                            c_err = TC_DECIDED_NO_MEMORY;
                            break;
                        }
                    }
                }
                if (c_err != TC_DECIDED_ADMITTED) {
                    if (sp_items != sp_local_items) free(sp_items);
                    if (consumed != local_cons) free(consumed);
                    if (of != local_of) free(of);
                    return c_err;
                }
                if (sp_count > 1) z_made_sp_stable_sort(run->terms, sp_items, sp_count);
                nm = sp_count;
                m_after = nm <= 16 ? maft_local : malloc((size_t)nm * sizeof(*m_after));
                if (nm > 16) {
                    m_terms = malloc((size_t)nm * sizeof(*m_terms));
                    m_sps = malloc((size_t)nm * sizeof(*m_sps));
                }
                if (!m_terms || !m_sps || (nm > 16 && !m_after)) {
                    if (sp_items != sp_local_items) free(sp_items);
                    if (m_terms != m_local) free(m_terms);
                    if (m_sps != msp_local) free(m_sps);
                    if (m_after && m_after != maft_local) free(m_after);
                    if (consumed != local_cons) free(consumed);
                    if (of != local_of) free(of);
                    return TC_DECIDED_NO_MEMORY;
                }
                for (uint32_t j = 0; j < nm; ++j) {
                    m_terms[j] = sp_items[j].term;
                    m_sps[j] = sp_items[j].sp;
                    m_after[j] = sp_items[j].after_rest;
                }
                if (sp_items != sp_local_items) free(sp_items);
            } else {
                TcMemberSpan span = tc_member_span(run->terms, law, norm_rhs_db);
                nm = span.count;
                if (nm > 16) {
                    m_terms = malloc((size_t)nm * sizeof(*m_terms));
                    m_sps = malloc((size_t)nm * sizeof(*m_sps));
                }
                if (!m_terms || !m_sps) {
                    if (m_terms != m_local) free(m_terms);
                    if (m_sps != msp_local) free(m_sps);
                    if (consumed != local_cons) free(consumed);
                    if (of != local_of) free(of);
                    return TC_DECIDED_NO_MEMORY;
                }
                if (span.splice) {
                    for (uint32_t j = 0; j < nm; ++j) {
                        m_terms[j] = tc_item(run->terms, norm_rhs_db, 1 + j);
                        m_sps[j] = tc_spell_child(run->terms, rhs_sp, 1 + j);
                    }
                } else if (nm == 1) {
                    m_terms[0] = norm_rhs_db;
                    m_sps[0] = rhs_sp;
                }
            }
        }
        /* Compute local result term at `part` and merge spellings in O(n). */
        TcTerm t_taken[TC_JOIN_MAX_SLOTS];
        uint32_t nt_taken = 0;
        for (uint32_t j = 0; j < np; ++j)
            if (consumed[j]) t_taken[nt_taken++] = z_carrier_at(run->terms, part, is_c, j);
        cur_new = tc_collection_apply_delta(run->terms, part, law, t_taken, nt_taken, m_terms, nm);
        cur_sp = cur_new ? z_merge_carrier_spelling(run->terms, part, part_sp, cur_new, law,
                                                    consumed, np, is_c, m_terms, m_sps,
                                                    m_after, nm, 0)
                         : 0;
        if (m_terms != m_local) free(m_terms);
        if (m_sps != msp_local) free(m_sps);
        if (m_after && m_after != maft_local) free(m_after);
        if (consumed != local_cons) free(consumed);
    } else {
        /* Non-join winning move: re-fire single winning rule at (part, part_sp) with exact scope & sort. */
        TcSpelling open_part_sp = part_sp;
        TcTerm part_open = z_open_under_binders_spelled(run, part, nb, &open_part_sp, remaining, &st);
        if (st != TC_DECIDED_ADMITTED) { if (of != local_of) free(of); return st; }
        Place *place = calloc(1, sizeof(*place));
        if (!place) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
        place->users = 1;
        place->focus.path = place->path = place->few_ports;
        place->focus.frames = place->few_frames;
        place->opened = place->few_sorts;
        place->focus.depth = 0;
        place->focus.sort = cur_sort;
        place->focus.root_sort = run->cur_root_sort;
        place->focus.scope = rec_sc;
        place->focus.spelling = open_part_sp;
        place->part = part_open;
        place->carrier = part_open;
        place->carrier_names = open_part_sp;
        TcContextMoves *moves = calloc(1, sizeof(*moves));
        if (!moves) { close_place(place); if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
        TcDecision fst = contract_place(run->terms, &run->program, win->rule, &run->how, place,
                                        win->is_cut, 0, false, 0, TC_DECLARED_PLACES, &moves, remaining);
        close_place(place);
        if (fst == TC_DECIDED_INTERRUPTED) {
            tc_contextual_free(moves);
            if (of != local_of) free(of);
            if (!*remaining) return TC_DECIDED_INTERRUPTED;
            run->step_fallback = true;
            return TC_DECIDED_DECLINED;
        }
        if (fst == TC_DECIDED_NO_MEMORY || fst == TC_DECIDED_HOST_ERROR ||
            fst == TC_DECIDED_INVALIDATED || run->terms->failed) {
            tc_contextual_free(moves);
            if (of != local_of) free(of);
            return TC_DECIDED_NO_MEMORY;
        }
        /* Match the exact local term recorded before lifting (works even when win->depth < od!). */
        TcTerm expected_local = win->raw_rhs_term;
        if (!expected_local && win->depth == od)
            expected_local = z_materialize_edit(run->terms, &run->program, arena, &win->edit);
        if (fst == TC_DECIDED_ADMITTED || fst == TC_DECIDED_DECLINED) {
            bool matched_exact = false;
            for (size_t i = 0; i < moves->count; ++i) {
                TcSpelling mv_sp = moves->move[i].spelling;
                TcTerm cap_v = z_capture_under_binders_spelled(run, moves->move[i].value, nb,
                                                               &mv_sp, remaining, &st);
                if (st != TC_DECIDED_ADMITTED) {
                    tc_contextual_free(moves);
                    if (of != local_of) free(of);
                    return st;
                }
                if (expected_local && cap_v != expected_local) continue;
                cur_new = cap_v;
                cur_sp = mv_sp;
                matched_exact = true;
                if (i == (size_t)win->local_move_idx) break;
            }
            if (!matched_exact && moves->count > 0 && !expected_local) {
                TcSpelling mv_sp = moves->move[0].spelling;
                cur_new = z_capture_under_binders_spelled(run, moves->move[0].value, nb,
                                                          &mv_sp, remaining, &st);
                if (st != TC_DECIDED_ADMITTED) {
                    tc_contextual_free(moves);
                    if (of != local_of) free(of);
                    return st;
                }
                cur_sp = mv_sp;
            }
        }
        tc_contextual_free(moves);
    }
    if (!cur_new) {
        if (of != local_of) free(of);
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        if (run->terms->failed) return TC_DECIDED_NO_MEMORY;
        run->step_fallback = true;
        return TC_DECIDED_DECLINED;
    }
    /* Walk UP orig_frames[od - 1 .. 0] updating (cur_new, cur_sp) in O(n) per carrier frame. */
    for (uint32_t i = od; i > 0; --i) {
        const ZOrigFrame *f = &of[i - 1];
        if (f->is_lam) {
            TcTerm wrapped = tc_binding_form(run->terms, TC_BINDER_LAMBDA, &cur_new, 1);
            if (!wrapped) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            cur_sp = tc_spell_plug(run->terms, f->sp, 1, wrapped, cur_sp);
            cur_new = wrapped;
            continue;
        }
        TcTerm fhead = tc_item(run->terms, f->parent, 0);
        const TcCollectionLaw *flaw = tc_collection_law(run->program.collection,
                                                        run->program.collections, fhead);
        if (flaw && (flaw->kind == TC_BAG || flaw->kind == TC_SET)) {
            uint32_t np = 0;
            bool is_c = false;
            z_carrier_members(run->terms, f->parent, flaw, &np, &is_c);
            bool local_cons[64];
            bool *consumed = np <= 64 ? local_cons : calloc(np ? np : 1, sizeof(*consumed));
            if (!consumed) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            if (np <= 64 && np) memset(consumed, 0, np * sizeof(*consumed));
            TcTerm taken_one = 0;
            uint32_t nt_one = 0;
            if (!f->keep && f->item - 1 < np) {
                consumed[f->item - 1] = true;
                taken_one = z_carrier_at(run->terms, f->parent, is_c, f->item - 1);
                nt_one = 1;
            }
            TcMemberSpan span = tc_member_span(run->terms, flaw, cur_new);
            TcTerm m_local[16];
            TcSpelling msp_local[16];
            TcTerm *mt = span.count <= 16 ? m_local : malloc((size_t)span.count * sizeof(*mt));
            TcSpelling *ms = span.count <= 16 ? msp_local : malloc((size_t)span.count * sizeof(*ms));
            if ((span.count && (!mt || !ms))) {
                if (mt != m_local) free(mt);
                if (ms != msp_local) free(ms);
                if (consumed != local_cons) free(consumed);
                if (of != local_of) free(of);
                return TC_DECIDED_NO_MEMORY;
            }
            if (span.splice) {
                for (uint32_t j = 0; j < span.count; ++j) {
                    mt[j] = tc_item(run->terms, cur_new, 1 + j);
                    ms[j] = tc_spell_child(run->terms, cur_sp, 1 + j);
                }
            } else if (span.count == 1) {
                mt[0] = cur_new;
                ms[0] = cur_sp;
            }
            TcTerm next_t = tc_collection_apply_delta(run->terms, f->parent, flaw,
                                                      &taken_one, nt_one, mt, span.count);
            uint32_t ins_before = f->keep ? np : (f->item - 1);
            cur_sp = next_t ? z_merge_carrier_spelling(run->terms, f->parent, f->sp, next_t, flaw,
                                                       consumed, np, is_c, mt, ms, NULL, span.count, ins_before)
                            : 0;
            cur_new = next_t;
            if (mt != m_local) free(mt);
            if (ms != msp_local) free(ms);
            if (consumed != local_cons) free(consumed);
            if (!cur_new) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            continue;
        }
        if (flaw && flaw->kind == TC_VECTOR) {
            TcMemberSpan span = tc_member_span(run->terms, flaw, cur_new);
            TcTerm next_t = tc_collection_apply_vec_splice(run->terms, f->parent, flaw,
                                                           f->item - 1, 1, &cur_new, 1);
            if (!next_t) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            uint32_t rlen = tc_kind(run->terms, next_t) == TC_EXPRESSION ? tc_length(run->terms, next_t) : 0;
            if (rlen > 0 && tc_item(run->terms, next_t, 0) == flaw->head) {
                TcSpelling local_vs[32];
                TcSpelling *vs = rlen <= 32 ? local_vs : calloc(rlen, sizeof(*vs));
                if (!vs) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
                vs[0] = 0;
                uint32_t pos = 1;
                uint32_t pn = tc_length(run->terms, f->parent);
                for (uint32_t j = 1; j < f->item && pos < rlen; ++j)
                    vs[pos++] = tc_spell_child(run->terms, f->sp, j);
                if (span.splice) {
                    for (uint32_t j = 0; j < span.count && pos < rlen; ++j)
                        vs[pos++] = tc_spell_child(run->terms, cur_sp, 1 + j);
                } else if (span.count == 1 && pos < rlen) {
                    vs[pos++] = cur_sp;
                }
                for (uint32_t j = f->item + 1; j < pn && pos < rlen; ++j)
                    vs[pos++] = tc_spell_child(run->terms, f->sp, j);
                cur_sp = tc_spell_like(run->terms, next_t, f->sp, vs, rlen);
                if (vs != local_vs) free(vs);
            } else if (flaw->unit && next_t == flaw->unit) {
                cur_sp = tc_spelling(run->terms, next_t);
            } else {
                uint32_t pn = tc_length(run->terms, f->parent);
                if (span.count == 1 && next_t == cur_new) { /* keep cur_sp */ }
                else if (span.splice && span.count == 1) cur_sp = tc_spell_child(run->terms, cur_sp, 1);
                else {
                    for (uint32_t j = 1; j < pn; ++j) {
                        if (j != f->item && tc_item(run->terms, f->parent, j) == next_t) {
                            cur_sp = tc_spell_child(run->terms, f->sp, j);
                            break;
                        }
                    }
                }
            }
            cur_new = next_t;
            continue;
        }
        /* Rigid frame (including unary cancellation). */
        if (run->program.cancellation.outer != 0 &&
            tc_length(run->terms, f->parent) == 2 &&
            fhead == run->program.cancellation.outer &&
            tc_kind(run->terms, cur_new) == TC_EXPRESSION &&
            tc_length(run->terms, cur_new) == 2 &&
            tc_item(run->terms, cur_new, 0) == run->program.cancellation.inner) {
            cur_new = tc_item(run->terms, cur_new, 1);
            cur_sp = tc_spell_child(run->terms, cur_sp, 1);
        } else {
            ContextFrame cf = {.parent = f->parent, .item = f->item, .keep = f->keep};
            TcTerm next_t = fill(run->terms, &cf, cur_new);
            if (!next_t) { if (of != local_of) free(of); return TC_DECIDED_NO_MEMORY; }
            cur_sp = tc_spell_plug(run->terms, f->sp, f->item, next_t, cur_sp);
            cur_new = next_t;
        }
    }
    if (of != local_of) free(of);
    *out_sp = cur_sp;
    return run->terms->failed ? TC_DECIDED_NO_MEMORY : TC_DECIDED_ADMITTED;
}

/* Materialize ONLY the 1 winning move, record spine bag deltas, transfer bag cache entries in place! */
static TcDecision z_materialize_winner(TcZipperRun *run, const ZMoveArena *arena,
                                       const TcZipperMove *win, TcTerm subject, TcSpelling root_sp,
                                       TcTerm *out_winner, TcSpelling *out_sp, uint64_t *remaining) {
    z_clear_spine_deltas(run);
    const TcZipperFrame *frames = win->depth ? (arena->frames_buf + win->frame_off) : NULL;
    /* Compute enclosing binder domain sort stack & place sort along the lifted spine 0..win->depth-1. */
    TcTerm spine_sorts[Z_MAX_SCOPE_BINDERS];
    uint32_t local_fsl[64];
    TcTerm local_fsort[64];
    uint32_t *frame_scope_len = win->depth <= 64 ? local_fsl : malloc((size_t)win->depth * sizeof(*frame_scope_len));
    TcTerm *frame_sort = win->depth <= 64 ? local_fsort : malloc((size_t)win->depth * sizeof(*frame_sort));
    if (win->depth > 64 && (!frame_scope_len || !frame_sort)) {
        if (frame_scope_len != local_fsl) free(frame_scope_len);
        if (frame_sort != local_fsort) free(frame_sort);
        return TC_DECIDED_NO_MEMORY;
    }
    uint32_t cur_sd = 0;
    TcTerm cur_sort = run->cur_root_sort;
    for (uint32_t i = 0; i < win->depth; ++i) {
        frame_scope_len[i] = cur_sd;
        frame_sort[i] = cur_sort;
        const TcZipperFrame *f = &frames[i];
        if (f->kind == TC_ZFRAME_LAM) {
            TcTerm dom = 0, rng = 0;
            if (cur_sd >= Z_MAX_SCOPE_BINDERS || !z_ensure_binder_var(run, cur_sd)) {
                if (frame_scope_len != local_fsl) free(frame_scope_len);
                if (frame_sort != local_fsort) free(frame_sort);
                return TC_DECIDED_NO_MEMORY;
            }
            if (!run->binder) run->binder = tc_binder_new(run->terms);
            if (!run->binder) {
                if (frame_scope_len != local_fsl) free(frame_scope_len);
                if (frame_sort != local_fsort) free(frame_sort);
                return TC_DECIDED_NO_MEMORY;
            }
            TcDecision ft = tc_function_scope(run->terms, &run->binder, cur_sort,
                                              run->binder_vars[cur_sd], &dom, &rng, remaining);
            if (ft == TC_DECIDED_DECLINED) {
                if (i > 0) {
                    ContextFrame prev = {.parent = frames[i - 1].parent, .item = frames[i - 1].item};
                    dom = opening_sort(run->terms, &run->program, &prev);
                }
                rng = 0;
            } else if (ft != TC_DECIDED_ADMITTED) {
                if (frame_scope_len != local_fsl) free(frame_scope_len);
                if (frame_sort != local_fsort) free(frame_sort);
                return ft;
            }
            spine_sorts[cur_sd++] = dom;
            cur_sort = rng;
        } else {
            TcTerm fhead = tc_item(run->terms, f->parent, 0);
            const TcContextPort *field = tc_port(&run->program, fhead, f->item - 1, true);
            cur_sort = field ? field->sort : tc_element_sort(run->terms, &run->program, fhead);
        }
    }
    TcTerm cur = z_materialize_edit(run->terms, &run->program, arena, &win->edit);
    if (!cur) {
        if (frame_scope_len != local_fsl) free(frame_scope_len);
        if (frame_sort != local_fsort) free(frame_sort);
        return TC_DECIDED_NO_MEMORY;
    }
    if ((win->edit.kind == TC_EDIT_BAG || win->edit.kind == TC_EDIT_SET) && cur_sd <= Z_MAX_SCOPE_BINDERS) {
        const TcCollectionLaw *law = &run->program.collection[win->edit.law_idx];
        if (tc_kind(run->terms, cur) == TC_EXPRESSION && tc_length(run->terms, cur) > 0 &&
            tc_item(run->terms, cur, 0) == law->head) {
            (void)z_push_spine_delta(run, win->edit.old_term, cur, win->edit.law_idx,
                                     cur_sort, spine_sorts, cur_sd,
                                     z_edit_t(arena, &win->edit), win->edit.nt,
                                     z_edit_m(arena, &win->edit), win->edit.nm);
        }
    }
    for (uint32_t i = win->depth; i > 0; --i) {
        const TcZipperFrame *f = &frames[i - 1];
        TcTerm prev_child = cur;
        cur = z_raw_plug_frame(run->terms, &run->program, f, cur);
        if (!cur) {
            if (frame_scope_len != local_fsl) free(frame_scope_len);
            if (frame_sort != local_fsort) free(frame_sort);
            return TC_DECIDED_NO_MEMORY;
        }
        if (f->kind == TC_ZFRAME_BAG || f->kind == TC_ZFRAME_SET) {
            const TcCollectionLaw *law = &run->program.collection[f->law_idx];
            if (tc_kind(run->terms, cur) == TC_EXPRESSION && tc_length(run->terms, cur) > 0 &&
                tc_item(run->terms, cur, 0) == law->head) {
                TcTerm t_one = f->hole_old;
                (void)z_push_spine_delta(run, f->parent, cur, f->law_idx,
                                         frame_sort[i - 1], spine_sorts, frame_scope_len[i - 1],
                                         &t_one, 1, &prev_child, 1);
            }
        }
    }
    if (frame_scope_len != local_fsl) free(frame_scope_len);
    if (frame_sort != local_fsort) free(frame_sort);
    /* Transfer & incrementally update cached spine bag entries in place! */
    TcDecision transfer_err = TC_DECIDED_ADMITTED;
    for (size_t si = 0; si < run->spine_delta_count; ++si) {
        const ZSpineBagDelta *d = &run->spine_deltas[si];
        if (d->bag_prev == d->bag_next) continue;
        if (z_bag_cache_get(run, d->bag_next, d->law_idx, d->sort, d->scope_hash,
                            d->scope_sorts, d->scope_len))
            continue;
        ZBagCacheEntry *e = z_bag_cache_take(run, d->bag_prev, d->law_idx, d->sort,
                                             d->scope_hash, d->scope_sorts, d->scope_len);
        if (!e) continue;
        const TcCarrierPlan *cp = z_find_carrier_plan(run, run->program.collection[d->law_idx].head);
        if (!cp) { z_bag_entry_free(e); continue; }
        /* Set run->scope for binder opening during probe phase. */
        uint32_t saved_sd = run->scope_depth;
        uint32_t saved_osc = run->open_scope_count;
        uint32_t saved_sh = run->scope_hash;
        TcSortEntry saved_open[Z_MAX_SCOPE_BINDERS];
        TcTerm saved_sorts[Z_MAX_SCOPE_BINDERS];
        if (saved_osc) memcpy(saved_open, run->open_scope, (size_t)saved_osc * sizeof(*saved_open));
        if (saved_sd) memcpy(saved_sorts, run->scope_sorts, (size_t)saved_sd * sizeof(*saved_sorts));
        bool scope_ok = d->scope_len <= Z_MAX_SCOPE_BINDERS;
        uint32_t osc = 0;
        for (uint32_t bi = 0; scope_ok && bi < d->scope_len; ++bi) {
            if (!z_ensure_binder_var(run, bi)) { scope_ok = false; break; }
            if (d->scope_sorts[bi])
                run->open_scope[osc++] = (TcSortEntry){run->binder_vars[bi], d->scope_sorts[bi]};
            run->scope_sorts[bi] = d->scope_sorts[bi];
        }
        if (scope_ok) {
            run->scope_depth = d->scope_len;
            run->open_scope_count = osc;
            run->scope_hash = d->scope_hash;
            bool saved_fb = run->step_fallback;
            run->step_fallback = false;
            uint64_t inc_rem = *remaining;
            TcDecision ist = z_bag_apply_incremental(run, e, cp, d->bag_next,
                                                     d->taken, d->nt, d->made, d->nm, &inc_rem);
            *remaining = inc_rem;
            if (ist == TC_DECIDED_ADMITTED && !run->step_fallback && z_bag_cache_put(run, e)) {
                /* transferred cleanly */
            } else {
                z_bag_entry_free(e);
                if (ist == TC_DECIDED_NO_MEMORY || run->terms->failed) {
                    transfer_err = TC_DECIDED_NO_MEMORY;
                } else if (ist == TC_DECIDED_INTERRUPTED && !*remaining) {
                    transfer_err = TC_DECIDED_INTERRUPTED;
                }
            }
            run->step_fallback = saved_fb;
        } else {
            z_bag_entry_free(e);
            transfer_err = TC_DECIDED_NO_MEMORY;
        }
        run->scope_depth = saved_sd;
        run->open_scope_count = saved_osc;
        run->scope_hash = saved_sh;
        if (saved_osc) memcpy(run->open_scope, saved_open, (size_t)saved_osc * sizeof(*saved_open));
        if (saved_sd) memcpy(run->scope_sorts, saved_sorts, (size_t)saved_sd * sizeof(*saved_sorts));
        if (transfer_err != TC_DECIDED_ADMITTED) break;
    }
    z_clear_spine_deltas(run);
    if (transfer_err != TC_DECIDED_ADMITTED) return transfer_err;
    *out_winner = cur;
    return z_reconstruct_winner_spelling(run, arena, win, subject, root_sp, cur, out_sp, remaining);
}

/* ---- Rotating Schedule Sort + Adjacent Deduplication ----------------------- */

static int z_rot_cmp(TcZipperRun *run, size_t a, size_t b) {
    const TcZipperMove *ma = &run->rot_moves[a], *mb = &run->rot_moves[b];
    int c = z_lifted_delta_cmp(run->terms, &run->program, &run->rot_arena, ma, &run->rot_arena, mb);
    if (c) return c;
    return z_orig_order_cmp(run->terms, &run->rot_arena, ma, &run->rot_arena, mb);
}

static bool z_rot_sort_and_dedup(TcZipperRun *run, size_t *out_unique) {
    size_t n = run->rot_count;
    if (n > run->rot_order_cap) {
        size_t cap = run->rot_order_cap ? run->rot_order_cap * 2 : 64;
        while (cap < n) cap *= 2;
        size_t *go = realloc(run->rot_order, cap * sizeof(*go));
        if (!go) return false;
        run->rot_order = go;
        run->rot_order_cap = cap;
    }
    size_t *tmp = malloc(n * sizeof(*tmp));
    if (!tmp) return false;
    for (size_t i = 0; i < n; ++i) run->rot_order[i] = i;
    for (size_t w = 1; w < n; w *= 2) {
        for (size_t lo = 0; lo < n; lo += 2 * w) {
            size_t mid = lo + w < n ? lo + w : n;
            size_t hi = lo + 2 * w < n ? lo + 2 * w : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (z_rot_cmp(run, run->rot_order[i], run->rot_order[j]) <= 0)
                    tmp[k++] = run->rot_order[i++];
                else
                    tmp[k++] = run->rot_order[j++];
            }
            while (i < mid) tmp[k++] = run->rot_order[i++];
            while (j < hi) tmp[k++] = run->rot_order[j++];
        }
        memcpy(run->rot_order, tmp, n * sizeof(*tmp));
    }
    free(tmp);
    /* Deduplicate adjacent equal moves, keeping earliest orig_order_cmp tie-break. */
    size_t uniq = 0;
    for (size_t i = 0; i < n; ++i) {
        size_t cur = run->rot_order[i];
        if (uniq > 0) {
            size_t prev = run->rot_order[uniq - 1];
            if (z_lifted_delta_cmp(run->terms, &run->program,
                                   &run->rot_arena, &run->rot_moves[prev],
                                   &run->rot_arena, &run->rot_moves[cur]) == 0)
                continue;
        }
        run->rot_order[uniq++] = cur;
    }
    *out_unique = uniq;
    return true;
}

/* ---- Public Zipper-DeltaRun API -------------------------------------------- */

bool tc_zipper_run_eligible(const TcTerms *terms, const ProgramView *program,
                            const TcInterpretation *how) {
    if (!terms || !program || !how) return false;
    if (how->step != TC_STEP_ONE || how->backend != TC_BACKEND_C ||
        how->shortcuts == TC_SHORTCUTS_NONE)
        return false;
    if (!program->contextual) return false;
    if (program->norm_cancels || program->norm_carriers || terms->norm_count) return false;
    if (program->equations && !program->cancellation.outer) return false;
    if (how->conditions || program->judgments) return false;
    if (program->proof_alternatives || program->proof_occurrences ||
        program->proof_selections || program->proof_assumptions)
        return false;
    for (size_t ci = 0; ci < program->constructors; ++ci)
        if (program->constructor[ci].dependent) return false;
    for (size_t pi = 0; pi < program->ports; ++pi) {
        if (!program->port[pi].equational &&
            z_is_builtin_collection(terms, program, program->port[pi].head))
            return false;
    }
    for (size_t ri = 0; ri < program->rules; ++ri) {
        const TcStoredRule *r = &program->rule[ri];
        if (!r->contextual) return false;
        if (r->direction != TC_REWRITE) continue;
        if (r->reads != 0 || r->tells != 0 || r->check_count != 0 ||
            r->takes != 1 || r->makes != 1)
            return false;
        if (z_term_has_builtin_collection(terms, program, program->term[r->terms]) ||
            z_term_has_builtin_collection(terms, program, program->term[r->terms + 1]))
            return false;
    }
    return true;
}

static void z_update_root_after_step(TcZipperRun *run, const TcZipperMove *win, TcTerm next_root) {
    run->last_root = next_root;
    if (win->phase == 0 || win->phase == 3) {
        run->initial_formed_ok = false;
        run->last_root_sort = 0;
        return;
    }
    if (win->orig_depth == 0) {
        const TcStoredRule *wr = &run->program.rule[win->rule];
        if (uses_sort_scheme(run->terms, wr)) {
            run->initial_formed_ok = false;
            run->last_root_sort = 0;
            return;
        }
        if (wr->target_sort && wr->target_sort != wr->sort) {
            if (tc_ground(run->terms, wr->target_sort) &&
                !tc_has_binding(run->terms, wr->target_sort)) {
                run->last_root_sort = run->typed_rewrites ? wr->target_sort : 0;
            } else {
                run->initial_formed_ok = false;
                run->last_root_sort = 0;
            }
            return;
        }
        if (wr->sort && !wr->target_sort) {
            run->initial_formed_ok = false;
            run->last_root_sort = 0;
            return;
        }
    }
}

TcZipperRun *tc_zipper_run_new(TcTerms *terms, const ProgramView *program,
                               const TcInterpretation *how) {
    if (!terms || !program || !how) return NULL;
    TcZipperRun *run = calloc(1, sizeof(*run));
    if (!run) return NULL;
    run->terms = terms;
    run->program = *program;
    run->how = *how;
    run->collections = terms->collections;
    run->typed_rewrites = tc_typed_rewrites(program);
    if (program->rules > 0) {
        run->rule_mini = calloc(program->rules, sizeof(*run->rule_mini));
        if (!run->rule_mini) { free(run); return NULL; }
        run->rule_mini_count = program->rules;
    }
    run->reader = (TcTermReader){terms->readers, z_run_collected};
    terms->readers = &run->reader;
    return run;
}

void tc_zipper_run_free(TcZipperRun *run) {
    if (!run) return;
    TcTermReader **at = &run->terms->readers;
    while (*at && *at != &run->reader) at = &(*at)->next;
    if (*at == &run->reader) *at = run->reader.next;
    z_clear_bag_cache(run);
    free(run->bag_table);
    z_clear_subtree_cache(run);
    free(run->sub_table);
    z_clear_spine_deltas(run);
    free(run->spine_deltas);
    free_carrier_plans(&run->owned_left);
    free(run->rule_matches_unit);
    free(run->rule_mini);
    tc_binder_free(run->binder);
    z_arena_free(&run->best_arena);
    z_arena_free(&run->cand_arena);
    z_arena_free(&run->rot_arena);
    free(run->rot_moves);
    free(run->rot_order);
    free(run->dfs_frames);
    free(run->dfs_sels);
    free(run->lift_work);
    free(run);
}

TcDecision tc_zipper_run_step(TcZipperRun *run, TcTerm subject, TcSpelling subject_spelling,
                              bool rotating, uint64_t pick_turn, uint64_t *remaining,
                              bool *fallback, size_t *step_count,
                              TcTerm *winner, TcSpelling *winner_spelling) {
    if (fallback) *fallback = false;
    if (step_count) *step_count = 0;
    if (winner) *winner = 0;
    if (winner_spelling) *winner_spelling = 0;
    if (!run || !remaining || !fallback || !step_count || !winner || !winner_spelling)
        return TC_DECIDED_DECLINED;
    if (run->collections != run->terms->collections) {
        z_run_clear_term_caches(run);
        run->collections = run->terms->collections;
    }
    if (!subject || !tc_ground(run->terms, subject)) {
        *fallback = true;
        return TC_DECIDED_DECLINED;
    }
    TcDecision ust = z_ensure_unit_checks(run, remaining);
    if (ust != TC_DECIDED_ADMITTED) return ust;
    /* Subject-reduction formation guard: full tc_formed_at on initial q_0 once! */
    TcTerm sort = 0;
    if (run->initial_formed_ok && subject == run->last_root) {
        sort = run->last_root_sort;
    } else {
        if (!*remaining) return TC_DECIDED_INTERRUPTED;
        TcTerm declared = tc_formation_sort(run->terms, &run->program, subject, NULL, 0, remaining);
        if (!declared && !*remaining) return TC_DECIDED_INTERRUPTED;
        if (!declared && tc_passive_atom(run->terms, &run->program, subject)) {
            return TC_DECIDED_DECLINED;
        }
        sort = run->typed_rewrites ? declared : 0;
        if (sort) {
            TcDecision fst = tc_formed_at(run->terms, &run->program, subject, sort, remaining);
            if (fst == TC_DECIDED_DECLINED) {
                *fallback = true;
                return TC_DECIDED_DECLINED;
            }
            if (fst != TC_DECIDED_ADMITTED) return fst;
        }
        run->initial_formed_ok = true;
        run->last_root = subject;
        run->last_root_sort = sort;
    }
    TcSpelling root_sp = run->terms->spelling
        ? (subject_spelling ? subject_spelling : tc_spelling(run->terms, subject))
        : 0;
    run->step_rotating = rotating;
    run->step_fallback = false;
    run->step_oom = false;
    run->step_interrupted = false;
    run->cur_subject = subject;
    run->cur_subject_sp = root_sp;
    run->cur_root_sort = sort;
    run->has_best = false;
    z_arena_reset(&run->best_arena);
    z_arena_reset(&run->cand_arena);
    z_arena_reset(&run->rot_arena);
    run->rot_count = 0;
    run->scope_depth = 0;
    run->open_scope_count = 0;
    run->scope_hash = z_hash_scope(NULL, 0);
    TcDecision st = z_visit_node(run, subject, sort, 0, false, NULL, NULL, remaining);
    if (run->step_oom || st == TC_DECIDED_NO_MEMORY || run->terms->failed)
        return TC_DECIDED_NO_MEMORY;
    if (run->step_interrupted || st == TC_DECIDED_INTERRUPTED) return TC_DECIDED_INTERRUPTED;
    if (run->step_fallback) {
        *fallback = true;
        return TC_DECIDED_DECLINED;
    }
    if (!rotating) {
        if (!run->has_best) return TC_DECIDED_DECLINED; /* quiescent */
        TcDecision mst = z_materialize_winner(run, &run->best_arena, &run->best_move,
                                              subject, root_sp, winner, winner_spelling, remaining);
        if (mst == TC_DECIDED_DECLINED && run->step_fallback) {
            *fallback = true;
            *winner = 0;
            *winner_spelling = 0;
            return TC_DECIDED_DECLINED;
        }
        if (mst != TC_DECIDED_ADMITTED) {
            *winner = 0;
            *winner_spelling = 0;
            return mst;
        }
        *step_count = 1;
        z_update_root_after_step(run, &run->best_move, *winner);
        return TC_DECIDED_ADMITTED;
    }
    if (!run->rot_count) return TC_DECIDED_DECLINED; /* quiescent */
    size_t uniq = 0;
    if (!z_rot_sort_and_dedup(run, &uniq)) return TC_DECIDED_NO_MEMORY;
    if (!uniq) return TC_DECIDED_DECLINED;
    size_t pick = (size_t)(pick_turn % uniq);
    const TcZipperMove *chosen = &run->rot_moves[run->rot_order[pick]];
    TcDecision mst = z_materialize_winner(run, &run->rot_arena, chosen,
                                          subject, root_sp, winner, winner_spelling, remaining);
    if (mst == TC_DECIDED_DECLINED && run->step_fallback) {
        *fallback = true;
        *winner = 0;
        *winner_spelling = 0;
        return TC_DECIDED_DECLINED;
    }
    if (mst != TC_DECIDED_ADMITTED) {
        *winner = 0;
        *winner_spelling = 0;
        return mst;
    }
    *step_count = uniq;
    z_update_root_after_step(run, chosen, *winner);
    return TC_DECIDED_ADMITTED;
}
