#include "tcalc_context.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_conclusions.h"
#include "tcalc_derivation.h"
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
 * of a call. The premise never says that it has offered them all. */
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
    status = premise_input(terms, store, &subject, remaining);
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
    if (head == program->cancellation.outer) return 0;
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
    return applied ? (TcHead){true, head, node->length - 1, (size_t)node->start + 1} :
        (TcHead){true, term, TC_WHOLE_TERM, 0};
}

static void free_left_sides(void *left) { tc_conclusions_free(left); }

/* A question does not change the rules, so a view of them keeps their index
 * as constant. Null for a view with other rules, and while memory is refused. */
static const TcRuleIndex *rule_index(const TcTerms *terms, const ProgramView *program) {
    TcRuleIndex *index = (TcRuleIndex *)program->index;
    if (!index) return NULL;
    index->program = program;
    TcTerm law = index->law;
    if (index->left && index->rules == program->rules && index->collections == program->collections &&
        index->cancelled == law) return index;
    if (index->left) index->free_left(index->left);
    free(index->open);
    TcConclusions *left = tc_conclusions_new(terms, rule_head, index, true);
    bool *open = left ? calloc(program->rules + 1, sizeof(*open)) : NULL;
    *index = (TcRuleIndex){.left = left, .free_left = free_left_sides, .open = open, .rules = program->rules,
                           .collections = program->collections, .law = law, .cancelled = law, .program = program};
    bool ok = open;
    for (size_t i = 0; ok && i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (!rule.contextual) continue;
        bool equational = rule.direction != TC_REWRITE;
        TcTerm pattern = rule.takes ? program->term[rule.terms] : 0;
        index->any[equational] = true;
        index->premised[equational] |= rule.reads != 0;
        open[i] = !pattern || !rule_head(index, terms, pattern, false).given;
        ok = tc_conclusions_add(left, equational, pattern, i + 1);
    }
    if (ok) return index;
    tc_conclusions_free(left);
    free(open);
    *index = (TcRuleIndex){.law = law};
    return NULL;
}

static RulesAt rules_at(const TcTerms *terms, const ProgramView *program, TcTerm part, bool equational) {
    RulesAt rules = {.program = program, .index = rule_index(terms, program), .equational = equational};
    if (rules.index) rules.number = tc_conclusions_for(rules.index->left, equational, part, &rules.count);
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
                                         pattern, tc_spelling(terms, pattern), goal, goal, read.previous);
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
    TcTerm small[8];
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
    if (!port || !port->sort || tc_length(terms, port->sort) != 3 ||
        !tc_form_head(terms, port->sort, "Arrow")) return UINT32_MAX;
    TcTerm type = tc_item(terms, port->sort, 1);
    uint32_t n = 0;
    while (tc_form_head(terms, type, "Arrow") && tc_length(terms, type) == 3) {
        ++n;
        type = tc_item(terms, type, 2);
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
                               size_t depth, TcTerm premises, TcContextMove *result, uint64_t *remaining) {
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) return TC_DECIDED_NO_MEMORY;
    TcDecision status = contract_at(terms, program, rule, how, subject, path, depth, false, 0, false, 0, 0,
                                    TC_DECLARED_PLACES, NULL, premises, (TcOpenScope){0}, NULL, &moves, remaining);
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
    return contract_one(terms, program, rule, how, subject, NULL, 0, premises, result, remaining);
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
    TcDecision status = contract_one(terms, program, rule, how, subject, path, depth, 0, &selected, remaining);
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
    TcTerm head = tc_kind(terms, term) == TC_EXPRESSION && tc_length(terms, term) ?
                  tc_item(terms, term, 0) : term;
    TcKind kind = tc_kind(terms, head);
    if ((kind != TC_SYMBOL && kind != TC_STRING && kind != TC_INTEGER) ||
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

TcContextMoves *tc_state_moves(TcTerms *terms, const ProgramView *program,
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
            if (moves) moves->status = status == TC_DECIDED_DECLINED ? TC_DECIDED_INTERRUPTED : status;
            return moves;
        }
    }
    return tc_labeled_moves(terms, program, how, subject, sort, false, false, remaining);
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
