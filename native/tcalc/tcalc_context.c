#include "tcalc_context.h"

#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_formation.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    TcTerm part;
    TcTerm replacement;
    TcEndpointSorts sorts;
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
} PartStore;

enum { PRODUCT_TERM, PRODUCT_SOURCE_SORT, PRODUCT_TARGET_SORT, PRODUCT_PREMISES };

typedef struct {
    PartStore *store;
    uint32_t premise;
    size_t next, count, capacity;
    TcPremiseAnswer *answers;
    TcStoreStatus end;
    bool keeps_bindings;
    TcTerm positions; /* selected presentation indices during replay */
} PartCursor;

typedef struct {
    TcOpenScope open;
    TcOpenScope local;
} PremiseScope;

typedef struct {
    TcTerm parent, dependent_sort;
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
static TcStoreStatus guard_answer(PartCursor *read, TcTerm subject, TcTerm proof);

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
    if (store->read && answer.proof < store->read->count && store->read->citation[answer.proof])
        answer.proof = store->read->citation[answer.proof];
    TcCollectionSearch search = {0};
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
        TcTerm statement = view ? tc_close_premise_scope(terms, view, scope.local) : 0;
        if (!statement) { status = TC_DECIDED_NO_MEMORY; break; }
        read->answers[read->count++] = (TcPremiseAnswer){.statement = statement, .proof = answer.proof};
    }
    tc_collection_search_free(&search);
    if (status == TC_DECIDED_DECLINED) return TC_STORE_READY;
    return status == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
}

static TcStoreStatus offer_transition(TcTerms *terms, PartCursor *read, TcTerm goal,
                                       TcPremiseAnswer answer, PremiseScope scope, uint64_t *remaining);
static TcStoreStatus step_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcPremiseRelation relation,
                                   const TcPremiseAnswer *provided, PremiseScope scope, uint64_t *remaining);
#include "tcalc_presentations.inc"

typedef struct {
    size_t request, count, index;
} FieldChoice;

/* The provider has already selected a tuple. Each of its fields can be
 * presented independently at the declared sort. The all-zero choice
 * is the original fact, which the caller offers directly. */
static TcStoreStatus present_tuple(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm fact,
                                   PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sorts = tc_item(terms, fact, 2), original = tc_item(terms, fact, 3);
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
        proof[1] = fact;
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
    }
    while (ready) {
        uint32_t at = width;
        while (--at && ++field[at].index == field[at].count) field[at].index = 0;
        if (!at) break;
        for (uint32_t i = 1; i < width; ++i) {
            if (!*remaining) { status = TC_STORE_INTERRUPTED; goto done; }
            --*remaining;
            TcPremiseAnswer answer = tc_premise_answer(terms, store->table, field[i].request,
                                                      field[i].index, scope.open);
            if (!answer.output || (proof && !answer.proof)) { status = TC_STORE_NO_MEMORY; goto done; }
            values[i] = answer.output;
            if (proof) proof[i + 1] = answer.proof;
        }
        TcTerm tuple = tc_expression(terms, values, width);
        TcTerm evidence = proof ? tc_expression(terms, proof, width + 1) : 0;
        if (!tuple || (proof && !evidence)) { status = TC_STORE_NO_MEMORY; goto done; }
        TcPremiseAnswer answer = {.statement = tc_relation_statement(terms, tc_item(terms, fact, 1), sorts, tuple),
                                  .proof = evidence};
        status = offer_answer(terms, read, goal, answer, 0, scope, remaining);
        if (status != TC_STORE_READY) goto done;
    }
done:
    free(field);
    free(values);
    free(proof);
    return status;
}

static TcStoreStatus relation_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm table,
                                       PremiseScope scope, uint64_t *remaining) {
    TcTerm name = tc_item(terms, goal, 1), sorts = tc_item(terms, goal, 2);
    TcTerm fact = tc_symbol(terms, "fact", 4);
    if (!fact) return TC_STORE_NO_MEMORY;
    for (uint32_t i = 3; i < tc_length(terms, table); ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
        TcTerm tuple = tc_item(terms, table, i);
        TcTerm parts[] = {fact, name, sorts, tuple};
        TcPremiseAnswer answer = {.statement = tc_relation_statement(terms, name, sorts, tuple),
                                  .proof = tc_expression(terms, parts, 4)};
        if (!answer.proof) return TC_STORE_NO_MEMORY;
        TcStoreStatus status = offer_answer(terms, read, goal, answer, 0, scope, remaining);
        if (status != TC_STORE_READY) return status;
        if (read->store->how->internal == TC_INTERNAL_EQUATIONAL && read->store->program->equations && read->store->table) {
            status = present_tuple(terms, read, goal, answer.proof, scope, remaining);
            if (status != TC_STORE_READY) return status;
        }
    }
    return TC_STORE_READY;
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
    TcTerm actual = tc_item(terms, answer.statement, 1);
    bool expects_pair = tc_form_head(terms, tc_item(terms, goal, 1), "sorts");
    if (tc_form_head(terms, actual, "sorts")) {
        if (!expects_pair) return TC_STORE_READY;
    } else if (expects_pair) {
        /* A pair of sort patterns can have equal instances. Keep both
         * ports visible to the matcher and leave the proof in its own form. */
        TcTerm fields[] = {tc_symbol(terms, "sorts", 5), actual, actual};
        TcTerm pair = tc_expression(terms, fields, 3);
        ContextFrame place = {.parent = answer.statement, .item = 1};
        answer.statement = pair ? fill(terms, &place, pair) : 0;
    }
    return offer_answer(terms, read, goal, answer, 0, scope, remaining);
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
        if (sorts != tc_item(terms, goal, 2) || tc_item(terms, statement, 1) != tc_item(terms, goal, 1))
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
    return statement == goal ? guard_answer(read, statement, proof) : TC_STORE_READY;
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
    if (!tc_form_head(terms, fact, "fact") || tc_length(terms, fact) != 4) return TC_STORE_END;
    TcTerm name = tc_item(terms, fact, 1), sorts = tc_item(terms, fact, 2), original = tc_item(terms, fact, 3);
    if (name != tc_item(terms, goal, 1) || sorts != tc_item(terms, goal, 2) ||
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
        if (!tc_decode_proof_goal(terms, claim, &eq) || eq.step || eq.sort != tc_item(terms, sorts, i) ||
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
        if (transition) return TC_STORE_END;
        statement = tc_relation_statement(terms, tc_item(terms, proof, 1),
                                           tc_item(terms, proof, 2), tc_item(terms, proof, 3));
    } else {
        if (!transition) return TC_STORE_END;
        TcTerm input = tc_item(terms, goal, 2);
        TcStoreStatus ready = premise_input(terms, read->store, &input, remaining);
        if (ready != TC_STORE_READY) return ready;
        TcTerm fields[4];
        TcTerm claim;
        if (relation == TC_REACHABILITY) {
            TcDecision status = tc_open_premise_proof(terms, proof, scope.open, &claim);
            if (status != TC_DECIDED_ADMITTED)
                return status == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
            TcGoal path;
            if (!tc_decode_proof_goal(terms, claim, &path) || !path.path) return TC_STORE_END;
            fields[0] = tc_item(terms, goal, 0);
            fields[1] = tc_item(terms, claim, 1);
            fields[2] = path.source;
            fields[3] = path.target;
        } else {
            TcStoreStatus status = cited_step(terms, proof, scope.open, &claim);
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
                                          TcRelationEndpoint output, TcTerm result, TcTerm proof,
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
    return offer_answer(terms, read, goal, (TcPremiseAnswer){.statement = statement, .proof = proof},
                        port, scope, remaining);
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
        status = cited_step(terms, proof, scope.open, &claim);
        if (status != TC_STORE_READY) goto done;
        if (!tc_decode_endpoint_sorts(terms, tc_item(terms, claim, 1), &source_sort, &target_sort) ||
            source_sort != input.sort || target_sort != output.sort || tc_item(terms, claim, 2) != request) {
            status = TC_STORE_END;
            goto done;
        }
        status = project_step_answer(terms, read, goal, fields, output, tc_item(terms, claim, 3), proof, scope, remaining);
    } else if (store->table) {
        size_t asked, count;
        status = tc_premise_request(terms, store->table, input.sort, request, scope.open, TC_STEP_EDGE,
                                    store->how->internal, &asked, &count);
        for (size_t i = 0; status == TC_STORE_READY && i < count; ++i) {
            TcPremiseAnswer answer = tc_premise_answer(terms, store->table, asked, i, scope.open);
            if (!answer.statement) { status = TC_STORE_NO_MEMORY; break; }
            if (answer.sort != output.sort) continue;
            status = project_step_answer(terms, read, goal, fields, output, tc_item(terms, answer.statement, 3),
                                          answer.proof, scope, remaining);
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
    if (tc_length(terms, sort) != 2 || !tc_builtin_collection_kind(terms, sort) ||
        !tc_length(terms, *value) || tc_item(terms, *value, 0) != sort) return TC_STORE_END;
    ProgramView algebra = *store->program;
    algebra.cancellation = (TcCancellation){0};
    TcDecision formed = tc_normalize_value(terms, *value, true, &algebra, value, remaining);
    if (formed == TC_DECIDED_ADMITTED)
        formed = tc_formed_in(terms, store->program, *value, sort, scope, remaining);
    if (formed == TC_DECIDED_ADMITTED) return TC_STORE_READY;
    if (formed == TC_DECIDED_DECLINED) return TC_STORE_END;
    return formed == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
}

static TcStoreStatus member_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     PremiseScope scope, uint64_t *remaining) {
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
    TcTerm carrier = read->store->read ? tc_close_premise_scope(terms, whole, scope.open) : 0;
    if (read->store->read && !carrier) return TC_STORE_NO_MEMORY;
    for (uint32_t i = first; i < end; ++i) {
        if (!*remaining) return TC_STORE_INTERRUPTED;
        --*remaining;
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

static TcStoreStatus guard_answer(PartCursor *read, TcTerm subject, TcTerm proof) {
    read->answers = malloc(sizeof(*read->answers));
    if (!read->answers) return TC_STORE_NO_MEMORY;
    read->answers[0] = (TcPremiseAnswer){.statement = subject, .proof = proof};
    read->capacity = read->count = 1;
    read->keeps_bindings = true;
    return TC_STORE_READY;
}

static TcStoreStatus freshness_answer(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                       PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    if (proof && (!tc_form_head(terms, proof, "fresh-proof") || tc_length(terms, proof) != 1))
        return TC_STORE_END;
    TcTerm sort = tc_item(terms, goal, 1), name = tc_item(terms, goal, 2), subject = tc_item(terms, goal, 3);
    TcStoreStatus status = premise_input(terms, store, &name, remaining);
    if (status != TC_STORE_READY) return status;
    if (!tc_form_head(terms, goal, "fresh-literal")) name = tc_free_name(terms, name);
    if (!name) return TC_STORE_END;
    status = premise_input(terms, store, &subject, remaining);
    if (status != TC_STORE_READY) return status;
    TcDecision fresh = tc_fresh_in(terms, store->program, name, subject, sort, scope.open, remaining);
    if (fresh == TC_DECIDED_DECLINED) return TC_STORE_END;
    if (fresh == TC_DECIDED_INTERRUPTED) return TC_STORE_INTERRUPTED;
    if (fresh != TC_DECIDED_ADMITTED) return TC_STORE_NO_MEMORY;
    if (store->witness && !proof) {
        TcTerm marker = tc_symbol(terms, "fresh-proof", 11);
        proof = tc_expression(terms, &marker, 1);
        if (!proof) return TC_STORE_NO_MEMORY;
    }
    return guard_answer(read, subject, proof);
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
    proof.term = &goal;
    proof.terms = 1;
    uint64_t count;
    return tc_find_firings_in_view(terms, &proof, 0, store->how, &ops, false, &count, remaining, NULL);
}

static TcStoreStatus each_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                   PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm sort = tc_item(terms, goal, 1), value = tc_item(terms, goal, 2), body = tc_item(terms, goal, 3);
    TcStoreStatus status = premise_collection(terms, store, sort, &value, scope.open, remaining);
    if (status != TC_STORE_READY) return status;
    if (tc_binder_tag(terms, body) != TC_BINDER_LAMBDA || tc_length(terms, body) != 2) return TC_STORE_END;
    uint32_t fields = tc_length(terms, value);
    if (proof && (!tc_form_head(terms, proof, "each-proof") || tc_length(terms, proof) != fields))
        return TC_STORE_END;
    uint32_t extra = store->read != NULL;
    if (extra && fields == UINT32_MAX) return TC_STORE_NO_MEMORY;
    TcBinder *binder = tc_binder_new(terms);
    TcTerm *evidence = store->witness ? calloc(fields + extra, sizeof(*evidence)) : NULL;
    if (!binder || (store->witness && !evidence)) {
        tc_binder_free(binder);
        free(evidence);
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
        TcTerm cited = proof ? tc_item(terms, proof, i) : 0;
        status = premise_answers(terms, &proposed, member, cited, scope.open, remaining);
        TcDecision matched = TC_DECIDED_DECLINED;
        for (size_t j = 0; status == TC_STORE_READY && j < proposed.count; ++j) {
            matched = proposed.keeps_bindings ? TC_DECIDED_ADMITTED :
                member_matches(terms, store, member, proposed.answers[j].statement, remaining);
            if (matched == TC_DECIDED_ADMITTED && evidence) evidence[i + extra] = proposed.answers[j].proof;
            if (matched != TC_DECIDED_DECLINED) break;
        }
        if (status == TC_STORE_READY && matched != TC_DECIDED_ADMITTED) {
            status = matched == TC_DECIDED_DECLINED ? proposed.end :
                matched == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
        }
        free(proposed.answers);
    }
    if (status == TC_STORE_READY) {
        TcTerm receipt = evidence ? tc_expression(terms, evidence, fields + extra) : proof;
        status = !evidence || receipt ? guard_answer(read, value, receipt) : TC_STORE_NO_MEMORY;
    }
    free(evidence);
    tc_binder_free(binder);
    return status;
}

static TcStoreStatus premise_answers_in(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                        PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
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
    if (!proof && store->program->proof_assumptions) {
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
    if (tc_form_head(terms, goal, "each") && tc_length(terms, goal) == 4)
        return each_answers(terms, read, goal, proof, scope, remaining);
    if (tc_length(terms, goal) == 4 &&
        (tc_form_head(terms, goal, "fresh") || tc_form_head(terms, goal, "fresh-literal")))
        return freshness_answer(terms, read, goal, proof, scope, remaining);
    if (tc_form_head(terms, goal, "relation") && tc_length(terms, goal) >= 3) {
        TcTerm table = tc_relation_table(terms, store->program, tc_item(terms, goal, 1), tc_item(terms, goal, 2));
        if (!table) {
            if (!proof && store->table) tc_premise_unresolved(store->table);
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

static TcStoreStatus step_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcPremiseRelation relation,
                                   const TcPremiseAnswer *provided, PremiseScope scope, uint64_t *remaining) {
    PartStore *store = read->store;
    TcTerm source_sort, target_sort;
    if (!tc_decode_endpoint_sorts(terms, tc_item(terms, goal, 1), &source_sort, &target_sort))
        return TC_STORE_END;
    TcTerm input = tc_item(terms, goal, 2);
    TcStoreStatus status = premise_input(terms, store, &input, remaining);
    if (status != TC_STORE_READY) return status;
    /* A substituted input can contain collection remainders. Demand the
     * assembled value. offer_transition matches it back against the written
     * pattern, retaining the witness of the actual recursive call. */
    ProgramView algebra = *store->program;
    algebra.cancellation = (TcCancellation){0};
    TcDecision assembled = tc_normalize_value(terms, input, true, &algebra, &input, remaining);
    if (assembled == TC_DECIDED_DECLINED) return TC_STORE_END;
    if (assembled != TC_DECIDED_ADMITTED)
        return assembled == TC_DECIDED_INTERRUPTED ? TC_STORE_INTERRUPTED : TC_STORE_NO_MEMORY;
    if (tc_ground(terms, source_sort)) {
        status = premise_input(terms, store, &source_sort, remaining);
        if (status != TC_STORE_READY) return status;
        source_sort = tc_sort_value(terms, source_sort);
    } else {
        source_sort = tc_formation_sort(terms, store->program, input, scope.open.name, scope.open.count);
        if (!source_sort) { tc_premise_unresolved(store->table); return TC_STORE_END; }
    }
    if (relation == TC_STEP_EDGE && store->how->internal == TC_INTERNAL_PRESENTED)
        return listed_steps(terms, read, goal, input, source_sort, target_sort, provided, scope, remaining);
    size_t request, count;
    if (relation == TC_STEP_EDGE && store->how->internal == TC_INTERNAL_EQUATIONAL && store->program->equations)
        relation = TC_MODULO_STEP;
    status = tc_premise_request(terms, store->table, source_sort, input, scope.open, relation,
                                store->how->internal, &request, &count);
    if (status != TC_STORE_READY) return status;
    for (size_t i = 0; i < count; ++i) {
        TcPremiseAnswer answer = tc_premise_answer(terms, store->table, request, i, scope.open);
        if (!answer.statement) return TC_STORE_NO_MEMORY;
        if (tc_ground(terms, target_sort) && !tc_has_binding(terms, target_sort) &&
            answer.sort != tc_sort_value(terms, target_sort)) continue;
        status = offer_transition(terms, read, goal, answer, scope, remaining);
        if (status != TC_STORE_READY) return status;
    }
    return TC_STORE_READY;
}

static TcStoreStatus premise_answers(TcTerms *terms, PartCursor *read, TcTerm goal, TcTerm proof,
                                     TcOpenScope ambient, uint64_t *remaining) {
    if (!tc_form_head(terms, goal, "scope"))
        return premise_answers_in(terms, read, goal, proof, (PremiseScope){.open = ambient}, remaining);
    TcSortEntry *names;
    size_t count;
    TcDecision fresh = tc_fresh_proof_scope(terms, goal, &names, &count);
    if (fresh != TC_DECIDED_ADMITTED) return fresh == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    if (count > *remaining) { free(names); return TC_STORE_INTERRUPTED; }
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
    };
    TcTerm body;
    TcDecision opening = tc_open_premise_proof(terms, goal, scope.local, &body);
    TcStoreStatus status = opening == TC_DECIDED_ADMITTED ? premise_answers_in(terms, read, body, proof, scope, remaining) :
        opening == TC_DECIDED_DECLINED ? TC_STORE_END : TC_STORE_NO_MEMORY;
    free(opened);
    return status;
}

TcStoreStatus tc_open_firing_cursor(const TcStoreOps *ops, TcTerms *terms, TcTerm goal,
                                    bool premises, uint32_t index, void **cursor, uint64_t *remaining,
                                    bool *keeps_bindings) {
    if (!premises) return ops->open(ops->store, terms, goal, cursor);
    PartCursor read = {.store = ops->store, .premise = index, .end = TC_STORE_END};
    TcTerm proof = read.store->replay ? tc_item(terms, read.store->replay, index + 1) : 0;
    TcStoreStatus status = premise_answers(terms, &read, goal, proof, read.store->scope, remaining);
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
        cursor->store->selected[cursor->premise] = cursor->answers[cursor->next];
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
    else if (occurrence >= 2 && occurrence - 2 < store->reads)
        *atom = store->selected[occurrence - 2].statement;
    else return TC_STORE_INVALIDATED;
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
        product[PRODUCT_SOURCE_SORT] = store->sorts.source;
        product[PRODUCT_TARGET_SORT] = store->sorts.target;
        for (uint32_t i = 0; i < store->reads; ++i) product[PRODUCT_PREMISES + i] = store->selected[i].proof;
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
    const ContextFrame *frames;
    TcOpenScope scope;
    const TcContextSelector *path;
    size_t depth;
    TcTerm sort, root_sort;
    TcPremiseTable *table;
    TcTerm premises;
    const TcProofRead *read;
} Focus;

static bool uses_sort_scheme(const TcTerms *terms, TcStoredRule rule) {
    return rule.sort && (!tc_ground(terms, rule.sort) || !tc_ground(terms, rule.target_sort) ||
                         tc_has_binding(terms, rule.sort) || tc_has_binding(terms, rule.target_sort));
}

static TcDecision instance_source(TcTerms *terms, const ProgramView *program, const Focus *focus,
                                  TcTerm value, TcEndpointSorts *sorts, bool nested,
                                  uint64_t *remaining) {
    sorts->source = tc_sort_value(terms, sorts->source);
    sorts->target = tc_sort_value(terms, sorts->target);
    if ((focus->sort && tc_sort_value(terms, focus->sort) != sorts->source) ||
        (nested && sorts->source != sorts->target)) return TC_DECIDED_DECLINED;
    return tc_formed_in(terms, program, value, sorts->source, focus->scope, remaining);
}

static TcDecision lift(TcTerms *terms, const ProgramView *program, const Focus *focus,
                       const TcCollectionCut *cut, TcTerm *value, uint64_t *remaining) {
    if (cut) {
        const TcTerm parts[] = {cut->head, cut->before, *value, cut->after};
        *value = tc_expression(terms, parts, sizeof(parts) / sizeof(*parts));
    }
    for (size_t i = focus->depth; *value && i; --i) {
        const ContextFrame *frame = &focus->frames[i - 1];
        *value = fill(terms, frame, *value);
        if (*value && frame->dependent_sort) {
            /* A new field may change the type of the fields that follow it. */
            TcDecision formed = tc_formed_in(terms, program, *value, frame->dependent_sort,
                                             (TcOpenScope){focus->scope.name, frame->openings}, remaining);
            if (formed != TC_DECIDED_ADMITTED) return formed;
        }
    }
    if (!*value) return TC_DECIDED_NO_MEMORY;
    return focus->depth || cut ? tc_normalize_value(terms, *value, false, program, value, remaining) : TC_DECIDED_ADMITTED;
}

/* A witness supplies both endpoints. Matching their pair checks one
 * assignment, even for a parameter that occurs only on the second side. */
static TcDecision match_equation(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                 const TcInterpretation *how, TcTerm left, TcTerm right,
                                 const Focus *focus, TcContextMoves **moves, uint64_t *remaining) {
    TcStoredRule equation = program->rule[rule];
    if (equation.takes != 1 || equation.makes != 1 || equation.reads || equation.tells || equation.check_count)
        return TC_DECIDED_DECLINED;
    TcTerm sort = focus->sort;
    bool scoped = uses_sort_scheme(terms, equation);
    if (!scoped && equation.sort) {
        if (!sort) sort = tc_formation_sort(terms, program, left, focus->scope.name, focus->scope.count);
        if (sort && equation.sort != sort) return TC_DECIDED_DECLINED;
    }
    TcTerm head = tc_private_name(terms);
    if (!head) return TC_DECIDED_NO_MEMORY;
    const TcTerm sides[] = {head, program->term[equation.terms], program->term[equation.terms + 1]};
    const TcTerm values[] = {head, left, right};
    TcTerm pattern = tc_expression(terms, sides, 3), subject = tc_expression(terms, values, 3);
    if (!pattern || !subject) return TC_DECIDED_NO_MEMORY;
    TcStoredRule checking = {.takes = 1, .locals = equation.locals,
                             .sort = equation.sort, .target_sort = equation.target_sort};
    ProgramView proof = *program;
    proof.rule = &checking;
    proof.rules = 1;
    proof.term = &pattern;
    proof.terms = 1;
    PartStore store = {.checking = true};
    TcStoreOps ops = {.store = &store, .open = part_open, .next = part_next, .close = part_close,
                      .import = part_import, .commit = part_commit};
    TcCollectionSearch search = {0};
    TcDecision status;
    bool incomplete = false;
    while ((status = tc_collection_next(terms, &search, pattern, subject, program, focus->scope.name,
                                        focus->scope.count, &store.part, remaining)) == TC_DECIDED_ADMITTED) {
        uint64_t count;
        status = tc_find_firings_in_view(terms, &proof, 0, how, &ops, false, &count, remaining,
                                          scoped ? &store.sorts : NULL);
        if (status == TC_DECIDED_DECLINED) continue;
        if (status != TC_DECIDED_ADMITTED) break;
        if (search.needs_formation || (!scoped && equation.sort && !sort)) { incomplete = true; continue; }
        if (scoped) {
            status = instance_source(terms, program, focus, left, &store.sorts, true, remaining);
            if (status == TC_DECIDED_ADMITTED)
                status = tc_formed_in(terms, program, right, store.sorts.target, focus->scope, remaining);
            if (status == TC_DECIDED_DECLINED) continue;
            if (status != TC_DECIDED_ADMITTED) break;
        }
        status = lift(terms, program, focus, NULL, &right, remaining);
        if (status == TC_DECIDED_ADMITTED &&
            !tc_record_move(moves, (TcContextMove){.value = right, .rule = rule, .depth = focus->depth,
                                                 .sort = focus->root_sort}, focus->path))
            status = TC_DECIDED_NO_MEMORY;
        break;
    }
    tc_collection_search_free(&search);
    return incomplete && status == TC_DECIDED_DECLINED ? TC_DECIDED_INTERRUPTED : status;
}

static TcDecision contract_part(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                const TcInterpretation *how, TcTerm part, const TcCollectionCut *cut,
                                const Focus *focus,
                                TcContextMoves **moves, uint64_t *remaining) {
    TcStoredRule schema = program->rule[rule];
    TcTerm rule_sort = schema.sort;
    bool scoped = uses_sort_scheme(terms, schema);
    bool nested = focus->depth || cut;
    bool changes_sort = !scoped && schema.target_sort != rule_sort;
    if (changes_sort && nested) return TC_DECIDED_DECLINED;
    TcTerm sort = focus->sort;
    if (!scoped && rule_sort) {
        if (!sort) sort = tc_formation_sort(terms, program, part, focus->scope.name, focus->scope.count);
        if (sort && rule_sort != sort) return TC_DECIDED_DECLINED;
    }
    TcCollectionSearch search = {0};
    PartStore store = {.reads = schema.reads, .program = program, .table = focus->table,
                       .scope = focus->scope, .replay = focus->premises, .how = how, .locals = schema.locals,
                       .sorts = {schema.sort, schema.target_sort},
                       .witness = (*moves)->witness, .read = focus->read};
    if (store.reads) {
        store.selected = calloc(store.reads, sizeof(*store.selected));
        if (!store.selected) return TC_DECIDED_NO_MEMORY;
    }
    TcStoreOps ops = {.store = &store, .open = part_open, .next = part_next, .close = part_close,
                      .import = part_import, .commit = part_commit};
    TcTerm pattern = program->term[schema.terms];
    TcDecision decision;
    bool incomplete = false;
    bool checked_input = !changes_sort;
    size_t before = (*moves)->count;
    while ((decision = tc_collection_next(terms, &search, pattern, part, program, focus->scope.name,
                                          focus->scope.count, &store.part, remaining))
           == TC_DECIDED_ADMITTED) {
        uint64_t count;
        store.produced = 0;
        decision = tc_find_firings_in_view(terms, program, rule, how, &ops, store.reads != 0,
                                            &count, remaining, scoped ? &store.sorts : NULL);
        if (decision == TC_DECIDED_DECLINED || decision == TC_DECIDED_STORE_REFUSED) continue;
        if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_INTERRUPTED) break;
        if (decision == TC_DECIDED_INTERRUPTED) incomplete = true;
        if (search.needs_formation || (!scoped && rule_sort && !sort)) { decision = TC_DECIDED_INTERRUPTED; break; }
        size_t produced = store.reads ? store.produced : (size_t)count;
        if (produced && !checked_input) {
            decision = tc_formed_in(terms, program, part, rule_sort, focus->scope, remaining);
            if (decision != TC_DECIDED_ADMITTED) break;
            checked_input = true;
        }
        for (size_t i = 0; i < produced; ++i) {
            TcTerm *product = store.reads ? store.products + i * ((size_t)store.reads + PRODUCT_PREMISES) : NULL;
            TcTerm replacement = product ? product[PRODUCT_TERM] : store.replacement;
            if (!tc_ground(terms, replacement)) { incomplete = true; continue; }
            TcEndpointSorts instance = product ?
                (TcEndpointSorts){product[PRODUCT_SOURCE_SORT], product[PRODUCT_TARGET_SORT]} : store.sorts;
            if (scoped) {
                decision = instance_source(terms, program, focus, part, &instance, nested, remaining);
                if (decision == TC_DECIDED_DECLINED) continue;
                if (decision != TC_DECIDED_ADMITTED) break;
            }
            TcTerm value;
            decision = tc_normalize_value(terms, replacement, true, program, &value, remaining);
            if (decision == TC_DECIDED_DECLINED) continue;
            if (decision != TC_DECIDED_ADMITTED) break;
            if (instance.target) {
                decision = tc_formed_in(terms, program, value, instance.target, focus->scope, remaining);
                if (decision == TC_DECIDED_DECLINED) continue;
                if (decision != TC_DECIDED_ADMITTED) break;
            }
            decision = lift(terms, program, focus, cut, &value, remaining);
            if (decision == TC_DECIDED_DECLINED) continue;
            if (decision != TC_DECIDED_ADMITTED) break;
            TcTerm premises = 0;
            if (product && (*moves)->witness) {
                TcTerm *evidence = product + PRODUCT_PREMISES - 1;
                evidence[0] = tc_symbol(terms, "premises", 8);
                premises = tc_expression(terms, evidence, store.reads + 1);
                if (!premises) { decision = TC_DECIDED_NO_MEMORY; break; }
            }
            TcContextMove move = {.value = value, .instance = replacement,
                                  .rule = rule, .depth = focus->depth, .premises = premises,
                                  .cut = cut ? cut->selection : 0,
                                  .sort = nested ? focus->root_sort : instance.target,
                                  .formed = !nested && instance.target};
            if (!tc_record_move(moves, move, focus->path)) { decision = TC_DECIDED_NO_MEMORY; break; }
        }
        if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) break;
    }
    if (incomplete && (decision == TC_DECIDED_DECLINED || decision == TC_DECIDED_ADMITTED))
        decision = TC_DECIDED_INTERRUPTED;
    if (decision == TC_DECIDED_DECLINED && (*moves)->count > before) decision = TC_DECIDED_ADMITTED;
    free(store.products);
    free(store.selected);
    tc_collection_search_free(&search);
    return decision;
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

static bool cut_allowed(const TcTerms *terms, const ProgramView *program, const TcCollectionLaw *law,
                        const TcCollectionCut *cut, bool equational) {
    if (equational || law->kind != TC_VECTOR) return true;
    uint32_t start = tc_length(terms, cut->before) - 1;
    for (size_t i = 0; i < program->ports; ++i) {
        TcContextPort p = program->port[i];
        if (!p.equational && p.head == law->head && !p.body && fits_port(p.port, start, law))
            return true;
    }
    return false;
}

static TcDecision contract_at(TcTerms *terms, const ProgramView *program, uint32_t rule,
                              const TcInterpretation *how, TcTerm subject, const TcContextSelector *ports,
                              size_t depth, bool search_cuts, TcTerm selection, bool written_place,
                              TcTerm sort, TcTerm other,
                              TcPremiseTable *table, TcTerm premises, TcOpenScope scope,
                              const TcProofRead *read, TcContextMoves **moves, uint64_t *remaining) {
    if (!subject || (depth && !ports)) return TC_DECIDED_DECLINED;
    if (!tc_ground(terms, subject)) return TC_DECIDED_INTERRUPTED;
    ContextFrame small[8];
    TcSortEntry local_sorts[8];
    if (depth > SIZE_MAX - scope.count) return TC_DECIDED_NO_MEMORY;
    ContextFrame *frames = depth <= 8 ? small : calloc(depth, sizeof(*frames));
    if (!frames) return TC_DECIDED_NO_MEMORY;
    size_t capacity = depth + scope.count;
    TcSortEntry *opened = capacity <= 8 ? local_sorts : calloc(capacity, sizeof(*opened));
    if (!opened) { if (frames != small) free(frames); return TC_DECIDED_NO_MEMORY; }
    size_t openings = scope.count;
    if (openings) memcpy(opened, scope.name, openings * sizeof(*opened));
    TcBinder *binder = NULL;
    TcTerm part = subject;
    TcTerm root_sort = sort;
    TcDecision decision = TC_DECIDED_DECLINED;
    size_t before = (*moves)->count;
    for (size_t i = 0; i < depth; ++i) {
        if (!*remaining) { decision = TC_DECIDED_INTERRUPTED; goto done; }
        --*remaining;
        if (tc_kind(terms, part) != TC_EXPRESSION) goto done;
        uint32_t count = tc_length(terms, part);
        if (count < 2 || ports[i].port >= count - 1) goto done;
        uint32_t item = ports[i].port + 1;
        TcBinderTag kind = tc_binder_tag(terms, part);
        if (kind != TC_SYNTAX && kind != TC_BINDER_LAMBDA) goto done;
        if (kind == TC_BINDER_LAMBDA && count != 2) goto done;
        frames[i] = (ContextFrame){.parent = part, .item = item, .keep = ports[i].keep};
        TcTerm parent_head = tc_item(terms, part, 0);
        if (other) {
            if (tc_kind(terms, other) != TC_EXPRESSION || tc_length(terms, other) != count ||
                tc_item(terms, other, 0) != parent_head) goto done;
            other = tc_item(terms, other, item);
        }
        part = tc_item(terms, part, item);
        if (kind == TC_BINDER_LAMBDA) {
            if (!binder) binder = tc_binder_new(terms);
            TcTerm variable = binder ? tc_private_name(terms) : 0;
            frames[i].variable = variable;
            part = variable ? tc_binder_substitute(binder, part, variable) : 0;
            if (!part) { decision = TC_DECIDED_NO_MEMORY; goto done; }
            if (other) {
                other = tc_binder_substitute(binder, other, variable);
                if (!other) { decision = TC_DECIDED_NO_MEMORY; goto done; }
            }
            TcTerm domain = 0, range = 0;
            TcDecision type = tc_function_scope(terms, &binder, sort, variable, &domain, &range);
            if (type == TC_DECIDED_DECLINED)
                domain = i ? opening_sort(terms, program, &frames[i - 1]) : 0;
            else if (type != TC_DECIDED_ADMITTED) { decision = type; goto done; }
            if (domain) opened[openings++] = (TcSortEntry){variable, domain};
            sort = range;
        } else {
            const TcConstructor *constructor = tc_constructor(program, parent_head);
            if (constructor && constructor->dependent) {
                ContextFrame *frame = &frames[i];
                frame->openings = openings;
                decision = tc_constructor_type_at(terms, constructor, frame->parent,
                                                  constructor->fields, &frame->dependent_sort);
                if (decision != TC_DECIDED_ADMITTED) goto done;
                decision = tc_formed_in(terms, program, frame->parent, frame->dependent_sort,
                                        (TcOpenScope){opened, openings}, remaining);
                if (decision != TC_DECIDED_ADMITTED) goto done;
                decision = tc_constructor_type_at(terms, constructor, frame->parent, ports[i].port, &sort);
                if (decision != TC_DECIDED_ADMITTED) goto done;
            } else {
                const TcContextPort *field = tc_port(program, parent_head, ports[i].port, true);
                sort = field ? field->sort : tc_element_sort(terms, program, parent_head);
            }
        }
    }
    /* A supplied representative gives the coordinates of a cut before
     * normalization. The selected subterm is still matched in normal form. */
    if (!written_place || !selection) {
        decision = tc_normalize_value(terms, part, false, program, &part, remaining);
        if (decision != TC_DECIDED_ADMITTED) goto done;
    }
    Focus focus = {.frames = frames, .scope = {opened, openings}, .path = ports, .depth = depth,
                   .sort = sort, .root_sort = root_sort, .table = table, .premises = premises, .read = read};
    bool equational = program->rule[rule].direction != TC_REWRITE;
    const TcCollectionLaw *law = search_cuts || selection ? contextual_carrier(terms, program, part, equational) : NULL;
    if (selection) {
        TcCollectionCut cut;
        decision = law ? tc_collection_cut_at(terms, part, law, selection, &cut, remaining) : TC_DECIDED_DECLINED;
        if (decision == TC_DECIDED_ADMITTED && !cut_allowed(terms, program, law, &cut, equational))
            decision = TC_DECIDED_DECLINED;
        if (decision == TC_DECIDED_ADMITTED && written_place)
            decision = tc_normalize_value(terms, cut.part, false, program, &cut.part, remaining);
        if (decision == TC_DECIDED_ADMITTED)
            decision = contract_part(terms, program, rule, how, cut.part, &cut, &focus, moves, remaining);
        goto done;
    }
    if (other) {
        decision = tc_normalize_value(terms, other, false, program, &other, remaining);
        if (decision == TC_DECIDED_ADMITTED)
            decision = match_equation(terms, program, rule, how, part, other, &focus, moves, remaining);
        goto done;
    }
    decision = contract_part(terms, program, rule, how, part, NULL, &focus, moves, remaining);
    if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) goto done;
    if (law) {
        TcCollectionSearch search = {0};
        TcCollectionCut cut;
        while ((decision = tc_collection_cut_next(terms, &search, part, law, (*moves)->witness,
                                                   &cut, remaining)) == TC_DECIDED_ADMITTED) {
            if (!cut_allowed(terms, program, law, &cut, equational)) continue;
            decision = contract_part(terms, program, rule, how, cut.part, &cut, &focus, moves, remaining);
            if (decision != TC_DECIDED_ADMITTED && decision != TC_DECIDED_DECLINED) break;
        }
        tc_collection_search_free(&search);
    }
    if (decision == TC_DECIDED_DECLINED && (*moves)->count > before) decision = TC_DECIDED_ADMITTED;
done:
    tc_binder_free(binder);
    if (opened != local_sorts) free(opened);
    if (frames != small) free(frames);
    return decision;
}

static TcDecision contract_one(TcTerms *terms, const ProgramView *program, uint32_t rule,
                               const TcInterpretation *how, TcTerm subject, const TcContextSelector *path,
                               size_t depth, TcTerm premises, TcContextMove *result, uint64_t *remaining) {
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (!moves) return TC_DECIDED_NO_MEMORY;
    TcDecision status = contract_at(terms, program, rule, how, subject, path, depth, false, 0, false, 0, 0,
                                    NULL, premises, (TcOpenScope){0}, NULL, &moves, remaining);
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
    if (schema.sort && !uses_sort_scheme(terms, schema)) {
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

bool tc_contextual_move(const TcContextMoves *moves, size_t index, TcTerm *value) {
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
                          uint32_t item, bool equational, bool parent_open, bool *opens_body) {
    TcTerm head = tc_item(terms, parent, 0), child = tc_item(terms, parent, item);
    bool binder = tc_binder_tag(terms, child) == TC_BINDER_LAMBDA && tc_length(terms, child) == 2;
    bool named = permits(program, head, item - 1, binder, equational, opens_body);
    if (equational) {
        const TcConstructor *constructor = tc_constructor(program, head);
        if ((constructor && constructor->dependent) || tc_element_sort(terms, program, head) ||
            (item == 1 && tc_binder_tag(terms, parent) == TC_BINDER_LAMBDA)) named = true;
    }
    bool allowed = named || parent_open;
    if (equational && allowed && binder) *opens_body = true;
    return allowed;
}

static bool can_keep(const TcTerms *terms, const ProgramView *program, TcTerm parent) {
    TcTerm head = tc_item(terms, parent, 0);
    const TcCollectionLaw *law = tc_collection_law(program->collection, program->collections, head);
    return (law ? law->kind : tc_builtin_collection_kind(terms, head)) == TC_SET;
}

TcDecision tc_replay_move(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm source, TcTerm sort, TcTerm written, TcTerm target, TcTerm target_sort,
                          TcDirection direction, TcTerm label,
                          const TcContextSelector *path, size_t depth, TcTerm cut, TcTerm premises,
                          TcOpenScope scope, const TcProofRead *read, bool written_place,
                          TcTerm *edge, uint64_t *remaining) {
    bool equational = direction != TC_REWRITE, open = false;
    TcInterpretation local = *how;
    if (equational) local.internal = TC_INTERNAL_PRESENTATION;
    TcTerm at = source;
    for (size_t i = 0; i < depth; ++i) {
        uint32_t port = path[i].port;
        if (tc_kind(terms, at) != TC_EXPRESSION || !tc_length(terms, at) || port >= tc_length(terms, at) - 1 ||
            (path[i].keep && !can_keep(terms, program, at)) ||
            !child_allowed(terms, program, at, port + 1, equational, open, &open)) return TC_DECIDED_DECLINED;
        at = tc_item(terms, at, port + 1);
    }
    if (open && !equational) return TC_DECIDED_DECLINED;
    TcKind label_kind = tc_kind(terms, label);
    if (label_kind != TC_SYMBOL && label_kind != TC_STRING) return TC_DECIDED_DECLINED;
    bool incomplete = false;
    for (uint32_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        const char *declared = program->name + rule.name;
        /* Matching an instance can extend the string arena. */
        size_t length;
        const char *name = tc_bytes(terms, label, &length);
        if (rule.direction != direction || strlen(declared) != length || memcmp(declared, name, length)) continue;
        if (rule.reads != (premises ? tc_length(terms, premises) - 1 : 0)) continue;
        for (TcTerm other = equational && !cut && !rule.reads ? written : 0;; other = 0) {
            TcContextMoves *moves = calloc(1, sizeof(*moves));
            if (!moves) return TC_DECIDED_NO_MEMORY;
            moves->witness = read != NULL;
            TcDecision status = contract_at(terms, program, i, &local, source, path, depth, false, cut,
                                            written_place, sort, other, NULL, premises, scope, read, &moves, remaining);
            for (size_t j = 0; j < moves->count; ++j) {
                TcContextMove move = moves->move[j];
                if (move.value != target || (move.sort && move.sort != target_sort)) continue;
                if (edge) *edge = tc_witness_edge(terms, program, move, tc_move_place(moves, move));
                tc_contextual_free(moves);
                return edge && !*edge ? TC_DECIDED_NO_MEMORY : TC_DECIDED_ADMITTED;
            }
            tc_contextual_free(moves);
            if (status == TC_DECIDED_INTERRUPTED) incomplete = true;
            else if (status != TC_DECIDED_ADMITTED && status != TC_DECIDED_DECLINED) return status;
            if (!other) break;
        }
    }
    return incomplete ? TC_DECIDED_INTERRUPTED : TC_DECIDED_DECLINED;
}

TcContextMoves *tc_contextual_moves(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, uint64_t *remaining) {
    /* A raw presentation can declare partial sorts for carrier selection.
     * The typed observer checks the whole subject in a sorted presentation. */
    bool typed = false;
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (!rule.contextual || rule.direction != TC_REWRITE) continue;
        if (!rule.sort) { typed = false; break; }
        typed = true;
    }
    TcTerm sort = typed ? tc_formation_sort(terms, program, subject, NULL, 0) : 0;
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
    for (size_t i = 0; i < program->rules; ++i) {
        TcStoredRule rule = program->rule[i];
        if (rule.contextual && rule.reads && (rule.direction != TC_REWRITE) == equational)
            return tc_derive_moves(terms, program, how, subject, sort,
                                   equational ? TC_EQUATION_EDGE : TC_STEP_EDGE, witness, remaining);
    }
    return tc_labeled_moves_in(terms, program, how, subject, sort, equational, witness, NULL, (TcOpenScope){0}, remaining);
}

TcContextMoves *tc_labeled_moves_in(TcTerms *terms, const ProgramView *program,
                                    const TcInterpretation *how, TcTerm subject, TcTerm sort,
                                    bool equational, bool witness, TcPremiseTable *table,
                                    TcOpenScope scope, uint64_t *remaining) {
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
                for (uint32_t rule = 0; rule < program->rules; ++rule) {
                    if (!program->rule[rule].contextual ||
                        (program->rule[rule].direction != TC_REWRITE) != equational) continue;
                    TcDecision fired = contract_at(terms, program, rule, how, subject,
                                                    path, depth, true, 0, false, sort, 0, table, 0,
                                                    scope, NULL, &moves, remaining);
                    if (fired == TC_DECIDED_DECLINED || fired == TC_DECIDED_STORE_REFUSED) continue;
                    if (fired == TC_DECIDED_INTERRUPTED && *remaining) { incomplete = true; continue; }
                    if (fired != TC_DECIDED_ADMITTED) { status = fired; goto done; }
                    status = TC_DECIDED_ADMITTED;
                }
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
            if (child_allowed(terms, program, frame->part, item, equational, frame->opens_body, &opens_body)) {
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
