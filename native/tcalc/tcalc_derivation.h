#ifndef CETTA_TCALC_DERIVATION_H
#define CETTA_TCALC_DERIVATION_H

#include "tcalc_context.h"

/* Conditions of a law may use any conversion with a finite derivation.
 * The outer observer controls only how an ordinary rewrite reads calls. */
static inline TcInternalPolicy tc_premise_policy(TcInternalPolicy outer, bool equation) {
    return equation ? TC_INTERNAL_EQUATIONAL : outer;
}

typedef struct {
    TcTerm statement;
    TcTerm proof;
    TcTerm output;
    TcTerm sort;
    uint32_t height; /* maximum nesting of step and equation instances */
    uint32_t spelling;
} TcPremiseAnswer;

/* A relation guard can read a declared judgment at its actual scope.
 * Search borrows a finite set of replies. Replay sees only the ordered
 * children of this particular proof. */
typedef struct TcJudgmentPremises {
    void *state;
    struct tr_ctx *context; /* declaration's ordinary argument representation */
    TcDecision (*request)(void *state, TcTerm goal, TcTerm *input);
    TcDecision (*ask)(void *state, TcTerm input, TcOpenScope scope, uint32_t names,
                      TcPremiseAnswer **items, size_t *count, uint64_t *remaining);
    TcTerm *children;
    size_t count;
} TcJudgmentPremises;

TcTerm tc_judgment_premise(const TcTerms *terms, const ProgramView *program, TcTerm citation);

typedef struct {
    TcTerm form, sort, head;
    uint32_t first, count;
} TcRelationEndpoint;

bool tc_relation_endpoint(const TcTerms *terms, TcTerm form, TcRelationEndpoint *endpoint);
uint32_t tc_relation_position(const TcTerms *terms, TcRelationEndpoint endpoint, uint32_t field);

bool tc_form_head(const TcTerms *terms, TcTerm form, const char *name);
TcTerm tc_proof_assumption(const TcTerms *terms, const ProgramView *program, TcTerm citation);
TcTerm tc_encode_endpoint_sorts(TcTerms *terms, TcTerm source, TcTerm target);
bool tc_decode_endpoint_sorts(TcTerms *terms, TcTerm pair, TcTerm *source, TcTerm *target);
TcTerm tc_endpoint_form(TcTerms *terms, TcTerm annotation);
TcDecision tc_endpoint_view(TcTerms *terms, TcTerm annotation, TcTerm pattern, TcNullaryValue value, TcTerm *view);
TcTerm tc_sort_annotation(TcTerms *terms, TcTerm form);
TcTerm tc_annotated_form(TcTerms *terms, TcTerm form);
TcTerm tc_private_name(TcTerms *terms);
bool tc_is_private_name(const TcTerms *terms, TcTerm name);
TcTerm tc_close_premise_scope(TcTerms *terms, TcTerm term, TcOpenScope scope);
TcTerm tc_close_opened_scope(TcTerms *terms, TcTerm term, TcTerm sorts, TcOpenScope scope);
TcTerm tc_close_telescope(TcTerms *terms, TcOpenScope scope, TcTerm tail);
TcDecision tc_open_premise_proof(TcTerms *terms, TcTerm proof, TcOpenScope scope, TcTerm *claim);
TcDecision tc_fresh_proof_scope(TcTerms *terms, TcTerm proof, TcSortEntry **names, size_t *count);
TcTerm tc_relation_table(TcTerms *terms, const ProgramView *program, TcTerm name, TcTerm sorts);
TcTerm tc_relation_statement(TcTerms *terms, TcTerm name, TcTerm sorts, TcTerm tuple);
TcDecision tc_check_relation_fact(TcTerms *terms, const ProgramView *program, TcTerm fact, uint64_t *remaining);
TcTerm tc_witness_edge(TcTerms *terms, const ProgramView *program,
                        TcContextMove move, const TcContextSelector *place);

typedef enum {
    TC_STEP_EDGE,
    TC_EQUATION_EDGE,
    TC_EDGE_RELATIONS,
    TC_REACHABILITY = TC_EDGE_RELATIONS,
    TC_MODULO_STEP,
    TC_EQUIVALENCE
} TcPremiseRelation;
bool tc_transition_premise(const TcTerms *terms, TcTerm form, TcPremiseRelation *relation);

TcContextMoves *tc_derive_moves(TcTerms *terms, const ProgramView *program,
                                const TcInterpretation *how, TcTerm source, TcTerm sort,
                                TcPremiseRelation relation, bool witness, uint64_t *remaining);
typedef struct {
    TcDecision status;
    bool ready, pending;
} TcPremiseRound;

/* The ordinal of a term is independent of its use. A slot can be empty
 * at one sort or scope and contribute to another, including as a child. */
typedef struct TcTermSupply TcTermSupply;
TcDecision tc_term_in_scope(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                            size_t rank, TcTerm sort, bool contextual, bool projected, TcOpenScope scope,
                            TcTerm *value, uint64_t *remaining);
TcDecision tc_endpoint_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                                  TcTerm sort, TcOpenScope scope, bool *reduces, uint64_t *remaining);
TcDecision tc_question_atoms(TcTerms *terms, const ProgramView *program, unsigned literals,
                             TcTerm *values, uint64_t *remaining);
TcDecision tc_inhabitant(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                         TcOpenScope scope, TcTerm sort, TcTerm *value, uint64_t *remaining);
TcDecision tc_inhabitant_formed(TcTerms *terms, const ProgramView *program, TcTerm value,
                                TcTerm sort, TcOpenScope scope, uint64_t *remaining);
void tc_term_supply_free(TcTermSupply *supply);
TcDecision tc_term_at(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                       size_t rank, TcTerm sort, bool contextual, TcTerm *value, uint64_t *remaining);
TcDecision tc_term_prefix(TcTerms *terms, const ProgramView *program, TcTermSupply **supply,
                          TcOpenScope scope, TcTerm goal, TcTerm later,
                          size_t count, TcTerm **values, uint64_t *remaining);
TcStoreStatus tc_premise_values(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                TcOpenScope scope, TcTerm goal, TcTerm later,
                                TcTerm **values, size_t *count, uint64_t *remaining);
TcPremiseTable *tc_premise_table_new(const TcTerms *terms, const ProgramView *program);
void tc_premise_table_free(TcPremiseTable *table);
TcPremiseRound tc_premise_round(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                                 TcPremiseTable *table, bool witness, TcContextMoves **first, uint64_t *remaining);
/* WANTED is what the one step asked for has to make. Zero asks for
 * every step. A request with a wanted result may leave out others. */
TcStoreStatus tc_request_at(TcTerms *terms, TcPremiseTable *table, TcTerm sort, TcTerm source, TcTerm wanted,
                            TcOpenScope scope, TcPremiseRelation relation, TcInternalPolicy internal,
                            TcPlaces places, uint32_t spelling, size_t *request, size_t *answers);
/* Can a rule ask for a value that only its result names? Then it helps
 * to say what the step has to make. */
bool tc_asks_results(const TcPremiseTable *table);
TcTerm tc_wanted_result(const TcPremiseTable *table);
bool tc_occurs(const TcTerms *terms, TcTerm part, TcTerm term);
TcStoreStatus tc_premise_request(TcTerms *terms, TcPremiseTable *table, TcTerm sort, TcTerm source,
                                   TcOpenScope scope, TcPremiseRelation relation, TcInternalPolicy internal,
                                   size_t *request, size_t *answers);
size_t tc_premise_answer_count(const TcPremiseTable *table, size_t request);
bool tc_equation_exhausted(const TcPremiseTable *table, size_t request, size_t consumed);
TcPremiseAnswer tc_premise_answer(TcTerms *terms, const TcPremiseTable *table, size_t request, size_t index,
                                  TcOpenScope scope, uint32_t spelling);
bool tc_premise_expand(TcPremiseTable *table, size_t needed);
void tc_premise_unresolved(TcPremiseTable *table);
TcDecision tc_premise_inverse(TcPremiseTable *table, const ProgramView *program, TcStoredRule blocked);
bool tc_premise_offer(TcPremiseTable *table, TcTerm value, bool preferred);
TcDecision tc_suggest_endpoint(TcTerms *terms, TcPremiseTable *table, size_t request,
                              TcOpenScope scope, TcTerm value);
TcTerm tc_suggested_endpoint(const TcPremiseTable *table);

/* A frontier over the table's certified step and equation answers. */
typedef struct TcReachability TcReachability;
TcReachability *tc_reachability_new(TcTerm sort, TcTerm value, TcPremiseRelation relation, uint32_t spelling);
void tc_reachability_free(TcReachability *reach);
TcDecision tc_reachability_advance(TcTerms *terms, const ProgramView *program, TcPremiseTable *table,
                                    TcReachability *reach, TcOpenScope scope, TcInternalPolicy internal, bool witness,
                                    bool *advanced, bool *pending, uint64_t *remaining);
size_t tc_reachability_count(const TcReachability *reach);
TcPremiseAnswer tc_reachability_answer(TcTerms *terms, const TcReachability *reach, size_t index, TcOpenScope scope);

#endif
