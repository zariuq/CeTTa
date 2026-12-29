#ifndef CETTA_TCALC_ACTIONS_H
#define CETTA_TCALC_ACTIONS_H

#include "tcalc_records.h"

/* Each temporary rule view owns its three buffers. Join plans belong to
 * the explorer. Native Space uses its occurrence iterator directly. */
typedef struct {
    TcStoredRule *rule; size_t rules;
    TcTerm *term; size_t terms;
    uint64_t *check; size_t checks;
    size_t slots;
    bool ready, binding_free;
} TcReceiverPlan;

TcTerm tc_receiver_head(TcTerms *terms, bool persistent);
TcTerm tc_scope_head(TcTerms *terms);
/* Such an occurrence may install a rule outside the declared list. */
bool tc_action_atom(const TcTerms *terms, TcTerm atom);
bool tc_heads_disagree(const TcTerms *t, TcTerm left, TcTerm right, bool positional);
bool tc_append_scope_rules(TcProgram *builder, const ProgramView *program, TcTerm atom);
TcReceiverPlan tc_receiver_plan(TcTerms *terms, const ProgramView *base, const TcTerm *atoms,
                                size_t count, TcTerm whenever, TcSpelling spellings);
void tc_receiver_view(ProgramView *view, const TcReceiverPlan *plan);
void tc_receiver_plan_free(TcReceiverPlan *plan);

/* Decode one closed await or whenever from the corresponding store run.
 * Decline leaves the atom inert. No part of the store changes here. */
TcDecision tc_append_receiver(TcProgram *program, TcTerm code, TcSpelling names, bool keep);
TcTerm tc_open_query(TcTerms *terms, TcTerm pattern, TcTerm slot);

#endif
