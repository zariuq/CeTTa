#ifndef CETTA_TCALC_ACTIONS_H
#define CETTA_TCALC_ACTIONS_H

#include "tcalc_records.h"

/* Such an occurrence may install a rule outside the declared list. */
bool tc_action_atom(const TcTerms *terms, TcTerm atom);
bool tc_heads_disagree(const TcTerms *t, TcTerm left, TcTerm right, bool positional);
bool tc_append_scope_rules(TcProgram *builder, const ProgramView *program, TcTerm atom);

#endif
