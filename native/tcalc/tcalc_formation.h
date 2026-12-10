#ifndef CETTA_TCALC_FORMATION_H
#define CETTA_TCALC_FORMATION_H

#include "tcalc_records.h"

/* Rigid names of opened binders, outermost first. */
typedef struct { const TcSortEntry *name; size_t count; } TcOpenScope;

const TcContextPort *tc_port(const ProgramView *program, TcTerm head, uint32_t port, bool equational);
const TcConstructor *tc_constructor(const ProgramView *program, TcTerm head);
bool tc_telescope_field(const TcTerms *terms, TcTerm telescope, TcTerm *domain, TcTerm *abstraction);
TcTerm tc_telescope_result(const TcTerms *terms, TcTerm telescope);
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value);
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort);
TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                        const TcSortEntry *opened, size_t openings);
TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head);
bool tc_arrow_sort(const TcTerms *terms, TcTerm type, TcTerm *domain, TcTerm *range);
TcDecision tc_formed_at(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, uint64_t *remaining);
TcDecision tc_formed_in(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_goal_scope(TcTerms *terms, const ProgramView *program, TcGoal goal,
                         TcSortEntry **opened, size_t *count, uint64_t *remaining);
TcTerm tc_free_name(const TcTerms *terms, TcTerm value);
TcDecision tc_fresh_in(TcTerms *terms, const ProgramView *program, TcTerm name, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_check_contextual_templates(TcTerms *terms, const ProgramView *program, uint32_t *bad_rule);

#endif
