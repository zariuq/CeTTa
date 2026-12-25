#ifndef CETTA_TCALC_FORMATION_H
#define CETTA_TCALC_FORMATION_H

#include "tcalc_records.h"
#include "tcalc_binder.h"

/* Rigid names of opened binders, outermost first. */
typedef struct { const TcSortEntry *name; size_t count; } TcOpenScope;
typedef struct { TcSortEntry *entry; size_t count, capacity; } TcInferredScope;

/* A value has a checked sort only after every field checked in this replay. */
typedef struct TcFormationTable {
    struct TcTermMemo *sort;
    size_t count; /* a term made later is checked at each occurrence */
    const ProgramView *question;
    TcTerm *atoms;
} TcFormationTable;

bool tc_unavailable_point(const TcTerms *terms, const ProgramView *program, TcTerm value);
const TcContextPort *tc_port(const ProgramView *program, TcTerm head, uint32_t port, bool equational);
const TcConstructor *tc_constructor(const ProgramView *program, TcTerm head);
bool tc_telescope_field(const TcTerms *terms, TcTerm telescope, TcTerm *domain, TcTerm *abstraction);
TcTerm tc_telescope_result(const TcTerms *terms, TcTerm telescope);
typedef enum {
    TC_LITERAL_NONE, TC_LITERAL_STRING, TC_LITERAL_INTEGER, TC_LITERAL_DOUBLE, TC_LITERAL_BOOL, TC_LITERAL_TOKEN
} TcLiteralKind;

bool tc_decimal_token(const char *text, size_t length);
/* The decimal token is NUL-terminated at length. */
bool tc_parse_double(const char *text, size_t length, double *result);
TcTerm tc_double_literal(TcTerms *terms, double value);
bool tc_token_table(const TcTerms *terms, TcTerm dfa);
TcLiteralKind tc_literal_class(const TcTerms *terms, TcTerm value);
TcLiteralKind tc_literal_kind(const TcTerms *terms, TcTerm row);
TcTerm tc_literal_sort(const TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm expected);
TcTerm tc_sort_universe(TcTerms *terms, const ProgramView *program);
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value);
TcTerm tc_sort_form(TcTerms *terms, TcTerm sort);
TcTerm tc_tagged_head(TcTerms *terms, TcTerm head, uint32_t count, TcTerm pattern);
bool tc_same_sort(const TcTerms *terms, TcTerm left, TcTerm right);
bool tc_same_annotated_form(const TcTerms *terms, TcTerm left, TcTerm right);
bool tc_same_relation_body(const TcTerms *terms, TcTerm left, TcTerm right);
bool tc_same_signature(const TcTerms *terms, TcTerm left, TcTerm right);
/* The domain after an actual prefix, possibly still depending on an
 * omitted value. No constructor application has to exist yet. */
TcDecision tc_telescope_domain(TcTerms *terms, TcTerm type, const TcTerm *prefix,
                               uint32_t count, TcTerm *sort, uint64_t *remaining);
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort);
TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                        const TcSortEntry *opened, size_t openings);
TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head);
/* An occurrence of a variadic abstraction supplies the number of binders. */
bool tc_variadic_arrow(const TcTerms *terms, TcTerm type);
TcDecision tc_block_type(TcTerms *terms, TcTerm type, TcTerm block, TcTerm *body_type,
                         uint64_t *remaining);
/* With no argument, the range is read under a binder. With an argument,
 * the range is instantiated in the caller's scope. */
TcDecision tc_function_scope(TcTerms *terms, TcBinder **binder, TcTerm type, TcTerm argument,
                             TcTerm *domain, TcTerm *range);
TcDecision tc_formed_at(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, uint64_t *remaining);
TcDecision tc_formed_in(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_infer_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                              TcTerm sort, TcInferredScope *scope, uint64_t *remaining);
/* A zero argument is missing. Its dependents are checked once it is supplied. */
TcDecision tc_telescope_formed(TcTerms *terms, const ProgramView *program, TcTerm type,
                              const TcTerm *arguments, uint32_t count, TcInferredScope *scope,
                              uint64_t *remaining);
TcDecision tc_goal_scope(TcTerms *terms, const ProgramView *program, TcGoal goal,
                         TcInferredScope *opened, uint64_t *remaining);
TcTerm tc_free_name(const TcTerms *terms, TcTerm value);
/* A parameter of a schematic question, a free name of a collection sort,
 * or an application of one. */
bool tc_unknown_value(const TcTerms *terms, const ProgramView *program, TcTerm value);
/* The sort of such a value, and zero for any other one. */
TcTerm tc_unknown_sort(TcTerms *terms, const ProgramView *program, TcTerm value);
TcDecision tc_fresh_in(TcTerms *terms, const ProgramView *program, TcTerm name, bool literal, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_check_contextual_templates(TcTerms *terms, const ProgramView *program, uint32_t *bad_rule);

#endif
