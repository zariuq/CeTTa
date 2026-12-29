#ifndef CETTA_TCALC_FORMATION_H
#define CETTA_TCALC_FORMATION_H

#include "tcalc_records.h"
#include "tcalc_binder.h"

/* Rigid names of opened binders, outermost first. */
typedef struct { const TcSortEntry *name; size_t count; } TcOpenScope;
/* The sorts of the names that a check has met, in the order of the names.
 * What stands around the check can give sorts to further names. `bound` looks
 * them up, zero for a name that has none there, and they stay out of the list.
 * It gives a name the same sort each time and makes no check itself. */
typedef struct {
    TcSortEntry *entry;
    size_t count, capacity;
    TcTerm (*bound)(TcTerms *terms, const void *around, int64_t name);
    const void *around;
} TcInferredScope;

/* A proof can use the same free name at thousands of endpoints. The names
 * belong to the question of this view. A view with other hypotheses finds
 * its own. */
typedef struct TcQuestionAtoms { const ProgramView *question; TcTerm *atoms; } TcQuestionAtoms;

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
size_t tc_format_double(char *text, size_t capacity, double value);
TcTerm tc_double_literal(TcTerms *terms, double value);
bool tc_token_table(const TcTerms *terms, TcTerm dfa);
TcLiteralKind tc_literal_class(const TcTerms *terms, TcTerm value);
TcLiteralKind tc_literal_kind(const TcTerms *terms, TcTerm row);
TcTerm tc_literal_sort(const TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm expected);
TcTerm tc_sort_universe(TcTerms *terms, const ProgramView *program);
TcTerm tc_sort_value(const TcTerms *terms, TcTerm value);
TcTerm tc_sort_form(TcTerms *terms, TcTerm sort);
/* The form of a sort that an instance has made or that somebody has written.
 * A function stands applied in the sort of a later field, as P does in
 * (Pi (Arrow "N" "Sort") (P. (Pi "N" (n. (Pi (@apply P n) ...))))). Where the
 * field is an abstraction the value of the application is what is meant, and
 * two sorts are the same when they are after all of them have been computed.
 * One unit for each contraction, interrupted when there is none left. */
TcDecision tc_computed_sort(TcTerms *terms, TcBinder **binder, TcTerm *sort, uint64_t *remaining);
/* A variable that stands for a nullary sort can stand in a term as well.
 * Its value there is the constructor application, ("S") or (S). The solver
 * of judgments reads a symbol applied to nothing as the symbol. */
typedef enum { TC_NULLARY_APPLIED, TC_NULLARY_SOLVED } TcNullaryValue;
TcTerm tc_sort_view(TcTerms *terms, TcTerm sort, TcTerm pattern, TcNullaryValue value);
bool tc_sort_tag(const TcTerms *terms, TcTerm head, uint32_t count);
TcTerm tc_tagged_head(TcTerms *terms, TcTerm head, uint32_t count, TcTerm pattern);
bool tc_same_sort(TcTerms *terms, TcTerm left, TcTerm right);
bool tc_same_signature(TcTerms *terms, TcTerm left, TcTerm right);
/* The domain after an actual prefix, possibly still depending on an
 * omitted value. No constructor application has to exist yet. */
TcDecision tc_telescope_domain(TcTerms *terms, TcTerm type, const TcTerm *prefix,
                               uint32_t count, TcTerm *sort, uint64_t *remaining);
TcDecision tc_constructor_type_at(TcTerms *terms, const TcConstructor *constructor, TcTerm value,
                                 uint32_t port, TcTerm *sort, uint64_t *remaining);
TcTerm tc_formation_sort(TcTerms *terms, const ProgramView *program, TcTerm value,
                        const TcSortEntry *opened, size_t openings, uint64_t *remaining);
TcTerm tc_element_sort(const TcTerms *terms, const ProgramView *program, TcTerm head);
/* The sort of all numbers (tcalc_digits.h), if the program declares their constructors with one sort that is also the
 * sort of what stands behind a digit. Zero if it says something else of them. */
TcTerm tc_digits_sort(const TcTerms *terms, const ProgramView *program);
/* Terms and functions of terms. A sort of terms is none of the calculus itself, which has functions, blocks and
 * collections. Only a vector of a constant sort is one: it is empty, or it has an element in front of a vector. */
bool tc_sort_of_terms(const TcTerms *terms, TcTerm sort);
bool tc_first_order_sort(const TcTerms *terms, TcTerm sort);
/* All fields are of first order, and what they give is a sort of terms or a judgment. */
bool tc_first_order_telescope(const TcTerms *terms, TcTerm telescope);
bool tc_first_order_operation(const TcTerms *terms, const TcConstructor *operation);
/* All operations are of first order, and terms are equal only if they are written alike. No value of an unknown is a
 * sort of the calculus then, because none of them is an operation of the program. */
bool tc_first_order_program(const TcTerms *terms, const ProgramView *program);
/* An occurrence of a variadic abstraction supplies the number of binders. */
bool tc_variadic_arrow(const TcTerms *terms, TcTerm type);
/* Whether a check in this table of terms has met a free atom. */
bool tc_free_atoms_met(const TcTerms *terms);
/* Record that a check on a scratch overlay met a free atom in the base store. */
void tc_note_free_atoms_met(TcTerms *terms);
/* What the checks have found is kept with the table of terms, and it saves so many units. A collection takes it away, and
 * then the checks have as many units more than they are given. */
uint64_t tc_formation_saves(const TcTerms *terms);
/* Another operation begins. It can need all again that was ever taken away, and that costs it nothing. */
void tc_formation_repeats(TcTerms *terms);
/* Discard all checks and refunds before a new, independent search. */
void tc_formation_clear(TcTerms *terms);
/* Clear accumulated formation budget credit on a scratch overlay after reset so
 * dropping scratch terms never grants budget credit that base did not earn. */
void tc_formation_clear_credit(TcTerms *terms);
TcDecision tc_block_type(TcTerms *terms, TcTerm type, TcTerm block, TcTerm *body_type,
                         uint64_t *remaining);
/* With no argument, the range is read under a binder. With an argument,
 * the range is instantiated in the caller's scope. */
TcDecision tc_function_scope(TcTerms *terms, TcBinder **binder, TcTerm type, TcTerm argument,
                             TcTerm *domain, TcTerm *range, uint64_t *remaining);
TcDecision tc_formed_at(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, uint64_t *remaining);
/* Required arguments must be closed. Proposed outputs can have unknowns
 * whose repeated occurrences must agree in sort throughout this call.
 * Compatibility permits a match, it does not certify a returned value. */
TcDecision tc_call_compatible(TcTerms *terms, const ProgramView *program, TcTerm call,
                              TcTerm inputs, TcTerm outputs, uint32_t binders, uint64_t *remaining);
TcDecision tc_formed_in(TcTerms *terms, const ProgramView *program, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_infer_formation(TcTerms *terms, const ProgramView *program, TcTerm value,
                              TcTerm sort, TcInferredScope *scope, uint64_t *remaining);
/* The sort of a name in the scope, or zero. */
TcTerm tc_name_sort(TcTerms *terms, const TcInferredScope *scope, TcTerm name);
/* The name has this sort from now on. Declined if it already has another one. */
TcDecision tc_record_name(TcTerms *terms, TcInferredScope *scope, TcTerm name, TcTerm sort);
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
TcDecision tc_unknown_sort(TcTerms *terms, const ProgramView *program, TcTerm value, TcTerm *sort,
                           uint64_t *remaining);
TcDecision tc_fresh_in(TcTerms *terms, const ProgramView *program, TcTerm name, bool literal, TcTerm value,
                        TcTerm sort, TcOpenScope scope, uint64_t *remaining);
TcDecision tc_check_contextual_templates(TcTerms *terms, const ProgramView *program, uint32_t *bad_rule);

#endif
