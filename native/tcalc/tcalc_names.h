#ifndef CETTA_TCALC_NAMES_H
#define CETTA_TCALC_NAMES_H

#include "tcalc_core.h"
#include "tcalc_numbers.h"

/* The names of opened binders in terms. A name is a number, and nothing in the
 * calculus depends on more than which names are equal and which comes first. So
 * what holds of a term holds of the same term under other names in the same
 * order, and one of all these terms can stand for the others: the one with the
 * names 0, 1, 2, ... Such a renaming is given by the set of the names that the
 * term has. The name of rank i in the set becomes i, and back.
 *
 * The set of the names of a term is found once for each term, and a term under
 * a renaming once for each set. Both are facts about terms that never change.
 * They are kept by the numbers of the terms. When the table of terms drops
 * some it says so, and what was known of these is forgotten. */
typedef struct TcNames TcNames;

TcNames *tc_names_new(TcTerms *terms, TcNumbers *numbers);
void tc_names_free(TcNames *names);

TcNumberSet tc_names_of(TcNames *names, TcTerm term);
/* Whether each name of the term is less than this number. */
bool tc_names_before(TcNames *names, TcTerm term, uint32_t end);
/* Whether this holds for each name of the term from the first one on. */
bool tc_names_visit(TcNames *names, TcTerm term, uint32_t first, bool (*holds)(uint32_t name, void *data), void *data);
/* The term with the rank of each name in its place. Zero if the set does not
 * have a name of the term, or without memory for it. */
TcTerm tc_names_ranked(TcNames *names, TcNumberSet set, TcTerm term);
/* The term with the name of each rank in its place. Zero if a name of the term
 * is no rank in the set, or without memory for it. */
TcTerm tc_names_placed(TcNames *names, TcNumberSet set, TcTerm term);

#endif
