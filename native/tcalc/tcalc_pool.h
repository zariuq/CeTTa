#ifndef CETTA_TCALC_POOL_H
#define CETTA_TCALC_POOL_H

#include "tcalc_core.h"

size_t tc_terms_live(const TcTerms *);
size_t tc_terms_extent(const TcTerms *);
/* Collect between firings. Retain every id below PINNED, and every term
 * reachable from ROOTS. The remaining ids may be assigned again. */
bool tc_terms_collect(TcTerms *, size_t pinned, const TcTerm *roots, size_t count);

#endif
