#ifndef CETTA_TCALC_POOL_H
#define CETTA_TCALC_POOL_H

#include "tcalc_core.h"

size_t tc_terms_live(const TcTerms *);
size_t tc_terms_extent(const TcTerms *);
/* Collect between firings. Retain every term reachable from ROOTS or from
 * an allocated id below PINNED. The remaining ids may be assigned again. */
bool tc_terms_collect(TcTerms *, size_t pinned, const TcTerm *roots, size_t count);

/* Enumerate roots in their owners' tables. During enumeration the pool
 * is read-only. Keep each nonzero root with tc_retain_term and return
 * false on any failure. A failed enumeration leaves the pool untouched. */
typedef struct TcRetainer TcRetainer;
typedef bool (*TcEnumerateRoots)(TcRetainer *, const void *);
bool tc_retain_term(TcRetainer *, TcTerm);
bool tc_terms_collect_from(TcTerms *, size_t pinned, TcEnumerateRoots, const void *);

#endif
