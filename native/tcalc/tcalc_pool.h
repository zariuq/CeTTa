#ifndef CETTA_TCALC_POOL_H
#define CETTA_TCALC_POOL_H

#include "tcalc_core.h"

size_t tc_terms_live(const TcTerms *);
size_t tc_terms_extent(const TcTerms *);
/* So many bytes the terms take, also those that nobody has any more. */
size_t tc_terms_size(const TcTerms *);
/* How often terms were dropped. */
uint64_t tc_terms_collections(const TcTerms *);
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

/* For an append-only sequence of immutable roots, enumerate only
 * those published since the last successful collection. The prefix
 * belongs to one pool and cannot survive an intervening collection or
 * rollback. Start with a null prefix. Free it before releasing the pool. */
typedef struct TcRootPrefix TcRootPrefix;
bool tc_terms_collect_append(TcTerms *, size_t pinned, TcEnumerateRoots additions,
                            const void *context, TcRootPrefix **);
void tc_root_prefix_free(TcRootPrefix *);

/* During append-only collection an owner can also retain an immutable
 * expression graph. Enumerate ordinary roots first. Already live nodes,
 * leaves and wide expressions remain ordinary references. The initially
 * null destination must remain valid until collection returns. Success
 * sets it only for a stored root, failure leaves it untouched. The handle
 * is owned by the prefix. Recreate a term in the same pool on demand. */
typedef struct TcStoredTerm TcStoredTerm;
bool tc_retain_stored(TcRetainer *, TcTerm, const TcStoredTerm **);
TcTerm tc_stored_term(TcTerms *, const TcStoredTerm *);
size_t tc_stored_count(const TcRootPrefix *);

#endif
