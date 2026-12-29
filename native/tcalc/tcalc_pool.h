#ifndef CETTA_TCALC_POOL_H
#define CETTA_TCALC_POOL_H

#include "tcalc_core.h"

size_t tc_terms_live(const TcTerms *);
size_t tc_terms_extent(const TcTerms *);
/* So many bytes the terms take with the digits of numbers, also those that nobody has any more. */
size_t tc_terms_size(const TcTerms *);
/* How often terms were dropped. */
uint64_t tc_terms_collections(const TcTerms *);
/* Display names belong to occurrences. A source assigns copy zero
 * to the last occurrence of a term. A listed state assigns copy zero
 * to the first occurrence of each contiguous run. The two orders need
 * not agree even when the underlying semantic keys do.
 *
 * The view borrows the rows and spelling list until close. Neither may
 * change or be collected. Allocation is optional. The indexed and
 * direct reads return the same spelling, including explicit zero. */
typedef enum { TC_SPELL_SOURCE, TC_SPELL_RUNS } TcSpellingOrder;
typedef struct {
    const TcTerms *terms;
    const TcTerm *atoms;
    size_t count;
    TcSpelling list;
    TcSpellingOrder order;
    uint32_t *positions;
} TcSpellingView;
TcSpellingView tc_spelling_view(const TcTerms *, TcSpelling list, const TcTerm *, size_t count,
                                TcSpellingOrder);
TcSpelling tc_spelling_at(const TcSpellingView *, size_t position);
void tc_spelling_close(TcSpellingView *);

/* Copy native expression DAGs between two separate ordinary term pools.
 * The source is frozen for the transfer. Neither table may be collected.
 * Transfer a spelling tree separately for each occurrence. A spelling
 * list is local to its owning program or outcome and is not a tree.
 * Source and target own their data independently after close. Zero
 * signals refusal for a nonzero argument. */
typedef struct TcTransfer TcTransfer;
TcTransfer *tc_transfer_open(const TcTerms *source, TcTerms *target);
/* Optional per-transfer allowance. Called on first visiting a node,
 * for that node and its edges, plus one per full 64 bytes of payload.
 * A false return refuses the copy. The callback and context are
 * borrowed until close and must leave the two tables untouched. */
void tc_transfer_meter(TcTransfer *, bool (*reserve)(void *, uint64_t), void *context);
TcTerm tc_transfer_term(TcTransfer *transfer, TcTerm term);
TcSpelling tc_transfer_spelling(TcTransfer *transfer, TcSpelling tree);
void tc_transfer_close(TcTransfer *transfer);

/* Collect between firings. Retain every term reachable from ROOTS or from
 * an allocated id below PINNED. The remaining ids may be assigned again. */
bool tc_terms_collect(TcTerms *, size_t pinned, const TcTerm *roots, size_t count);

/* Enumerate roots in their owners' tables. During enumeration the pool
 * is read-only. Keep each nonzero root with tc_retain_term and return
 * false on any failure. A failed enumeration leaves the pool untouched. */
typedef struct TcRetainer TcRetainer;
typedef bool (*TcEnumerateRoots)(TcRetainer *, const void *);
bool tc_retain_term(TcRetainer *, TcTerm);

/* One cursor per optional root column, initialized to zero inside
 * a single enumeration. A successful mark survives every later
 * mark in that enumeration. Zero is an empty field. Never carry
 * this cursor into the next collection or use it for a count. */
typedef struct { TcTerm last; } TcRootColumn;
static inline bool tc_retain_next(TcRetainer *kept, TcRootColumn *column, TcTerm term) {
    if (!term || term == column->last) return true;
    if (!tc_retain_term(kept, term)) return false;
    column->last = term;
    return true;
}

/* So many bytes the retained terms take (tc_terms_size). */
size_t tc_retained_size(const TcRetainer *);
bool tc_terms_collect_from(TcTerms *, size_t pinned, TcEnumerateRoots, const void *);

/* What the table has now is older than all that it gets from now on. A
 * mark is good for the next collection and for no other one. */
typedef struct {
    size_t nodes, items, bytes;
    TcTerm recycled;
    uint64_t collections;
} TcTermsMark;
TcTermsMark tc_terms_mark(const TcTerms *);
/* Collect among the terms that are newer than the mark. All others stay,
 * and maybe some new ones without parts. The older terms are not marked
 * again, and neither are their items moved. What stays of the newer ones
 * is newer than the mark after that, too. False if there was another
 * collection since then, or without memory: then nothing has changed. */
bool tc_terms_collect_new(TcTerms *, TcTermsMark *, TcEnumerateRoots, const void *);

/* For an append-only sequence of immutable roots, enumerate only
 * those published since the last successful collection. The prefix
 * belongs to one pool and cannot survive an intervening collection or
 * rollback. Start with a null prefix. Free it before releasing the pool. */
typedef struct TcRootPrefix TcRootPrefix;
bool tc_terms_collect_append(TcTerms *, size_t pinned, TcEnumerateRoots additions,
                            const void *context, TcRootPrefix **);
void tc_root_prefix_free(TcRootPrefix *);

struct TcTermReader; /* tcalc_records.h */
/* From now on every collection calls this at its end, or not any more. The
 * first ones hear of it first: one can let go of what the later ones read for. */
void tc_add_reader(TcTerms *, struct TcTermReader *, void (*collected)(struct TcTermReader *));
void tc_remove_reader(TcTerms *, const struct TcTermReader *);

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
