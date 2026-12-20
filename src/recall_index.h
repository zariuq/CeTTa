#ifndef CETTA_RECALL_INDEX_H
#define CETTA_RECALL_INDEX_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct CettaRecallIndex CettaRecallIndex;
typedef enum { RECALL_COSINE, RECALL_SQUARED_L2 } CettaRecallMetric;
typedef struct { size_t row; double distance; void *key; } CettaRecallHit;
typedef struct {
    uint64_t examined, eligible, code_bytes, certificate_bytes, exact_bytes, reranked, heap_peak;
} CettaRecallStats;

/* The source owns each immutable vector through the index's lifetime. Rows
 * are appended in source order. The tie comparison orders canonical IDs. */
CettaRecallIndex *cetta_recall_create(size_t rows, size_t width);
void cetta_recall_free(CettaRecallIndex *index);
bool cetta_recall_append(CettaRecallIndex *index, const double *vector);
/* Swap the last prepared slot into a deleted slot. No scoring or quantization. */
uint64_t cetta_recall_preparations(const CettaRecallIndex *index);
void cetta_recall_remove(CettaRecallIndex *index, size_t slot);
/* Borrowed row attachment follows its prepared slot through swap removal. */
void cetta_recall_attach(CettaRecallIndex *index,size_t slot,void *payload);
void *cetta_recall_payload(const CettaRecallIndex *index,size_t slot);
size_t cetta_recall_retained(const CettaRecallIndex *index);
typedef bool (*CettaRecallEligible)(void *ctx, size_t row);
typedef int (*CettaRecallTie)(void *ctx, size_t left, size_t right);
typedef bool (*CettaRecallScore)(void *ctx, size_t row, CettaRecallHit *hit);
typedef struct {
    void *context;
    CettaRecallEligible eligible;
    CettaRecallTie tie;
    /* Optional exact score representation. A scorer transfers its key to
     * the heap; discarded keys are returned immediately through drop_key.
     * The caller owns keys in the final hits. */
    int (*compare_keys)(const void *, const void *);
    void (*drop_key)(void *ctx, void *key);
} CettaRecallView;

/* Caller owns min(k, rows) output slots. On failure no hits are returned.
 * Reference mode uses exactly the same scorer but examines every eligible
 * full vector. bad_row is SIZE_MAX for a query-wide failure. */
const char *cetta_recall_nearest(const CettaRecallIndex *index, CettaRecallView view,
    CettaRecallMetric metric, const double *query, size_t k, bool reference,
    CettaRecallHit *hits, size_t *count, size_t *bad_row, CettaRecallStats *stats);
const char *cetta_recall_rank(size_t rows, CettaRecallView view, CettaRecallScore score,
    size_t k, CettaRecallHit *hits, size_t *count, size_t *bad_row, CettaRecallStats *stats);

#endif
