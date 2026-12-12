#ifndef CETTA_TCALC_COLLECTION_H
#define CETTA_TCALC_COLLECTION_H

#include "tcalc_core.h"
#include "tcalc_records.h"

typedef struct {
    size_t index, count;
} TcCollectionChoice;

typedef struct {
    TcCollectionChoice *choice;
    size_t length, capacity;
    bool advance;
    bool needs_formation;
} TcCollectionSearch;
typedef struct { TcTerm head, part, before, after, selection; } TcCollectionCut;

/* A pure choice of views of a ground subject. Pattern children select in
 * order. A bag consumes a selected occurrence, a set may retain it, and a
 * vector consumes a prefix. A rest observes the residual carrier. The
 * ordinary scoped matcher decides every complete view. */
TcDecision tc_collection_next(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                              TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                              TcTerm *view, uint64_t *remaining);
void tc_collection_search_free(TcCollectionSearch *search);
TcCollectionKind tc_builtin_collection_kind(const TcTerms *terms, TcTerm head);
const TcCollectionLaw *tc_collection_law(const TcCollectionLaw *laws, size_t count, TcTerm head);

/* A flattening carrier's context may focus on a subcollection. The parts
 * already visible as ordinary ports and the root are visited separately. */
TcDecision tc_collection_cut_next(TcTerms *terms, TcCollectionSearch *search, TcTerm subject,
                                  const TcCollectionLaw *law, bool witness, TcCollectionCut *cut,
                                  uint64_t *remaining);
TcDecision tc_collection_cut_at(TcTerms *terms, TcTerm subject, const TcCollectionLaw *law,
                                TcTerm selection, TcCollectionCut *cut,
                                  uint64_t *remaining);

/* Apply the presentation's value laws throughout a term. In a made term a
 * rest splices a value of the same carrier. Sort sets only after their
 * members have been instantiated. */
TcDecision tc_normalize_value(TcTerms *terms, TcTerm input, bool splice,
                              const ProgramView *program, TcTerm *value, uint64_t *remaining);

bool tc_sort_terms(const TcTerms *terms, TcTerm *items, uint32_t count);

#endif
