#ifndef CETTA_MEGALODON_REFERENCE_CONVERSION_H
#define CETTA_MEGALODON_REFERENCE_CONVERSION_H

#include "mg_comparison_view_v1.h"
#include "../gslt_reference_layout.h"
#include "tcalc_calls.h"

/* Translate an actual definition read into its receiving identity and rank.
 * Check the selected body and source rank against the two captured views. */
typedef MgStatus (*MgReferenceDefinition)(void *context, tr_term head, tr_term body,
                                         tr_term source_rank, uint64_t *name, uint64_t *rank);

typedef struct {
    const tr_state *snapshot;
    tr_state_cut cut;
    const tc_call_report *report;
    tr_term request;
    size_t selected;
    const CettaGsltReferenceLayout *layout;
    MgReferenceDefinition definition;
    void *definition_context;
    /* A provider outside the snapshot supplies a non-reused version. */
    bool (*version)(void *, uint64_t *);
    void *version_context;
    uint64_t source_version;
    MgBudget *budget;
} MgReferenceConversion;

/* Project the selected reply of a generated comparison or weak-head call
 * for the given request. The caller retains the report and its source view.
 * Ordered uses of a shared call each contribute their instructions. */
MgStatus mg_project_reference_conversion(void *, MgReceivePositioned, void *);

#endif
