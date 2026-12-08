#ifndef CETTA_MEGALODON_COMPARISON_VIEW_V1_H
#define CETTA_MEGALODON_COMPARISON_VIEW_V1_H

#include "mg_core.h"
#include "native/ranked_comparison_provider_v1.h"
#include <string.h>

/* The caller holds the theory lock and retains the theory for the call. */
typedef struct {
    MgEnv env;
    const MgBudget *budget;
    size_t *probes;
    MgFootprint *footprint;
    bool *no_memory;
} MgComparisonView;

struct MgAuthoredComparison {
    const CettaRankedComparisonProviderV2 *provider;
    const CettaRankedHeadProviderV1 *head;
    const CettaRankedConversionProviderV1 *conversion;
    uint64_t comparisons, open, agreed, deferred, work;
    uint64_t head_calls, head_steps, head_deferred, head_work;
    uint64_t conversion_calls, conversion_checked, conversion_steps;
};

/* Check a forward spine receipt with the current context and declarations. */
MgStatus mg_replay_head_proposal(MgCheck *, MgCtx *, MgTm *, const CettaRankedHeadStepV1 *,
                                size_t count, MgTm **result);
MgStatus mg_replay_scoped_comparison(MgCheck *, MgCtx *, MgTm *, MgTm *,
                                    const CettaRankedConversionStepV1 *, size_t count);

enum { MG_VIEW_TM, MG_VIEW_TP, MG_VIEW_NAME, MG_VIEW_PRIM, MG_VIEW_BASE };

static inline bool mg_comparison_describe(const void *raw, CettaRankedTermV1 ref,
                                          CettaRankedNodeV1 *node) {
    const MgComparisonView *view = raw;
    const MgTm *tm = ref.object;
    const MgTp *tp = ref.object;
    if (!ref.object) return false;
    *node = (CettaRankedNodeV1){0};
    switch (ref.coordinate) {
    case MG_VIEW_TM: {
        static const char *const labels[] = {NULL, NULL, "Named", "Prim", "App", "Lam",
            "Imp", "All", "TypeApp", "TypeLam", "TypeAll"};
        static const uint8_t arities[] = {0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 1};
        node->sort = "Tm";
        if (tm->tag == MG_TM_DB) {
            node->shape = CETTA_RANKED_BOUND_V1;
            node->ordinal = tm->n;
            return true;
        }
        if (tm->tag >= sizeof labels / sizeof *labels || !labels[tm->tag]) return false;
        node->label = labels[tm->tag];
        node->arity = arities[tm->tag];
        return true;
    }
    case MG_VIEW_TP: {
        static const char *const labels[] = {NULL, NULL, "Prop", "Base", "Arr", "Forall"};
        static const uint8_t arities[] = {0, 0, 0, 1, 2, 1};
        node->sort = "Tp";
        if (tp->tag == MG_TP_VAR) {
            node->shape = CETTA_RANKED_BOUND_V1;
            node->ordinal = tp->n;
            return true;
        }
        if (tp->tag >= sizeof labels / sizeof *labels || !labels[tp->tag]) return false;
        node->label = labels[tp->tag];
        node->arity = arities[tp->tag];
        return true;
    }
    case MG_VIEW_NAME: {
        const MgName *name = mg_name_get(&view->env.theory->store, tm->n);
        if (!name) return false;
        *node = (CettaRankedNodeV1){.shape = CETTA_RANKED_NAME_V1, .sort = "Name",
            .label = name->text, .length = name->len, .ordinal = tm->n};
        return true;
    }
    case MG_VIEW_PRIM: case MG_VIEW_BASE:
        *node = (CettaRankedNodeV1){.shape = CETTA_RANKED_INDEX_V1, .sort = "Index",
            .ordinal = ref.coordinate == MG_VIEW_PRIM ? tm->n : tp->n};
        return true;
    }
    return false;
}

static inline bool mg_comparison_child(const void *raw, CettaRankedTermV1 ref, size_t index,
                                       CettaRankedTermV1 *child) {
    (void)raw;
    *child = (CettaRankedTermV1){0};
    if (ref.coordinate == MG_VIEW_TM && index < 2) {
        const MgTm *term = ref.object;
        switch (term->tag) {
        case MG_TM_NAME:
            if (!index) *child = (CettaRankedTermV1){term, MG_VIEW_NAME};
            break;
        case MG_TM_PRIM:
            if (!index) *child = (CettaRankedTermV1){term, MG_VIEW_PRIM};
            break;
        case MG_TM_AP: case MG_TM_IMP:
            *child = (CettaRankedTermV1){index ? term->x : term->f, MG_VIEW_TM};
            break;
        case MG_TM_LAM: case MG_TM_ALL:
            *child = index ? (CettaRankedTermV1){term->f, MG_VIEW_TM}
                           : (CettaRankedTermV1){term->tp, MG_VIEW_TP};
            break;
        case MG_TM_TAP:
            *child = index ? (CettaRankedTermV1){term->tp, MG_VIEW_TP}
                           : (CettaRankedTermV1){term->f, MG_VIEW_TM};
            break;
        case MG_TM_TLAM: case MG_TM_TALL:
            if (!index) *child = (CettaRankedTermV1){term->f, MG_VIEW_TM};
            break;
        case MG_TM_DB: break;
        }
    } else if (ref.coordinate == MG_VIEW_TP && index < 2) {
        const MgTp *type = ref.object;
        switch (type->tag) {
        case MG_TP_BASE:
            if (!index) *child = (CettaRankedTermV1){type, MG_VIEW_BASE};
            break;
        case MG_TP_ARR:
            *child = (CettaRankedTermV1){index ? type->b : type->a, MG_VIEW_TP};
            break;
        case MG_TP_ALL:
            if (!index) *child = (CettaRankedTermV1){type->a, MG_VIEW_TP};
            break;
        case MG_TP_VAR: case MG_TP_PROP: break;
        }
    }
    return child->object != NULL;
}

static inline CettaRankedLookupV1 mg_comparison_definition(const void *raw, const char *head,
        size_t length, uint64_t id, uint64_t *rank, CettaRankedTermV1 *body) {
    const MgComparisonView *view = raw;
    if (length != 5 || memcmp(head, "Named", 5) || id > UINT32_MAX ||
        view->env.theory->closed || view->env.rev > view->env.theory->rev)
        return CETTA_RANKED_READ_UNAVAILABLE_V1;
    if (view->probes) ++*view->probes;
    if (view->footprint && !mg_footprint_add(view->footprint, (uint32_t)id, MG_NS_TERM)) {
        if (view->no_memory) *view->no_memory = true;
        return CETTA_RANKED_READ_UNAVAILABLE_V1;
    }
    const MgDecl *visible = mg_env_lookup_quiet(view->env, (uint32_t)id, MG_NS_TERM);
    if (!visible || !visible->def) return CETTA_RANKED_FOLDED_V1;
    *rank = visible->seq;
    *body = (CettaRankedTermV1){visible->def, MG_VIEW_TM};
    return CETTA_RANKED_FOUND_V1;
}

static inline bool mg_comparison_interrupted(const void *raw) {
    const MgBudget *budget = ((const MgComparisonView *)raw)->budget;
    return budget && budget->interrupted && budget->interrupted(budget->interrupt_context);
}

static inline CettaRankedViewV1 mg_comparison_view(const MgComparisonView *view) {
    return (CettaRankedViewV1){view, mg_comparison_describe, mg_comparison_child,
        mg_comparison_definition, mg_comparison_interrupted};
}

static inline MgStatus mg_comparison_status(CettaRankedStatusV1 status) {
    switch (status) {
    case CETTA_RANKED_READY_V1: return MG_OK;
    case CETTA_RANKED_EXHAUSTED_V1: return MG_EXHAUSTED;
    case CETTA_RANKED_UNAVAILABLE_V1: return MG_UNFINISHED;
    case CETTA_RANKED_WRONG_LAYOUT_V1: return MG_MALFORMED;
    case CETTA_RANKED_RESOURCE_V1: return MG_NOMEM;
    }
    return MG_MALFORMED;
}

#endif
