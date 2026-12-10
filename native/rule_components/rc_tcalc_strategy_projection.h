#ifndef RC_TCALC_STRATEGY_PROJECTION_H
#define RC_TCALC_STRATEGY_PROJECTION_H

#include "rc_tcalc_strategy.h"
#include "native/ranked_comparison_provider_v1.h"

typedef bool (*TbStrategyUnfold)(void *, const TbStore *, TbTerm name, TbTerm rank, TbTerm body,
                                 uint64_t *receiving_name, uint64_t *receiving_rank);
typedef bool (*TbStrategyEmit)(void *, CettaRankedConversionStepV1);

/* Projection spends its own allowance. Traversing the same stored proof at
 * two use sites emits steps with each site's surrounding position. */
typedef struct {
    TbTerm proof;
    size_t leave;
    bool right;
} TbStrategyTask;

static inline bool tb_strategy_push(TbStrategyTask **work, size_t *len, size_t *cap, TbStrategyTask next) {
    if (*len == *cap) {
        if (*cap > SIZE_MAX / sizeof(**work) / 2) return false;
        size_t count = *cap ? *cap * 2 : 16;
        TbStrategyTask *grown = realloc(*work, count * sizeof(*grown));
        if (!grown) return false;
        *work = grown;
        *cap = count;
    }
    (*work)[(*len)++] = next;
    return true;
}

static inline CettaRankedStatusV1 tb_strategy_emit(TbStrategyEmit emit, void *owner, size_t cap,
                                                  size_t *used, CettaRankedConversionStepV1 step) {
    if (*used == cap) return CETTA_RANKED_EXHAUSTED_V1;
    ++*used;
    return emit(owner, step) ? CETTA_RANKED_READY_V1 : CETTA_RANKED_UNAVAILABLE_V1;
}

static inline CettaRankedStatusV1 tb_strategy_project(const TbStrategyStore *proofs, const TbStore *s,
                                                     TbTerm proof, size_t allowance,
                                                     TbStrategyUnfold definition, TbStrategyEmit emit,
                                                     void *owner, size_t *used) {
    TbStrategyTask *work = NULL;
    size_t len = 0, cap = 0;
    *used = 0;
    if (!proof) return CETTA_RANKED_READY_V1;
    CettaRankedStatusV1 status = CETTA_RANKED_RESOURCE_V1;
    if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = proof})) return status;
    while (len) {
        status = CETTA_RANKED_EXHAUSTED_V1;
        if (*used == allowance) goto done;
        ++*used;
        TbStrategyTask task = work[--len];
        if (task.leave) {
            status = tb_strategy_emit(emit, owner, allowance, used, (CettaRankedConversionStepV1){
                .op = CETTA_RANKED_CONVERSION_RETURN_V1, .action.return_count = task.leave});
            if (status != CETTA_RANKED_READY_V1) goto done;
            continue;
        }
        if (!task.proof) continue;
        if (task.proof == TB_STRATEGY_UNAVAILABLE) {
            status = CETTA_RANKED_UNAVAILABLE_V1;
            goto done;
        }
        status = CETTA_RANKED_WRONG_LAYOUT_V1;
        const TbStrategyNode *node = tb_strategy_get(proofs, task.proof);
        if (!node) goto done;
        TbTerm a = node->args[0], b = node->args[1], c = node->args[2];
        switch (node->op) {
        case TB_STRATEGY_SEQUENCE:
            if (node->count != 2) goto done;
            status = CETTA_RANKED_RESOURCE_V1;
            if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = b, .right = task.right}) ||
                !tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = a, .right = task.right})) goto done;
            break;
        case TB_STRATEGY_SIDE:
            if (node->count != 2 || !TB_IS_INT(a) || TB_INT_VAL(a) > 1) goto done;
            status = CETTA_RANKED_RESOURCE_V1;
            if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = b, .right = TB_INT_VAL(a) != 0})) goto done;
            break;
        case TB_STRATEGY_BETA: case TB_STRATEGY_TYPE_BETA: case TB_STRATEGY_UNFOLD: {
            bool unfold = node->op == TB_STRATEGY_UNFOLD;
            if (node->count != (unfold ? 4 : 1) || !TB_IS_INT(a)) goto done;
            CettaRankedHeadStepV1 step = {.spine_depth = TB_INT_VAL(a)};
            if (unfold) {
                if (!definition || !TB_IS_INT(c) || !node->args[3] ||
                    !definition(owner, s, b, c, node->args[3], &step.name, &step.rank)) goto done;
                step.rule = CETTA_RANKED_HEAD_UNFOLD_V1;
            } else step.rule = node->op == TB_STRATEGY_BETA ? CETTA_RANKED_HEAD_BETA_V1 : CETTA_RANKED_HEAD_TYPE_BETA_V1;
            status = tb_strategy_emit(emit, owner, allowance, used, (CettaRankedConversionStepV1){
                .op = CETTA_RANKED_CONVERSION_HEAD_V1, .action.head = {step, task.right}});
            if (status != CETTA_RANKED_READY_V1) goto done;
            break;
        }
        case TB_STRATEGY_FIELD: case TB_STRATEGY_ETA: case TB_STRATEGY_ARGUMENT: {
            bool argument = node->op == TB_STRATEGY_ARGUMENT;
            bool eta = node->op == TB_STRATEGY_ETA;
            if (node->count != (argument ? 2 : 3) || !TB_IS_INT(a)) goto done;
            CettaRankedBinderV1 binder = CETTA_RANKED_NO_BINDER_V1;
            if (!argument) {
                if (!TB_IS_INT(b)) goto done;
                switch (TB_INT_VAL(b)) {
                case TB_STRATEGY_PLAIN: if (eta) goto done; break;
                case TB_STRATEGY_TERM: binder = CETTA_RANKED_TERM_BINDER_V1; break;
                case TB_STRATEGY_TYPE: binder = CETTA_RANKED_TYPE_BINDER_V1; break;
                default: goto done;
                }
            }
            size_t functions = argument ? TB_INT_VAL(a) : 0;
            for (size_t i = 0; i < functions; ++i) {
                status = tb_strategy_emit(emit, owner, allowance, used, (CettaRankedConversionStepV1){
                    .op = CETTA_RANKED_CONVERSION_FUNCTION_V1});
                if (status != CETTA_RANKED_READY_V1) goto done;
            }
            if (eta && TB_INT_VAL(a) > 1) goto done;
            CettaRankedConversionStepV1 step = eta ? (CettaRankedConversionStepV1){
                .op = CETTA_RANKED_CONVERSION_ETA_V1, .action.eta = {binder, TB_INT_VAL(a) != 0}}
                : (CettaRankedConversionStepV1){.op = CETTA_RANKED_CONVERSION_FIELD_V1,
                    .action.field = {argument ? 1 : TB_INT_VAL(a), binder}};
            status = tb_strategy_emit(emit, owner, allowance, used, step);
            if (status != CETTA_RANKED_READY_V1) goto done;
            status = CETTA_RANKED_RESOURCE_V1;
            if (!tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.leave = functions + 1}) ||
                !tb_strategy_push(&work, &len, &cap, (TbStrategyTask){.proof = argument ? b : c})) goto done;
            break;
        }
        default: goto done;
        }
    }
    status = CETTA_RANKED_READY_V1;
done:
    free(work);
    return status;
}

#endif
