#include <stdbool.h>
#include <stdint.h>
#include <stddef.h>
typedef struct PettaProgram { uint32_t version; uint32_t flags; } PettaProgram;
extern bool petta_program_relation_table_safe(const PettaProgram *prog, uint32_t space, uint32_t head, uint32_t arity);
typedef struct EqActivationCtx {
    const PettaProgram *prog;
    uint32_t space;
    uint32_t head;
    uint32_t arity;
    bool has_transaction;
    uint32_t result;
    bool fast_ok;
    bool fallback_ok;
    uint32_t fast_calls;
    uint32_t fallback_calls;
} EqActivationCtx;
typedef struct GroundRowCtx {
    uint32_t arity;
    bool all_ground;
    uint32_t out_matches;
    bool fast_ok;
    bool fallback_ok;
} GroundRowCtx;
bool eq_activation_relation_guard(const EqActivationCtx *ctx) {
    if (!ctx || ctx->has_transaction || !ctx->prog || ctx->arity == 0u) return false;
    return petta_program_relation_table_safe(ctx->prog, ctx->space, ctx->head, ctx->arity);
}
bool ground_row_guard(const GroundRowCtx *ctx) {
    return ctx && ctx->all_ground && ctx->arity > 0u && ctx->arity <= 8u;
}
