#include <stdbool.h>
#include <stdint.h>
#include <string.h>

typedef enum {
    STAT_EQ_ACT_ENTER = 0,
    STAT_EQ_ACT_ADMITTED,
    STAT_EQ_ACT_DECLINED,
    STAT_EQ_ACT_FALLBACK,
    STAT_GROW_ENTER,
    STAT_GROW_ADMITTED,
    STAT_GROW_DECLINED,
    STAT_GROW_FALLBACK,
    STAT_COUNT
} TestStat;

static uint64_t g_stats[STAT_COUNT];

typedef struct PettaProgram { uint32_t version; uint32_t flags; } PettaProgram;

static bool petta_program_relation_table_safe(const PettaProgram *prog, uint32_t space, uint32_t head, uint32_t arity) {
    return prog && prog->version == 1u && space == 10u && head == 42u && arity == 2u;
}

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
    const struct EqActivationCtx *snapshot_check;
} EqActivationCtx;

typedef struct GroundRowCtx {
    uint32_t arity;
    bool all_ground;
    uint32_t out_matches;
    bool fast_ok;
    bool fallback_ok;
} GroundRowCtx;

static bool eq_activation_relation_guard(const EqActivationCtx *ctx) {
    if (!ctx || ctx->has_transaction || !ctx->prog || ctx->arity == 0u) return false;
    return petta_program_relation_table_safe(ctx->prog, ctx->space, ctx->head, ctx->arity);
}
static bool eq_activation_relation_fast(EqActivationCtx *ctx) {
    ++ctx->fast_calls;
    ctx->result = 100u;
    return ctx->fast_ok;
}
static bool eq_activation_relation_fallback(EqActivationCtx *ctx) {
    /* On decline, context before fallback must match pre-dispatch snapshot byte-for-byte. */
    if (ctx->snapshot_check && memcmp(ctx, ctx->snapshot_check, sizeof(*ctx)) != 0) return false;
    ++ctx->fallback_calls;
    ctx->result = 200u;
    return ctx->fallback_ok;
}

static bool ground_row_guard(const GroundRowCtx *ctx) {
    return ctx && ctx->all_ground && ctx->arity > 0u && ctx->arity <= 8u;
}
static bool ground_row_run_fast(GroundRowCtx *ctx) {
    ctx->out_matches = 7u;
    return ctx->fast_ok;
}
static bool ground_row_run_fallback(GroundRowCtx *ctx) {
    ctx->out_matches = 9u;
    return ctx->fallback_ok;
}

#define eq_activation_relation_COUNT_EVENT(ctx, counter) ((void)(ctx), ++g_stats[(counter)])
#define ground_row_fast_COUNT_EVENT(ctx, counter) ((void)(ctx), ++g_stats[(counter)])

#include "regions.h"

int main(void) {
    PettaProgram prog = { .version = 1u, .flags = 0u };

    /* 1. Admitted + fast succeeds -> answered */
    EqActivationCtx ctx1 = { .prog = &prog, .space = 10u, .head = 42u, .arity = 2u, .fast_ok = true, .fallback_ok = true };
    if (eq_activation_relation_dispatch(&ctx1) != eq_activation_relation_admit_answered) return 1;
    if (ctx1.result != 100u || ctx1.fast_calls != 1u || ctx1.fallback_calls != 0u) return 2;
    if (g_stats[STAT_EQ_ACT_ENTER] != 1 || g_stats[STAT_EQ_ACT_ADMITTED] != 1 ||
        g_stats[STAT_EQ_ACT_DECLINED] != 0 || g_stats[STAT_EQ_ACT_FALLBACK] != 0) return 3;

    /* 2. Admitted + fast raises -> raised, fallback NOT called */
    EqActivationCtx ctx2 = { .prog = &prog, .space = 10u, .head = 42u, .arity = 2u, .fast_ok = false, .fallback_ok = true };
    if (eq_activation_relation_dispatch(&ctx2) != eq_activation_relation_admit_raised) return 4;
    if (ctx2.fast_calls != 1u || ctx2.fallback_calls != 0u) return 5;
    if (g_stats[STAT_EQ_ACT_ENTER] != 2 || g_stats[STAT_EQ_ACT_ADMITTED] != 2 ||
        g_stats[STAT_EQ_ACT_DECLINED] != 0 || g_stats[STAT_EQ_ACT_FALLBACK] != 0) return 6;

    /* 3. Declined (transaction active) -> zero prior mutation, fallback runs -> done */
    EqActivationCtx snap = { .prog = &prog, .space = 10u, .head = 42u, .arity = 2u, .has_transaction = true, .fast_ok = true, .fallback_ok = true };
    snap.snapshot_check = &snap;
    EqActivationCtx ctx3 = snap;
    if (eq_activation_relation_dispatch(&ctx3) != eq_activation_relation_admit_done) return 7;
    if (ctx3.result != 200u || ctx3.fast_calls != 0u || ctx3.fallback_calls != 1u) return 8;
    if (g_stats[STAT_EQ_ACT_ENTER] != 3 || g_stats[STAT_EQ_ACT_ADMITTED] != 2 ||
        g_stats[STAT_EQ_ACT_DECLINED] != 1 || g_stats[STAT_EQ_ACT_FALLBACK] != 1) return 9;

    /* 4. Declined + fallback raises -> raised */
    EqActivationCtx ctx4 = { .prog = &prog, .space = 99u, .head = 42u, .arity = 2u, .fast_ok = true, .fallback_ok = false };
    if (eq_activation_relation_dispatch(&ctx4) != eq_activation_relation_admit_raised) return 10;
    if (ctx4.fast_calls != 0u || ctx4.fallback_calls != 1u) return 11;
    if (g_stats[STAT_EQ_ACT_ENTER] != 4 || g_stats[STAT_EQ_ACT_DECLINED] != 2 || g_stats[STAT_EQ_ACT_FALLBACK] != 2) return 12;

    /* 5. Second region (ground_row_fast): admitted & declined */
    GroundRowCtx g1 = { .arity = 3u, .all_ground = true, .fast_ok = true, .fallback_ok = true };
    if (ground_row_fast_dispatch(&g1) != ground_row_fast_admit_answered || g1.out_matches != 7u) return 13;
    GroundRowCtx g2 = { .arity = 3u, .all_ground = false, .fast_ok = true, .fallback_ok = true };
    if (ground_row_fast_dispatch(&g2) != ground_row_fast_admit_done || g2.out_matches != 9u) return 14;
    if (g_stats[STAT_GROW_ENTER] != 2 || g_stats[STAT_GROW_ADMITTED] != 1 ||
        g_stats[STAT_GROW_DECLINED] != 1 || g_stats[STAT_GROW_FALLBACK] != 1) return 15;

    /* 6. Metadata & theorem strings */
    if (CESTA_REGION_COUNT != 2) return 16;
    if (strcmp(cesta_region_theorem(CESTA_REGION_eq_activation_relation),
               "Mettapedia.Languages.MeTTa.PeTTa.EquationActivation.relation_admissible") != 0) return 17;
    if (strcmp(cesta_region_theorem(CESTA_REGION_ground_row_fast),
               "Mettapedia.Languages.MeTTa.NativeQuery.ground_row_exact") != 0) return 18;
    if (strcmp(cesta_region_theorem((CestaRegionId)99), "") != 0) return 19;

    int row_count = 0;
#define COUNT_REGION(id, ctx, g, f, fb, thm, ce, ca, cd, cf) ++row_count;
    CESTA_REGION_ROWS(COUNT_REGION)
#undef COUNT_REGION
    if (row_count != 2) return 20;
    return 0;
}
