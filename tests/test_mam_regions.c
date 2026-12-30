/* Unit and separating-pair tests for the shared MAM regions:
 *   1. cetta_mam_place_support.h (discharge/join + shift_up deep weakening)
 *   2. cetta_mam_sym_relation.h  (single-probe symmetric / involution memo)
 *   3. cetta_mam_context_strengthen.h (unused-binder peeling + hoist purity gate)
 *   4. cetta_mam_irrelevant_args.h (3-phase irrelevance-aware congruence)
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int fail_alloc;
static void *test_calloc(size_t count, size_t width) {
    return fail_alloc ? NULL : calloc(count, width);
}
#define calloc test_calloc
#include "../native/mam/cetta_mam_place_support.h"
#include "../native/mam/cetta_mam_sym_relation.h"
#include "../native/mam/cetta_mam_context_strengthen.h"
#include "../native/mam/cetta_mam_irrelevant_args.h"
#undef calloc

#define REQUIRE(p) do {                                                        \
    if (!(p)) {                                                                \
        fprintf(stderr, "test_mam_regions:%d: failed: %s\n", __LINE__, #p);   \
        return 1;                                                              \
    }                                                                          \
} while (0)

static uint32_t rng_state = 2463534242u;
static uint32_t next_u32(void) {
    uint32_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    rng_state = x;
    return x;
}

/* ── 1. Support shift_up (dual of discharge/join) ──────────────────────── */

static int test_support_shift_up(void) {
    const uint32_t lifts[] = {0u, 1u, 2u, 7u, 15u, 31u, 32u, 33u, 61u, 63u, 64u, 102u, 255u};
    for (size_t li = 0; li < sizeof(lifts) / sizeof(lifts[0]); ++li) {
        uint32_t lift = lifts[li];
        for (int trial = 0; trial < 200; ++trial) {
            /* Ground truth over 256 input slots -> up to 512 shifted slots. */
            uint8_t in_bits[256] = {0};
            uint8_t expected[512] = {0};
            uint8_t actual[512] = {0};

            CettaMamSupportBlock in_blocks[8];
            unsigned in_count = 0;
            for (uint32_t blk = 0; blk < 8u; ++blk) {
                if ((next_u32() & 3u) == 0u) continue;
                uint32_t mask = next_u32();
                if (!mask) continue;
                in_blocks[in_count++] = (CettaMamSupportBlock){blk * 32u, mask};
                for (uint32_t b = 0; b < 32u; ++b) {
                    if ((mask >> b) & 1u) {
                        in_bits[blk * 32u + b] = 1u;
                        expected[blk * 32u + b + lift] = 1u;
                    }
                }
            }

            CettaMamSupportBlock pending = {0, 0};
            CettaMamSupportBlock out[2];
            uint32_t prev_base = 0;
            bool have_prev = false;
            for (unsigned i = 0; i < in_count; ++i) {
                unsigned n = cetta_mam_support_shift_up(&pending,
                    in_blocks[i].base, in_blocks[i].bits, lift, out);
                REQUIRE(n <= 2u);
                for (unsigned k = 0; k < n; ++k) {
                    REQUIRE(out[k].bits != 0u);
                    REQUIRE((out[k].base & 31u) == 0u);
                    if (have_prev) REQUIRE(out[k].base > prev_base);
                    prev_base = out[k].base;
                    have_prev = true;
                    for (uint32_t b = 0; b < 32u; ++b) {
                        if ((out[k].bits >> b) & 1u) {
                            REQUIRE(out[k].base + b < 512u);
                            actual[out[k].base + b] = 1u;
                        }
                    }
                }
            }
            if (pending.bits) {
                REQUIRE((pending.base & 31u) == 0u);
                if (have_prev) REQUIRE(pending.base > prev_base);
                for (uint32_t b = 0; b < 32u; ++b) {
                    if ((pending.bits >> b) & 1u) {
                        REQUIRE(pending.base + b < 512u);
                        actual[pending.base + b] = 1u;
                    }
                }
            }
            REQUIRE(memcmp(expected, actual, sizeof(expected)) == 0);
            (void)in_bits;
        }
    }

    /* Round-trip: shift_up by d in 1..32 followed by discharge/join by d restores input. */
    for (unsigned d = 1u; d <= 32u; ++d) {
        CettaMamSupportBlock src[3] = {{0u, 0xA50000F1u}, {64u, 0x80000001u}, {96u, 0x00FF00FFu}};
        CettaMamSupportBlock lifted[8];
        unsigned ln = 0;
        CettaMamSupportBlock pend = {0, 0}, out[2];
        for (unsigned i = 0; i < 3u; ++i) {
            unsigned n = cetta_mam_support_shift_up(&pend, src[i].base, src[i].bits, d, out);
            REQUIRE(n <= 2u);
            for (unsigned k = 0; k < n; ++k) lifted[ln++] = out[k];
        }
        if (pend.bits) lifted[ln++] = pend;

        CettaMamSupportBlock restored[8];
        unsigned rn = 0;
        pend = (CettaMamSupportBlock){0, 0};
        for (unsigned i = 0; i < ln; ++i) {
            uint64_t pair = cetta_mam_support_discharge(lifted[i].bits, d);
            unsigned n = cetta_mam_support_join(&pend, lifted[i].base, pair, out);
            for (unsigned k = 0; k < n; ++k) restored[rn++] = out[k];
        }
        if (pend.bits) restored[rn++] = pend;

        REQUIRE(rn == 3u);
        for (unsigned i = 0; i < 3u; ++i) {
            REQUIRE(restored[i].base == src[i].base);
            REQUIRE(restored[i].bits == src[i].bits);
        }
    }

    /* Zero bits produces nothing; 32-bit overflow returns UINT32_MAX. */
    CettaMamSupportBlock pend = {0, 0}, out[2];
    REQUIRE(cetta_mam_support_shift_up(&pend, 0u, 0u, 102u, out) == 0u);
    REQUIRE(pend.bits == 0u);
    REQUIRE(cetta_mam_support_shift_up(&pend, UINT32_MAX - 31u, 1u, 64u, out) == UINT32_MAX);
    return 0;
}

/* ── 2. Symmetric binary-relation memo ─────────────────────────────────── */

static int test_sym_relation(void) {
    CettaMamSymMemo memo = {0};

    /* Absent lookup on empty memo. */
    CettaMamSymHit h = cetta_mam_sym_get(&memo, 0u, 10u, 20u);
    REQUIRE(h.value == 0u && !h.needs_invert);

    /* Reject zero value. */
    REQUIRE(!cetta_mam_sym_put(&memo, 0u, 10u, 20u, 0u));
    REQUIRE(memo.used == 0u);

    /* Involution-directed store (a < b): same direction needs_invert=false, reversed=true. */
    REQUIRE(cetta_mam_sym_put(&memo, 7u, 10u, 20u, 1001u));
    REQUIRE(memo.used == 1u);
    h = cetta_mam_sym_get(&memo, 7u, 10u, 20u);
    REQUIRE(h.value == 1001u && !h.needs_invert);
    h = cetta_mam_sym_get(&memo, 7u, 20u, 10u);
    REQUIRE(h.value == 1001u && h.needs_invert);
    /* Different context stays distinct. */
    h = cetta_mam_sym_get(&memo, 8u, 10u, 20u);
    REQUIRE(h.value == 0u);

    /* Store reversed direction (a > b): now (20,10) needs_invert=false and (10,20) needs_invert=true. */
    REQUIRE(cetta_mam_sym_put(&memo, 7u, 20u, 10u, 2002u));
    REQUIRE(memo.used == 1u);
    h = cetta_mam_sym_get(&memo, 7u, 20u, 10u);
    REQUIRE(h.value == 2002u && !h.needs_invert);
    h = cetta_mam_sym_get(&memo, 7u, 10u, 20u);
    REQUIRE(h.value == 2002u && h.needs_invert);

    /* Diagonal (a == b) never sets needs_invert. */
    REQUIRE(cetta_mam_sym_put(&memo, 7u, 42u, 42u, 3003u));
    h = cetta_mam_sym_get(&memo, 7u, 42u, 42u);
    REQUIRE(h.value == 3003u && !h.needs_invert);

    /* Monotonic max update (for work budgets). */
    REQUIRE(cetta_mam_sym_put_max(&memo, 1u, 5u, 9u, 50u));
    REQUIRE(cetta_mam_sym_put_max(&memo, 1u, 9u, 5u, 30u)); /* smaller ignored */
    h = cetta_mam_sym_get(&memo, 1u, 5u, 9u);
    REQUIRE(h.value == 50u);
    REQUIRE(cetta_mam_sym_put_max(&memo, 1u, 9u, 5u, 80u)); /* larger wins */
    h = cetta_mam_sym_get(&memo, 1u, 5u, 9u);
    REQUIRE(h.value == 80u);

    /* Scale + growth + symmetry verification across 4096 unordered pairs. */
    cetta_mam_sym_clear(&memo);
    REQUIRE(memo.used == 0u);
    for (uint32_t i = 1u; i <= 4096u; ++i) {
        uint32_t g = i & 7u;
        uint32_t a = i * 3u;
        uint32_t b = i * 3u + 1u;
        if (i & 1u) {
            REQUIRE(cetta_mam_sym_put(&memo, g, a, b, i));
        } else {
            REQUIRE(cetta_mam_sym_put(&memo, g, b, a, i));
        }
    }
    REQUIRE(memo.used == 4096u);
    for (uint32_t i = 1u; i <= 4096u; ++i) {
        uint32_t g = i & 7u;
        uint32_t a = i * 3u;
        uint32_t b = i * 3u + 1u;
        CettaMamSymHit fwd = cetta_mam_sym_get(&memo, g, a, b);
        CettaMamSymHit rev = cetta_mam_sym_get(&memo, g, b, a);
        REQUIRE(fwd.value == i && rev.value == i);
        REQUIRE(fwd.needs_invert == ((i & 1u) == 0u));
        REQUIRE(rev.needs_invert == ((i & 1u) != 0u));
    }

    /* OOM resilience: updating an existing key still succeeds even when calloc fails;
     * inserting past full capacity returns false cleanly without corrupting stored rows. */
    cetta_mam_sym_free(&memo);
    for (uint32_t i = 1u; i <= 11u; ++i)
        REQUIRE(cetta_mam_sym_put(&memo, 0u, i, i + 100u, i));
    REQUIRE(memo.capacity == 16u && memo.used == 11u);
    fail_alloc = 1;
    /* Update existing key succeeds even though load >= 3/4 and calloc fails. */
    REQUIRE(cetta_mam_sym_put(&memo, 0u, 101u, 1u, 999u));
    REQUIRE(cetta_mam_sym_get(&memo, 0u, 1u, 101u).value == 999u);
    /* Can fill remaining slots down to 1 free sentinel, then refuses cleanly. */
    for (uint32_t i = 12u; i <= 15u; ++i)
        REQUIRE(cetta_mam_sym_put(&memo, 0u, i, i + 100u, i));
    REQUIRE(memo.used == 15u);
    REQUIRE(!cetta_mam_sym_put(&memo, 0u, 99u, 199u, 77u));
    REQUIRE(cetta_mam_sym_get(&memo, 0u, 99u, 199u).value == 0u);
    /* Existing key update STILL works at 15/16 load with calloc failing! */
    REQUIRE(cetta_mam_sym_put(&memo, 0u, 15u, 115u, 888u));
    REQUIRE(cetta_mam_sym_get(&memo, 0u, 115u, 15u).value == 888u);
    fail_alloc = 0;

    /* Separating counterexample (asymmetric subtyping Sort 0 <: Sort 1):
     * Entering an asymmetric relation into CettaMamSymMemo would alias (0,1) with (1,0).
     * Verify that the canonical key explicitly collapses (0,1) and (1,0) so hosts MUST
     * keep directional relations (subsumes / <) outside CettaMamSymMemo. */
    CettaMamSymKey k01 = cetta_mam_sym_canonical(0u, 0u, 1u);
    CettaMamSymKey k10 = cetta_mam_sym_canonical(0u, 1u, 0u);
    REQUIRE(k01.key.first == k10.key.first && k01.key.second == k10.key.second);
    REQUIRE(k01.swapped != k10.swapped);

    cetta_mam_sym_free(&memo);
    return 0;
}

/* ── 3. Context strengthening & purity hoisting gate ───────────────────── */

static int test_context_strengthen(void) {
    /* Two-tier adaptive policy. */
    CettaMamStrengthenPolicy pol = {.hint_threshold = 64u, .full_threshold = 512u};
    REQUIRE(cetta_mam_strengthen_mode(pol, 0u) == CETTA_MAM_STRENGTHEN_SKIP);
    REQUIRE(cetta_mam_strengthen_mode(pol, 63u) == CETTA_MAM_STRENGTHEN_SKIP);
    REQUIRE(cetta_mam_strengthen_mode(pol, 64u) == CETTA_MAM_STRENGTHEN_HINT_ONLY);
    REQUIRE(cetta_mam_strengthen_mode(pol, 511u) == CETTA_MAM_STRENGTHEN_HINT_ONLY);
    REQUIRE(cetta_mam_strengthen_mode(pol, 512u) == CETTA_MAM_STRENGTHEN_FULL_UNSHIFT);

    /* Closed terms jump directly to max_depth. */
    REQUIRE(cetta_mam_unused_binders_1(0u, 0u, 102u) == 102u);
    REQUIRE(cetta_mam_unused_binders_2(0u, 0u, 0u, 0u, 102u) == 102u);

    /* One closed + one open with bit 5 set -> 5 unused inner binders. */
    REQUIRE(cetta_mam_unused_binders_2(0u, 0u, 6u, 1u << 5, 10u) == 5u);
    /* Clamped to max_depth. */
    REQUIRE(cetta_mam_unused_binders_1(10u, 1u << 7, 3u) == 3u);
    /* Innermost binder (index 0) used -> 0 unused binders. */
    REQUIRE(cetta_mam_unused_binders_1(1u, 1u, 10u) == 0u);
    /* Mod-32 aliasing (index 32 sets bit 0) -> conservatively returns 0, never over-peels! */
    REQUIRE(cetta_mam_unused_binders_1(33u, 1u << (32u & 31u), 50u) == 0u);
    /* Pair union takes the minimum trailing zero count. */
    REQUIRE(cetta_mam_unused_binders_2(8u, 1u << 6, 4u, 1u << 3, 10u) == 3u);

    /* Purity hoisting gate: positive vs 4 separating negative rejections. */
    CettaMamReadClock c0 = {.reads = 10u};
    CettaMamReadClock c1 = {.reads = 10u};
    CettaMamReadClock c_adv = {.reads = 11u};
    CettaMamReadClock c_sat = {.reads = UINT64_MAX};

    /* Positive: pure, clock unchanged, not multiplicity sensitive. */
    REQUIRE(cetta_mam_hoist_admissible(c0, c1, false, false));
    /* Negative 1: ambient read (mutable space / context / state read) advanced clock. */
    REQUIRE(!cetta_mam_hoist_admissible(c0, c_adv, false, false));
    /* Negative 2: saturated clock cannot prove absence of ambient reads. */
    REQUIRE(!cetta_mam_hoist_admissible(c_sat, c_sat, false, false));
    /* Negative 3: side effect / I/O / mutation / Prolog cut. */
    REQUIRE(!cetta_mam_hoist_admissible(c0, c1, true, false));
    /* Negative 4: multiplicity-sensitive non-deterministic expression. */
    REQUIRE(!cetta_mam_hoist_admissible(c0, c1, false, true));
    return 0;
}

/* ── 4. Irrelevance-aware 3-phase congruence scheduler ─────────────────── */

typedef struct {
    uint32_t probe_calls;
    uint32_t full_calls;
    uint32_t discharge_calls;
    uint32_t touched_mask;
    uint64_t fail_left;      /* full_fn / probe_fn fails on this left_arg */
    uint64_t limit_left;     /* probe_fn returns LIMITED on this left_arg */
    CettaMamStepStatus discharge_status;
} MockIrrelCtx;

static CettaMamStepStatus mock_probe(void *raw, uint64_t l, uint64_t r, uint64_t *w) {
    MockIrrelCtx *c = (MockIrrelCtx *)raw;
    ++c->probe_calls;
    c->touched_mask |= (1u << (uint32_t)l);
    if (l == c->limit_left) return CETTA_MAM_STEP_LIMITED;
    if (l == c->fail_left || l != r) return CETTA_MAM_STEP_FAIL;
    *w = 100u + l;
    return CETTA_MAM_STEP_OK;
}

static CettaMamStepStatus mock_full(void *raw, uint64_t l, uint64_t r, uint64_t *w) {
    MockIrrelCtx *c = (MockIrrelCtx *)raw;
    ++c->full_calls;
    c->touched_mask |= (1u << (uint32_t)l);
    if (l == c->fail_left || l != r) return CETTA_MAM_STEP_FAIL;
    *w = 200u + l;
    return CETTA_MAM_STEP_OK;
}

static CettaMamStepStatus mock_discharge(void *raw, uint32_t arg_idx,
                                         uint64_t l, uint64_t r,
                                         const CettaMamAlignedEdge *edges,
                                         uint32_t edge_count, uint64_t *w) {
    (void)edges; (void)edge_count; (void)r;
    MockIrrelCtx *c = (MockIrrelCtx *)raw;
    ++c->discharge_calls;
    if (c->discharge_status == CETTA_MAM_STEP_OK) *w = 300u + arg_idx + l;
    return c->discharge_status;
}

static int test_irrelevant_args(void) {
    /* arg_idx >= 64 is conservatively relevant (never shifts UB). */
    REQUIRE(cetta_mam_arg_is_irrelevant(UINT64_MAX, 63u));
    REQUIRE(!cetta_mam_arg_is_irrelevant(UINT64_MAX, 64u));
    REQUIRE(!cetta_mam_arg_is_irrelevant(UINT64_MAX, 1000u));

    /* Case 1: 3 args [0=relevant(expensive/LIMITED), 1=irrelevant(proof), 2=relevant(fast FAIL)].
     * edges layout: edges[2]=arg 0, edges[1]=arg 1, edges[0]=arg 2.
     * Phase 1 probes arg 0 (LIMITED) then arg 2 (FAIL) -> returns false immediately!
     * Neither full_fn nor discharge_fn is EVER called, and irrelevant arg 1 is NEVER touched! */
    {
        CettaMamAlignedEdge edges[3] = {
            {.left_arg = 2, .right_arg = 99, .open = true}, /* arg 2: relevant, mismatches */
            {.left_arg = 1, .right_arg = 88, .open = true}, /* arg 1: irrelevant proof */
            {.left_arg = 0, .right_arg = 0,  .open = true}, /* arg 0: relevant, LIMITED in probe */
        };
        MockIrrelCtx ctx = {.limit_left = 0, .fail_left = 2, .discharge_status = CETTA_MAM_STEP_OK};
        bool ok = cetta_mam_check_aligned_args(&ctx, edges, 3u, 3u,
            UINT64_C(1) << 1, true, mock_probe, mock_full, mock_discharge);
        REQUIRE(!ok);
        REQUIRE(ctx.probe_calls == 2u);
        REQUIRE(ctx.full_calls == 0u);
        REQUIRE(ctx.discharge_calls == 0u);
        REQUIRE((ctx.touched_mask & (1u << 1)) == 0u); /* arg 1 never touched */
    }

    /* Case 2: Boolean provability (arg 1 irrelevant proof slot differs: 1 != 88).
     * Relevant args 0 and 2 agree; Phase 3 discharges arg 1 without calling full_fn on it! */
    {
        CettaMamAlignedEdge edges[3] = {
            {.left_arg = 2, .right_arg = 2,  .open = true}, /* arg 2: relevant, agrees */
            {.left_arg = 1, .right_arg = 88, .open = true}, /* arg 1: irrelevant, differs */
            {.left_arg = 0, .right_arg = 0,  .open = true}, /* arg 0: relevant, LIMITED then OK */
        };
        MockIrrelCtx ctx = {.limit_left = 0, .fail_left = 999, .discharge_status = CETTA_MAM_STEP_OK};
        bool ok = cetta_mam_check_aligned_args(&ctx, edges, 3u, 3u,
            UINT64_C(1) << 1, true, mock_probe, mock_full, mock_discharge);
        REQUIRE(ok);
        REQUIRE(ctx.probe_calls == 2u);
        REQUIRE(ctx.full_calls == 1u);       /* only arg 0 needed full_fn */
        REQUIRE(ctx.discharge_calls == 1u);  /* arg 1 discharged via irrelevance */
        REQUIRE(!edges[0].open && edges[0].witness == 102u);
        REQUIRE(!edges[2].open && edges[2].witness == 200u);
        REQUIRE(!edges[1].open && edges[1].witness == 302u);
    }

    /* Case 3 (Separating negative counterexample — PLN evidence combination):
     * Same 3 args, but mask = 0 because proof witness slot IS relevant for PLN!
     * Must reject because distinct proofs 1 != 88 cannot be collapsed! */
    {
        CettaMamAlignedEdge edges[3] = {
            {.left_arg = 2, .right_arg = 2,  .open = true},
            {.left_arg = 1, .right_arg = 88, .open = true}, /* distinct proof witness */
            {.left_arg = 0, .right_arg = 0,  .open = true},
        };
        MockIrrelCtx ctx = {.limit_left = 999, .fail_left = 999, .discharge_status = CETTA_MAM_STEP_OK};
        bool ok = cetta_mam_check_aligned_args(&ctx, edges, 3u, 3u,
            0u /* PLN: no irrelevant proof slot */, true, mock_probe, mock_full, mock_discharge);
        REQUIRE(!ok);
        REQUIRE(ctx.discharge_calls == 0u);
    }

    /* Case 4: discharge_fn declines (FAIL) -> clean fallback to full_fn. */
    {
        CettaMamAlignedEdge edges[2] = {
            {.left_arg = 5, .right_arg = 5, .open = true}, /* arg 1: marked irrel, equal */
            {.left_arg = 4, .right_arg = 4, .open = true}, /* arg 0: relevant */
        };
        MockIrrelCtx ctx = {.limit_left = 999, .fail_left = 999, .discharge_status = CETTA_MAM_STEP_FAIL};
        bool ok = cetta_mam_check_aligned_args(&ctx, edges, 2u, 2u,
            UINT64_C(1) << 1, false, NULL, mock_full, mock_discharge);
        REQUIRE(ok);
        REQUIRE(ctx.discharge_calls == 1u);
        REQUIRE(ctx.full_calls == 2u); /* arg 0 + fallback for arg 1 */
        REQUIRE(edges[0].witness == 205u);
    }

    /* Case 5: discharge_fn returns ABORT -> fails immediately without full_fn fallback. */
    {
        CettaMamAlignedEdge edges[2] = {
            {.left_arg = 5, .right_arg = 5, .open = true}, /* arg 1: marked irrel */
            {.left_arg = 4, .right_arg = 4, .open = true}, /* arg 0: relevant */
        };
        MockIrrelCtx ctx = {.limit_left = 999, .fail_left = 999, .discharge_status = CETTA_MAM_STEP_ABORT};
        bool ok = cetta_mam_check_aligned_args(&ctx, edges, 2u, 2u,
            UINT64_C(1) << 1, false, NULL, mock_full, mock_discharge);
        REQUIRE(!ok);
        REQUIRE(ctx.discharge_calls == 1u);
        REQUIRE(ctx.full_calls == 1u); /* only arg 0, NEVER fell back on ABORT */
    }
    return 0;
}

int main(void) {
    if (test_support_shift_up()) return 1;
    if (test_sym_relation()) return 1;
    if (test_context_strengthen()) return 1;
    if (test_irrelevant_args()) return 1;
    puts("test_mam_regions: ALL PASSED");
    return 0;
}
