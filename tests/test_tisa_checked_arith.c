#define _POSIX_C_SOURCE 200809L
#include "tisa.h"
#include "tisa_builder.h"
#include "tisa_load.h"
#include "tisa_print.h"
#include "tisa_ref.h"
#include "tisa_x86.h"

#include <assert.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    TcIsaStmt nodes[256];
    size_t n;
} StmtArena;

static TcIsaStmt *mk(StmtArena *a) {
    assert(a->n < 256u);
    TcIsaStmt *s = &a->nodes[a->n++];
    memset(s, 0, sizeof *s);
    return s;
}

static TcIsaStmt *seq(StmtArena *a, const TcIsaStmt *x, const TcIsaStmt *y) {
    if (!x) return (TcIsaStmt *)y;
    if (!y) return (TcIsaStmt *)x;
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_SEQ;
    s->u.seq.first = x;
    s->u.seq.second = y;
    return s;
}

static TcIsaStmt *ins(StmtArena *a, TcIsaInstr i) {
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_INSTR;
    s->u.instr = i;
    return s;
}

static TcIsaStmt *ret_stmt(StmtArena *a, TcIsaOutcome out, uint8_t reg) {
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_RETURN;
    s->u.ret.outcome = out;
    s->u.ret.ret_reg = reg;
    return s;
}

static TcIsaStmt *fund_stmt(StmtArena *a, uint32_t units) {
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_FUND;
    s->u.fund.units = units;
    return s;
}

static TcIsaStmt *if_stmt(StmtArena *a, uint8_t cond, const TcIsaStmt *t, const TcIsaStmt *e) {
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_IF;
    s->u.if_cond.cond_reg = cond;
    s->u.if_cond.then_branch = t;
    s->u.if_cond.else_branch = e;
    return s;
}

static TcIsaStmt *count_loop(StmtArena *a, uint8_t idx, uint8_t bound, uint32_t cap, const TcIsaStmt *body) {
    TcIsaStmt *s = mk(a);
    s->kind = TISA_CTRL_COUNT_LOOP;
    s->u.count_loop.idx_reg = idx;
    s->u.count_loop.bound_reg = bound;
    s->u.count_loop.max_iters = cap;
    s->u.count_loop.body = body;
    return s;
}

static TcIsaStmt *imm_op(StmtArena *a, TcIsaValType ty, uint8_t dst, uint64_t val) {
    return ins(a, (TcIsaInstr){.op = TISA_OP_IMM, .ty = ty, .dst = dst, .imm64 = val});
}

static TcIsaStmt *bin_op(StmtArena *a, TcIsaBinOp op, TcIsaValType ty, uint8_t dst, uint8_t x, uint8_t y) {
    return ins(a, (TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op, .ty = ty, .dst = dst, .src1 = x, .src2 = y});
}

static TcIsaStmt *load_frame_ptr(StmtArena *a, uint8_t dst, uint8_t region) {
    return ins(a, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_PTR, .subop = TISA_MEM_U64,
                               .region_id = TISA_REGION_FRAME, .dst = dst, .src1 = TISA_V0,
                               .disp32 = (int32_t)(16u * region)});
}

static void init_entry_u64(TcIsaProgram *p, uint8_t mask) {
    p->init_reg_mask = mask;
    for (uint8_t r = 1u; r <= 5u; ++r)
        if (mask & (1u << r))
            p->init_reg_types[r] = TISA_TYPE_U64;
}

static void assert_admit_fails(const TcIsaProgram *p, const char *label) {
    char err[256] = {0};
    if (tisa_admit(p, NULL, err, sizeof err)) {
        fprintf(stderr, "FAIL: expected admission refusal for %s\n", label);
        exit(1);
    }
    TcIsaX86 code;
    if (tisa_x86_emit(p, &code, err, sizeof err)) {
        tisa_x86_free(&code);
        fprintf(stderr, "FAIL: expected x86 emit refusal for %s\n", label);
        exit(1);
    }
}

static void assert_has_bin_span(const TcIsaX86 *code, const TcIsaStmt *target, const char *label) {
    for (size_t i = 0u; i < code->nspans; ++i) {
        if (code->spans[i].stmt == target) {
            if (strcmp(code->spans[i].template_name, "BIN") != 0) {
                fprintf(stderr, "FAIL: %s span kind is \"%s\", expected \"BIN\"\n",
                        label, code->spans[i].template_name);
                exit(1);
            }
            return;
        }
    }
    fprintf(stderr, "FAIL: %s missing span for checked BIN statement\n", label);
    exit(1);
}

/* 1. Boundary matrix: reference vs x86 across all register aliasing shapes. */
static void test_boundary_matrix(void) {
    static const int64_t vals[] = {
        0, 1, -1, 2, -2, 7, -7,
        INT64_MAX, INT64_MAX - 1,
        INT64_MIN, INT64_MIN + 1,
        (INT64_MAX / 2), (INT64_MAX / 2) + 1,
        (INT64_MIN / 2), (INT64_MIN / 2) - 1,
    };
    static const struct { uint8_t dst, s1, s2; bool same_src; } shapes[] = {
        {3, 1, 2, false}, /* distinct */
        {1, 1, 2, false}, /* dst == src1 */
        {2, 1, 2, false}, /* dst == src2 (non-commutative SSUB_CHK) */
        {3, 1, 1, true},  /* src1 == src2, distinct dst */
        {1, 1, 1, true},  /* dst == src1 == src2 */
    };
    const size_t nvals = sizeof(vals) / sizeof(vals[0]);
    const size_t nshapes = sizeof(shapes) / sizeof(shapes[0]);
    size_t cases = 0u;

    for (int op_idx = 0; op_idx < 2; ++op_idx) {
        TcIsaBinOp op = op_idx == 0 ? TISA_BIN_SADD_CHK : TISA_BIN_SSUB_CHK;
        for (size_t sh = 0u; sh < nshapes; ++sh) {
            StmtArena a = {0};
            TcIsaStmt *chk = bin_op(&a, op, TISA_TYPE_U64,
                                    shapes[sh].dst, shapes[sh].s1, shapes[sh].s2);
            TcIsaProgram p = {0};
            p.name = "checked_boundary";
            init_entry_u64(&p, shapes[sh].same_src ? (1u << 1) : ((1u << 1) | (1u << 2)));
            p.root = seq(&a, chk, ret_stmt(&a, TISA_OUTCOME_FIRED, shapes[sh].dst));

            char err[256] = {0};
            TcIsaX86 code = {0};
            assert(tisa_admit(&p, NULL, err, sizeof err));
            assert(tisa_x86_emit(&p, &code, err, sizeof err));
            assert_has_bin_span(&code, chk, "boundary");
            assert(tisa_x86_load(&code, err, sizeof err));

            for (size_t i = 0u; i < nvals; ++i) {
                for (size_t j = 0u; j < nvals; ++j) {
                    if (shapes[sh].same_src && j != i) continue;
                    int64_t x = vals[i], y = vals[j], exact = 0;
                    bool ov = op == TISA_BIN_SADD_CHK
                        ? __builtin_add_overflow(x, y, &exact)
                        : __builtin_sub_overflow(x, y, &exact);

                    TcIsaRuntimeFrame rf = {0}, xf = {0};
                    rf.fuel_budget = xf.fuel_budget = 100u;
                    uint64_t rregs[TISA_NUM_VREGS] = {0}, xregs[TISA_NUM_VREGS] = {0};
                    rregs[0] = (uint64_t)(uintptr_t)&rf;
                    xregs[0] = (uint64_t)(uintptr_t)&xf;
                    rregs[1] = xregs[1] = (uint64_t)x;
                    if (!shapes[sh].same_src)
                        rregs[2] = xregs[2] = (uint64_t)y;
                    uint64_t pre_dst = rregs[shapes[sh].dst];

                    TcIsaOutcome ro = tisa_run(&p, &rf, rregs);
                    TcIsaOutcome xo = tisa_x86_run(&p, &code, &xf, xregs);
                    TcIsaOutcome expect_o = ov ? TISA_OUTCOME_OVERFLOW : TISA_OUTCOME_FIRED;
                    uint64_t expect_ret = ov ? (uint64_t)TISA_OUTCOME_OVERFLOW : (uint64_t)exact;

                    assert(ro == expect_o && xo == expect_o);
                    assert(rf.status == (uint64_t)expect_o && xf.status == (uint64_t)expect_o);
                    assert(rf.ret_val == expect_ret && xf.ret_val == expect_ret);
                    assert(rf.fuel_used == 0u && xf.fuel_used == 0u);
                    if (ov) {
                        /* Reference interpreter must leave dst unmodified on overflow. */
                        assert(rregs[shapes[sh].dst] == pre_dst);
                    }
                    ++cases;
                }
            }
            tisa_x86_free(&code);
        }
    }
    printf("PASS: boundary matrix (%zu ref-vs-x86 cases across 5 register alias shapes)\n", cases);
}

/* 2. checked_overflow_exact: input state preserved, no wrapped write reaches memory,
 *    and window_extent never hoists a later out-of-bounds access past an overflowing op. */
static void test_input_state_and_window_order(void) {
    /* 2a: Overflowing op followed by STORE of dst leaves memory untouched. */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "overflow_no_store";
        p.nregions = 1u;
        p.regions[0] = (TcIsaRegionDecl){.region_id = 0, .mode = TISA_CAP_RW, .min_byte_len = 8, .align_bytes = 8, .name = "out"};
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, load_frame_ptr(&a, 4, 0),
                 seq(&a, imm_op(&a, TISA_TYPE_U64, 3, UINT64_C(0x1122334455667788)),
                 seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 1, 2),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_STORE, .ty = TISA_TYPE_U64, .subop = TISA_MEM_U64,
                                              .region_id = 0, .src1 = 4, .src2 = 3, .disp32 = 0}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 3)))));

        char err[256] = {0};
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));

        uint64_t rmem = UINT64_C(0xDEADBEEFCAFEBABE);
        uint64_t xmem = UINT64_C(0xDEADBEEFCAFEBABE);
        TcIsaRuntimeFrame rf = {0}, xf = {0};
        rf.s0_ptr = (uint64_t)(uintptr_t)&rmem; rf.s0_len = 8u; rf.fuel_budget = 10u;
        xf.s0_ptr = (uint64_t)(uintptr_t)&xmem; xf.s0_len = 8u; xf.fuel_budget = 10u;
        uint64_t rregs[TISA_NUM_VREGS] = {0}, xregs[TISA_NUM_VREGS] = {0};
        rregs[0] = (uint64_t)(uintptr_t)&rf; xregs[0] = (uint64_t)(uintptr_t)&xf;
        rregs[1] = xregs[1] = (uint64_t)INT64_MAX;
        rregs[2] = xregs[2] = 1u;

        assert(tisa_run(&p, &rf, rregs) == TISA_OUTCOME_OVERFLOW);
        assert(tisa_x86_run(&p, &code, &xf, xregs) == TISA_OUTCOME_OVERFLOW);
        assert(rmem == UINT64_C(0xDEADBEEFCAFEBABE));
        assert(xmem == UINT64_C(0xDEADBEEFCAFEBABE));
        assert(rregs[3] == UINT64_C(0x1122334455667788));
        tisa_x86_free(&code);
    }

    /* 2b: ADDR followed by overflowing SSUB_CHK followed by out-of-bounds LOAD:
     *     OVERFLOW must win over INVALID_INPUT (window_extent stops at checked BIN). */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "window_order";
        p.nregions = 1u;
        p.regions[0] = (TcIsaRegionDecl){.region_id = 0, .mode = TISA_CAP_RO, .min_byte_len = 8, .align_bytes = 8, .name = "in"};
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, load_frame_ptr(&a, 4, 0),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_ADDR, .ty = TISA_TYPE_PTR, .region_id = 0,
                                              .dst = 5, .src1 = 4, .src2 = 0xFFu, .disp32 = 0}),
                 seq(&a, bin_op(&a, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, 3, 1, 2),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64, .subop = TISA_MEM_U64,
                                              .region_id = 0, .dst = 6, .src1 = 5, .disp32 = 8}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 6)))));

        char err[256] = {0};
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));

        uint64_t mem = 42u;
        TcIsaRuntimeFrame rf = {0}, xf = {0};
        rf.s0_ptr = (uint64_t)(uintptr_t)&mem; rf.s0_len = 8u; rf.fuel_budget = 10u;
        xf.s0_ptr = (uint64_t)(uintptr_t)&mem; xf.s0_len = 8u; xf.fuel_budget = 10u;
        uint64_t rregs[TISA_NUM_VREGS] = {0}, xregs[TISA_NUM_VREGS] = {0};
        rregs[0] = (uint64_t)(uintptr_t)&rf; xregs[0] = (uint64_t)(uintptr_t)&xf;
        rregs[1] = xregs[1] = (uint64_t)INT64_MIN;
        rregs[2] = xregs[2] = 1u;

        assert(tisa_run(&p, &rf, rregs) == TISA_OUTCOME_OVERFLOW);
        assert(tisa_x86_run(&p, &code, &xf, xregs) == TISA_OUTCOME_OVERFLOW);
        assert(rf.status == TISA_OUTCOME_OVERFLOW && xf.status == TISA_OUTCOME_OVERFLOW);
        tisa_x86_free(&code);
    }
    printf("PASS: overflow preserves input state and failure ordering\n");
}

/* 3. FUND before overflowing op keeps its receipt; exhaustion_wins in straight-line and loops. */
static void test_fund_and_exhaustion(void) {
    /* 3a: Straight-line FUND 7 ; SADD_CHK ; FUND 11 */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "fund_checked";
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, fund_stmt(&a, 7u),
                 seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 1, 2),
                 seq(&a, fund_stmt(&a, 11u),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 3))));

        char err[256] = {0};
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));

        /* Enough budget for FUND 7 -> OVERFLOW keeps receipt 5 + 7 = 12. */
        {
            TcIsaRuntimeFrame rf = {.fuel_budget = 100u, .fuel_used = 5u};
            TcIsaRuntimeFrame xf = {.fuel_budget = 100u, .fuel_used = 5u};
            uint64_t rr[TISA_NUM_VREGS] = {0}, xr[TISA_NUM_VREGS] = {0};
            rr[0] = (uint64_t)(uintptr_t)&rf; xr[0] = (uint64_t)(uintptr_t)&xf;
            rr[1] = xr[1] = (uint64_t)INT64_MAX; rr[2] = xr[2] = 1u;
            assert(tisa_run(&p, &rf, rr) == TISA_OUTCOME_OVERFLOW);
            assert(tisa_x86_run(&p, &code, &xf, xr) == TISA_OUTCOME_OVERFLOW);
            assert(rf.fuel_used == 12u && xf.fuel_used == 12u);
            assert(rf.ret_val == TISA_OUTCOME_OVERFLOW && xf.ret_val == TISA_OUTCOME_OVERFLOW);
        }
        /* Insufficient budget for FUND 7 -> EXHAUSTED wins over overflow, receipt stays 5. */
        {
            TcIsaRuntimeFrame rf = {.fuel_budget = 11u, .fuel_used = 5u};
            TcIsaRuntimeFrame xf = {.fuel_budget = 11u, .fuel_used = 5u};
            uint64_t rr[TISA_NUM_VREGS] = {0}, xr[TISA_NUM_VREGS] = {0};
            rr[0] = (uint64_t)(uintptr_t)&rf; xr[0] = (uint64_t)(uintptr_t)&xf;
            rr[1] = xr[1] = (uint64_t)INT64_MAX; rr[2] = xr[2] = 1u;
            assert(tisa_run(&p, &rf, rr) == TISA_OUTCOME_EXHAUSTED);
            assert(tisa_x86_run(&p, &code, &xf, xr) == TISA_OUTCOME_EXHAUSTED);
            assert(rf.fuel_used == 5u && xf.fuel_used == 5u);
            assert(rf.ret_val == TISA_OUTCOME_EXHAUSTED && xf.ret_val == TISA_OUTCOME_EXHAUSTED);
        }
        tisa_x86_free(&code);
    }

    /* 3b: Hoisted loop: COUNT_LOOP v4 in 0..v3 (cap 16): FUND 3; SADD_CHK v1 v1 v2 */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "loop_fund_checked";
        init_entry_u64(&p, (1u << 1) | (1u << 2) | (1u << 3));
        const TcIsaStmt *body = seq(&a, fund_stmt(&a, 3u),
                                    bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 1, 1, 2));
        p.root = seq(&a, count_loop(&a, 4, 3, 16u, body), ret_stmt(&a, TISA_OUTCOME_FIRED, 1));

        char err[256] = {0};
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));
        /* Confirm the loop actually took the hoisted path for FUND so both paths are tested. */
        assert(code.nloops == 1u && code.loops[0].hoisted && code.loops[0].fund_units == 3u);

        static const struct { uint64_t budget; TcIsaOutcome expect; uint64_t used; } trials[] = {
            {100u, TISA_OUTCOME_OVERFLOW,  12u}, /* hoisted fast loop: 4 FUND(3) debits, 4th add overflows */
            {12u,  TISA_OUTCOME_OVERFLOW,  12u}, /* checked loop: pays 4th FUND(3)=12, then overflows */
            {11u,  TISA_OUTCOME_EXHAUSTED,  9u}, /* checked loop: 4th FUND(3) exhausts before overflow */
            {0u,   TISA_OUTCOME_EXHAUSTED,  0u}, /* zero allowance exhausts at iter 0 */
        };
        for (size_t k = 0u; k < sizeof(trials) / sizeof(trials[0]); ++k) {
            TcIsaRuntimeFrame rf = {.fuel_budget = trials[k].budget};
            TcIsaRuntimeFrame xf = {.fuel_budget = trials[k].budget};
            uint64_t rr[TISA_NUM_VREGS] = {0}, xr[TISA_NUM_VREGS] = {0};
            rr[0] = (uint64_t)(uintptr_t)&rf; xr[0] = (uint64_t)(uintptr_t)&xf;
            rr[1] = xr[1] = (uint64_t)(INT64_MAX - 3);
            rr[2] = xr[2] = 1u;
            rr[3] = xr[3] = 10u;
            TcIsaOutcome ro = tisa_run(&p, &rf, rr);
            TcIsaOutcome xo = tisa_x86_run(&p, &code, &xf, xr);
            assert(ro == trials[k].expect && xo == trials[k].expect);
            assert(rf.fuel_used == trials[k].used && xf.fuel_used == trials[k].used);
        }
        tisa_x86_free(&code);
    }
    printf("PASS: FUND receipt preservation and exhaustion_wins (straight-line + hoisted/checked loop)\n");
}

/* 4. Admission laws: v0 SYMBOLIC negative tests + CHECKED type/destination rules. */
static void test_admission_laws(void) {
    /* 4a: v0 as RETURN operand (both with and without v0 in init_reg_mask). */
    for (int with_mask = 0; with_mask < 2; ++with_mask) {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "return_v0";
        if (with_mask) {
            p.init_reg_mask = (1u << TISA_V0);
            p.init_reg_types[TISA_V0] = TISA_TYPE_PTR;
            p.init_reg_region[TISA_V0] = TISA_REGION_FRAME;
        }
        p.root = ret_stmt(&a, TISA_OUTCOME_FIRED, TISA_V0);
        assert_admit_fails(&p, with_mask ? "RETURN v0 (masked)" : "RETURN v0 (unmasked)");
    }

    /* 4b: MOV x v0 */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.name = "mov_v0";
        p.root = seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_MOV, .ty = TISA_TYPE_U64, .dst = 1, .src1 = TISA_V0}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 1));
        assert_admit_fails(&p, "MOV v1 v0");
    }

    /* 4c: BIN ADD / SADD_CHK / SSUB_CHK reading v0 */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = seq(&a, bin_op(&a, TISA_BIN_ADD, TISA_TYPE_U64, 2, TISA_V0, 1),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 2));
        assert_admit_fails(&p, "BIN ADD v2 v0 v1");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 2, TISA_V0, 1),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 2));
        assert_admit_fails(&p, "BIN SADD_CHK v2 v0 v1");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = seq(&a, bin_op(&a, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, 2, 1, TISA_V0),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 2));
        assert_admit_fails(&p, "BIN SSUB_CHK v2 v1 v0");
    }

    /* 4d: SHIFT / CMP / ADDR / non-frame LOAD / STORE / IF / LOOP reading or writing v0 */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.root = seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_SHIFT, .subop = TISA_SHIFT_SHL, .ty = TISA_TYPE_U64,
                                              .dst = 1, .src1 = TISA_V0, .bit_width = 1}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 1));
        assert_admit_fails(&p, "SHIFT v1 v0");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_CMP, .subop = TISA_CMP_EQ, .ty = TISA_TYPE_U64,
                                              .dst = 2, .src1 = TISA_V0, .src2 = 1}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 2));
        assert_admit_fails(&p, "CMP v2 v0 v1");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.nregions = 1u;
        p.regions[0] = (TcIsaRegionDecl){.region_id = 0, .mode = TISA_CAP_RW, .min_byte_len = 8, .align_bytes = 8};
        p.root = seq(&a, load_frame_ptr(&a, 1, 0),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_STORE, .ty = TISA_TYPE_U64, .subop = TISA_MEM_U64,
                                              .region_id = 0, .src1 = 1, .src2 = TISA_V0, .disp32 = 0}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 1)));
        assert_admit_fails(&p, "STORE value v0");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.root = seq(&a, imm_op(&a, TISA_TYPE_U64, 1, 0),
                     if_stmt(&a, TISA_V0, ret_stmt(&a, TISA_OUTCOME_FIRED, 1), ret_stmt(&a, TISA_OUTCOME_FIRED, 1)));
        assert_admit_fails(&p, "IF v0");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.root = seq(&a, imm_op(&a, TISA_TYPE_U64, 1, 0),
                 seq(&a, count_loop(&a, 2, TISA_V0, 4u, NULL),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 1)));
        assert_admit_fails(&p, "COUNT_LOOP bound v0");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.root = seq(&a, imm_op(&a, TISA_TYPE_U64, TISA_V0, 0),
                     seq(&a, imm_op(&a, TISA_TYPE_U64, 1, 0),
                         ret_stmt(&a, TISA_OUTCOME_FIRED, 1)));
        assert_admit_fails(&p, "IMM write v0");
    }

    /* 4e: Frame LOAD from v0 remains admitted (both with and without v0 in init_reg_mask). */
    for (int with_mask = 0; with_mask < 2; ++with_mask) {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.nregions = 1u;
        p.regions[0] = (TcIsaRegionDecl){.region_id = 0, .mode = TISA_CAP_RO, .min_byte_len = 8, .align_bytes = 8};
        if (with_mask) {
            p.init_reg_mask = (1u << TISA_V0);
            p.init_reg_types[TISA_V0] = TISA_TYPE_PTR;
            p.init_reg_region[TISA_V0] = TISA_REGION_FRAME;
        }
        p.root = seq(&a, load_frame_ptr(&a, 1, 0),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64, .subop = TISA_MEM_U64,
                                              .region_id = 0, .dst = 2, .src1 = 1, .disp32 = 0}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 2)));
        char err[256] = {0};
        assert(tisa_admit(&p, NULL, err, sizeof err));
    }

    /* 4f: CHECKED refuses every non-U64 instruction type (U32Z, I32S, BOOL, PTR, UNINIT). */
    static const TcIsaValType bad_tys[] = {
        TISA_TYPE_UNINIT, TISA_TYPE_U32Z, TISA_TYPE_I32S, TISA_TYPE_BOOL, TISA_TYPE_PTR
    };
    for (int op_idx = 0; op_idx < 2; ++op_idx) {
        TcIsaBinOp op = op_idx == 0 ? TISA_BIN_SADD_CHK : TISA_BIN_SSUB_CHK;
        for (size_t k = 0u; k < sizeof(bad_tys) / sizeof(bad_tys[0]); ++k) {
            StmtArena a = {0};
            TcIsaProgram p = {0};
            init_entry_u64(&p, (1u << 1) | (1u << 2));
            p.root = seq(&a, bin_op(&a, op, bad_tys[k], 3, 1, 2), ret_stmt(&a, TISA_OUTCOME_FIRED, 3));
            assert_admit_fails(&p, "CHECKED non-U64 type");
        }
    }

    /* 4g: CHECKED refuses untyped operands, locked destination, and RETURN OVERFLOW. */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 1, 7),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 3));
        assert_admit_fails(&p, "CHECKED untyped src2");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, count_loop(&a, 3, 1, 4u, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 1, 2)),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 3));
        assert_admit_fails(&p, "CHECKED writes locked loop index");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, 1u << 1);
        p.root = ret_stmt(&a, TISA_OUTCOME_OVERFLOW, 1);
        assert_admit_fails(&p, "RETURN TISA_OUTCOME_OVERFLOW");
    }

    /* 4h: CHECKED destination becomes U64 (drops BOOL and PTR types). */
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, imm_op(&a, TISA_TYPE_BOOL, 3, 1u),
                 seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 1, 2),
                     if_stmt(&a, 3, ret_stmt(&a, TISA_OUTCOME_FIRED, 1), ret_stmt(&a, TISA_OUTCOME_FIRED, 2))));
        assert_admit_fails(&p, "CHECKED overwrites BOOL with U64");
    }
    {
        StmtArena a = {0};
        TcIsaProgram p = {0};
        p.nregions = 1u;
        p.regions[0] = (TcIsaRegionDecl){.region_id = 0, .mode = TISA_CAP_RO, .min_byte_len = 8, .align_bytes = 8};
        init_entry_u64(&p, (1u << 1) | (1u << 2));
        p.root = seq(&a, load_frame_ptr(&a, 3, 0),
                 seq(&a, bin_op(&a, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, 3, 1, 2),
                 seq(&a, ins(&a, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64, .subop = TISA_MEM_U64,
                                              .region_id = 0, .dst = 4, .src1 = 3, .disp32 = 0}),
                     ret_stmt(&a, TISA_OUTCOME_FIRED, 4))));
        assert_admit_fails(&p, "CHECKED overwrites PTR with U64");
    }

    printf("PASS: admission laws (v0 symbolic + CHECKED U64/destination/RETURN refusal)\n");
}

/* 5. tisa_print and tisa_load round-trip in both HOL and S-expression styles. */
static void test_print_load_roundtrip(void) {
    StmtArena a = {0};
    TcIsaProgram orig = {0};
    orig.name = "checked_roundtrip";
    init_entry_u64(&orig, (1u << 1) | (1u << 2) | (1u << 3));
    orig.root = seq(&a, bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 4, 1, 2),
                seq(&a, bin_op(&a, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, 5, 4, 3),
                    ret_stmt(&a, TISA_OUTCOME_FIRED, 5)));

    static const TcIsaTextStyle styles[2] = {TISA_TEXT_HOL, TISA_TEXT_SEXPR};
    for (int si = 0; si < 2; ++si) {
        char *buf1 = NULL, *buf2 = NULL;
        size_t len1 = 0u, len2 = 0u;
        FILE *f1 = open_memstream(&buf1, &len1);
        assert(f1 && tisa_print_program(f1, styles[si], &orig));
        fclose(f1);

        assert(strstr(buf1, "BinSAddChk") != NULL);
        assert(strstr(buf1, "BinSSubChk") != NULL);

        TisaProgram loaded = {0};
        TcIsaTextStyle parsed_style = TISA_TEXT_HOL;
        TisaTextError perr = {0};
        assert(tisa_detect_style(buf1, len1, &parsed_style));
        assert(parsed_style == styles[si]);
        assert(tisa_parse(buf1, len1, parsed_style, &loaded, &perr));

        char err[256] = {0};
        assert(tisa_admit(&loaded.prog, NULL, err, sizeof err));

        FILE *f2 = open_memstream(&buf2, &len2);
        assert(f2 && tisa_print_program(f2, styles[si], &loaded.prog));
        fclose(f2);
        assert(len1 == len2 && memcmp(buf1, buf2, len1) == 0);

        /* Execute loaded program: non-overflow and overflow on both ref and x86. */
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&loaded.prog, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));

        TcIsaRuntimeFrame rf = {.fuel_budget = 10u}, xf = {.fuel_budget = 10u};
        uint64_t rr[TISA_NUM_VREGS] = {0}, xr[TISA_NUM_VREGS] = {0};
        rr[0] = (uint64_t)(uintptr_t)&rf; xr[0] = (uint64_t)(uintptr_t)&xf;
        rr[1] = xr[1] = 100u; rr[2] = xr[2] = 50u; rr[3] = xr[3] = 8u;
        assert(tisa_run(&loaded.prog, &rf, rr) == TISA_OUTCOME_FIRED && rf.ret_val == 142u);
        assert(tisa_x86_run(&loaded.prog, &code, &xf, xr) == TISA_OUTCOME_FIRED && xf.ret_val == 142u);

        rr[1] = xr[1] = (uint64_t)INT64_MIN; rr[2] = xr[2] = 0u; rr[3] = xr[3] = 1u;
        assert(tisa_run(&loaded.prog, &rf, rr) == TISA_OUTCOME_OVERFLOW && rf.ret_val == TISA_OUTCOME_OVERFLOW);
        assert(tisa_x86_run(&loaded.prog, &code, &xf, xr) == TISA_OUTCOME_OVERFLOW && xf.ret_val == TISA_OUTCOME_OVERFLOW);

        tisa_x86_free(&code);
        tisa_program_free(&loaded);
        free(buf1);
        free(buf2);
    }

    /* Negative codec controls (matching SourceSyntaxCodec): */
    {
        TisaProgram loaded = {0};
        TisaTextError perr = {0};
        const char *bad1 = "(TProg () () (TSeq (TInstr (TBin BinSAddChk TyI32S 3 1 2)) (TReturn 1 3)))";
        const char *bad2 = "(TProg () () (TSeq (TInstr (TBin BinSSubChk TyU32Z 3 1 2)) (TReturn 1 3)))";
        const char *bad3 = "(TProg () () (TReturn 6 3))";
        const char *ok_parse_bad_admit =
            "(TProg () ((1 TyU64 0) (2 TyU64 0)) (TSeq (TInstr (TBin BinSAddChk TyU64 3 1 2)) (TReturn 5 3)))";
        assert(!tisa_parse(bad1, strlen(bad1), TISA_TEXT_SEXPR, &loaded, &perr));
        assert(!tisa_parse(bad2, strlen(bad2), TISA_TEXT_SEXPR, &loaded, &perr));
        assert(!tisa_parse(bad3, strlen(bad3), TISA_TEXT_SEXPR, &loaded, &perr));
        /* Outcome 5 parses syntactically (0..5), then admission refuses it in TReturn. */
        assert(tisa_parse(ok_parse_bad_admit, strlen(ok_parse_bad_admit), TISA_TEXT_SEXPR, &loaded, &perr));
        assert_admit_fails(&loaded.prog, "parsed TReturn 5");
        tisa_program_free(&loaded);

        /* Printer rejects non-U64 checked op. */
        StmtArena bad_a = {0};
        TcIsaProgram bad_p = {0};
        bad_p.root = bin_op(&bad_a, TISA_BIN_SADD_CHK, TISA_TYPE_I32S, 3, 1, 2);
        char *buf = NULL;
        size_t len = 0u;
        FILE *f = open_memstream(&buf, &len);
        assert(f);
        assert(!tisa_print_program(f, TISA_TEXT_SEXPR, &bad_p));
        fclose(f);
        free(buf);
    }
    printf("PASS: tisa_print/tisa_load HOL + S-expr round-trip and negative codec controls\n");
}

/* The same comparison and conditional occur twice. The first Boolean is
 * overwritten. The second must survive the branch for RETURN. */
static void test_shared_condition(void) {
    StmtArena a = {0};
    TcIsaProgram p = {.name = "shared_condition"};
    init_entry_u64(&p, 1u << 1);
    const TcIsaStmt *test = ins(&a, (TcIsaInstr){.op = TISA_OP_CMP, .ty = TISA_TYPE_U64,
        .subop = TISA_CMP_EQ, .dst = 2, .src1 = 1, .bit_width = 1, .imm64 = 7});
    const TcIsaStmt *choose = if_stmt(&a, 2, fund_stmt(&a, 1), fund_stmt(&a, 2));
    const TcIsaStmt *part = seq(&a, test, choose);
    p.root = seq(&a, imm_op(&a, TISA_TYPE_BOOL, 2, 0),
             seq(&a, part, seq(&a, part, ret_stmt(&a, TISA_OUTCOME_FIRED, 2))));
    char err[256] = {0};
    TcIsaX86 code = {0};
    assert(tisa_x86_emit(&p, &code, err, sizeof err));
    assert(tisa_x86_load(&code, err, sizeof err));
    char (*paths)[256] = calloc(code.nspans, sizeof *paths);
    assert(paths && tisa_span_paths(&p, &code, paths) == code.nspans);
    size_t seen = 0;
    for (size_t i = 0; i < code.nspans; ++i) {
        if (code.spans[i].stmt != test) continue;
        assert(!strcmp(code.spans[i].template_name, seen ? "CMP" : "CMP-FLAGS"));
        assert(!strcmp(paths[i], seen ? "1.1.0.0" : "1.0.0"));
        ++seen;
    }
    assert(seen == 2);
    free(paths);
    /* What compile maps is what emit_fast shows. */
    TcIsaX86 run = {0}, shown = {0};
    assert(tisa_x86_compile(&p, &run, err, sizeof err));
    assert(tisa_x86_emit_fast(&p, &shown, err, sizeof err));
    assert(run.code && run.len == shown.len && !memcmp(run.code, shown.bytes, run.len));
    tisa_x86_free(&shown);
    assert(!run.bytes && !run.spans && !run.loops && !run.nspans && !run.nloops);
    assert(!tisa_x86_load(&run, err, sizeof err));
    for (unsigned x = 6; x <= 7; ++x) {
        for (unsigned budget = 0; budget <= 4; ++budget) {
            TcIsaRuntimeFrame rf = {.fuel_budget = budget}, xf = rf;
            uint64_t rr[TISA_NUM_VREGS] = {(uintptr_t)&rf, x};
            uint64_t xr[TISA_NUM_VREGS] = {(uintptr_t)&xf, x};
            TcIsaOutcome ro = tisa_run(&p, &rf, rr);
            TcIsaOutcome xo = tisa_x86_run(&p, &code, &xf, xr);
            assert(ro == xo && rf.status == xf.status && rf.fuel_used == xf.fuel_used);
            if (ro == TISA_OUTCOME_FIRED) assert(rf.ret_val == (x == 7));
            assert(rf.ret_val == xf.ret_val);
            TcIsaRuntimeFrame cf = {.fuel_budget = budget};
            uint64_t cr[TISA_NUM_VREGS] = {(uintptr_t)&cf, x};
            assert(tisa_x86_run(&p, &run, &cf, cr) == ro);
            assert(cf.ret_val == rf.ret_val && cf.fuel_used == rf.fuel_used);
        }
    }
    tisa_x86_free(&run);
    tisa_x86_free(&code);
    puts("PASS: shared conditions retain each continuation's value and source path");
}

/* A short immediate must have the same signed value as the literal it
 * replaces. Subtraction cannot exchange operands. When the literal itself
 * is live after the arithmetic its register must still be written. */
static void test_checked_literals(void) {
    static const int64_t constants[] = {
        INT64_MIN, INT32_MIN - INT64_C(1), INT32_MIN, -129, -128, -1,
        0, 1, 127, 128, INT32_MAX, INT32_MAX + INT64_C(1), UINT32_MAX, INT64_MAX
    };
    static const int64_t inputs[] = {INT64_MIN, -1, 0, 1, INT64_MAX};
    static const struct { uint8_t dst, lhs, rhs, result; } cases[] = {
        {1, 1, 2, 1}, {2, 1, 2, 2}, {3, 1, 2, 3}, {3, 2, 1, 3},
        {2, 2, 2, 2}, {3, 1, 2, 2}
    };
    size_t folded = 0, checked = 0;
    for (unsigned op = 0; op < 2; ++op)
    for (size_t i = 0; i < sizeof constants / sizeof *constants; ++i)
    for (size_t j = 0; j < sizeof cases / sizeof *cases; ++j) {
        StmtArena a = {0};
        TcIsaProgram p = {.name = "checked_literal"};
        init_entry_u64(&p, 1u << 1);
        int64_t k = constants[i];
        TcIsaBinOp which = op ? TISA_BIN_SSUB_CHK : TISA_BIN_SADD_CHK;
        TcIsaStmt *lit = imm_op(&a, TISA_TYPE_U64, 2, (uint64_t)k);
        TcIsaStmt *sum = bin_op(&a, which, TISA_TYPE_U64, cases[j].dst, cases[j].lhs, cases[j].rhs);
        p.root = seq(&a, lit, seq(&a, sum, ret_stmt(&a, TISA_OUTCOME_FIRED, cases[j].result)));
        TcIsaX86 code = {0};
        char err[160] = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(tisa_x86_load(&code, err, sizeof err));
        bool immediate = false;
        for (size_t q = 0; q < code.nspans; ++q)
            if (code.spans[q].stmt == sum && !strcmp(code.spans[q].template_name, "BIN-CHECKED-IMM"))
                immediate = true;
        bool fits = k >= INT32_MIN && k <= INT32_MAX;
        bool expected = fits && (j < 3 || (j == 3 && !op));
        assert(immediate == expected);
        folded += immediate;
        for (size_t x = 0; x < sizeof inputs / sizeof *inputs; ++x) {
            TcIsaRuntimeFrame rf = {0}, xf = {0};
            uint64_t rr[TISA_NUM_VREGS] = {(uintptr_t)&rf, (uint64_t)inputs[x]};
            uint64_t xr[TISA_NUM_VREGS] = {(uintptr_t)&xf, (uint64_t)inputs[x]};
            TcIsaOutcome ro = tisa_run(&p, &rf, rr);
            assert(tisa_x86_run(&p, &code, &xf, xr) == ro);
            assert(xf.status == rf.status && xf.ret_val == rf.ret_val && xf.fuel_used == rf.fuel_used);
            ++checked;
        }
        tisa_x86_free(&code);
    }
    printf("PASS: %zu checked literal cases, %zu instructions with immediate operands\n", checked, folded);
}

/* Two values cross the loop back edge. The Boolean decides whether to add
 * the previous literal, and the next comparison sets the early-exit guard. */
static void test_loop_continuations(void) {
    for (unsigned early = 0; early < 2; ++early) {
        StmtArena a = {0};
        TcIsaProgram p = {.name = "loop_continuations"};
        init_entry_u64(&p, 1u << 1);
        const TcIsaStmt *add = bin_op(&a, TISA_BIN_SADD_CHK, TISA_TYPE_U64, 3, 3, 5);
        const TcIsaStmt *test = ins(&a, (TcIsaInstr){.op = TISA_OP_CMP, .ty = TISA_TYPE_U64,
            .subop = TISA_CMP_EQ, .dst = 2, .src1 = 4, .bit_width = 1, .imm64 = 0});
        const TcIsaStmt *choose = if_stmt(&a, 2, fund_stmt(&a, 1), fund_stmt(&a, 2));
        const TcIsaStmt *body = seq(&a, if_stmt(&a, 2, add, NULL),
            seq(&a, imm_op(&a, TISA_TYPE_U64, 5, 1), seq(&a, add, seq(&a, test, choose))));
        TcIsaStmt *loop;
        if (early) {
            loop = mk(&a);
            loop->kind = TISA_CTRL_EARLY_EXIT_LOOP;
            loop->u.early_exit_loop.idx_reg = 4;
            loop->u.early_exit_loop.bound_reg = 1;
            loop->u.early_exit_loop.cont_reg = 2;
            loop->u.early_exit_loop.max_iters = 5;
            loop->u.early_exit_loop.body = body;
        } else {
            loop = count_loop(&a, 4, 1, 5, body);
        }
        p.root = seq(&a, imm_op(&a, TISA_TYPE_BOOL, 2, early),
            seq(&a, imm_op(&a, TISA_TYPE_U64, 3, 0), seq(&a, imm_op(&a, TISA_TYPE_U64, 5, 7),
            seq(&a, loop, ret_stmt(&a, TISA_OUTCOME_FIRED, 3)))));
        char err[160] = {0};
        TcIsaX86 code = {0};
        assert(tisa_x86_emit(&p, &code, err, sizeof err));
        assert(code.nloops == 1 && code.loops[0].hoisted);
        assert(tisa_x86_load(&code, err, sizeof err));
        for (unsigned n = 0; n <= 6; ++n) {
            for (unsigned budget = 0; budget <= 15; ++budget) {
                TcIsaRuntimeFrame rf = {.fuel_budget = budget}, xf = rf;
                uint64_t rr[TISA_NUM_VREGS] = {(uintptr_t)&rf, n};
                uint64_t xr[TISA_NUM_VREGS] = {(uintptr_t)&xf, n};
                TcIsaOutcome ro = tisa_run(&p, &rf, rr);
                assert(tisa_x86_run(&p, &code, &xf, xr) == ro);
                assert(xf.status == rf.status && xf.fuel_used == rf.fuel_used && xf.ret_val == rf.ret_val);
                if (ro == TISA_OUTCOME_FIRED) {
                    unsigned expected = early ? (n == 0 ? 0 : n == 1 ? 8 : 10) : n + (n > 1);
                    assert(xf.ret_val == expected);
                }
            }
        }
        tisa_x86_free(&code);
    }
    puts("PASS: counted and early loops retain live values in both copies at every budget");
}

static void test_deep_image_paths(void) {
    enum { DEPTH = 160 };
    TcIsaArena arena = {0};
    TcIsaProgram p = {.name = "long_path"};
    init_entry_u64(&p, 1u << 1);
    p.root = tisa_stmt_return(&arena, TISA_OUTCOME_FIRED, 1);
    char expected[2 * DEPTH];
    for (unsigned i = 0; i < DEPTH; ++i) {
        TcIsaStmt *charge = tisa_stmt_new(&arena, TISA_CTRL_FUND);
        assert(charge);
        charge->u.fund.units = 1;
        p.root = tisa_stmt_seq(&arena, charge, p.root);
        expected[2*i] = '1';
        expected[2*i+1] = i+1 == DEPTH ? '\0' : '.';
    }
    assert(!arena.failed);
    TcIsaX86 code;
    char why[160] = {0};
    assert(tisa_x86_emit(&p, &code, why, sizeof why));
    char (*paths)[256] = calloc(code.nspans, sizeof *paths);
    assert(paths && !tisa_span_paths(&p, &code, paths));
    free(paths);
    char *text = NULL;
    size_t size = 0;
    FILE *f = open_memstream(&text, &size);
    assert(f && tisa_print_image_record(f, p.name, &p, &code));
    assert(!fclose(f));
    assert(strstr(text, expected));
    free(text);
    tisa_x86_free(&code);
    tisa_arena_free(&arena);
    puts("PASS: image records preserve paths longer than the fixed-size lookup slots");
}

int main(void) {
    test_boundary_matrix();
    test_input_state_and_window_order();
    test_fund_and_exhaustion();
    test_admission_laws();
    test_print_load_roundtrip();
    test_shared_condition();
    test_checked_literals();
    test_loop_continuations();
    test_deep_image_paths();
    printf("ALL t-ISA checked arithmetic & v0 symbolic tests PASSED\n");
    return 0;
}
