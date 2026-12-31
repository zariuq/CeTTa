/* An external frontend needs only the public t-ISA headers and library.
 * This leaf takes the smaller of two unsigned lengths. Each operation has
 * one explicit unit of work. Its source storage dies before the first run. */
#include "tisa_builder.h"
#include "tisa_x86.h"

#include <assert.h>
#include <stdio.h>

static const TcIsaStmt *charge(TcIsaArena *a, TcIsaInstr i) {
    TcIsaStmt *fund = tisa_stmt_new(a, TISA_CTRL_FUND);
    if (fund) fund->u.fund.units = 1;
    return tisa_stmt_seq(a, fund, tisa_stmt_instr(a, i));
}

static void prefix_length(TcIsaValType type) {
    TcIsaProgram p = {.name = "prefix_length", .init_reg_mask = 6};
    p.init_reg_types[1] = p.init_reg_types[2] = type;
    TcIsaArena a;
    tisa_arena_init(&a, 2);  /* deliberately cross block boundaries */
    const TcIsaStmt *test = charge(&a, (TcIsaInstr){
        .op = TISA_OP_CMP, .ty = type, .dst = 6, .src1 = 1, .src2 = 2,
        .subop = TISA_CMP_ULE});
    const TcIsaStmt *select = charge(&a, (TcIsaInstr){
        .op = TISA_OP_SELECT, .ty = type, .dst = 7, .src1 = 1, .src2 = 2, .src3 = 6});
    p.root = tisa_stmt_seq(&a, test, tisa_stmt_seq(&a, select,
        tisa_stmt_return(&a, TISA_OUTCOME_FIRED, 7)));
    assert(!a.failed);
    TcIsaX86 image = {0};
    char why[160] = {0};
    assert(tisa_x86_compile(&p, &image, why, sizeof why));
    tisa_arena_free(&a);
    p.root = NULL;

    static const uint64_t edge[] = {0, 1, 2, UINT32_MAX, UINT64_C(1) << 32,
                                    INT64_MAX, UINT64_C(1) << 63, UINT64_MAX};
    size_t n = sizeof edge / sizeof *edge;
    for (size_t i = 0; i < n; ++i)
        for (size_t j = 0; j < n; ++j)
            for (unsigned budget = 0; budget <= 3; ++budget) {
                TcIsaRuntimeFrame f = {.fuel_budget = budget};
                uint64_t v[TISA_NUM_VREGS] = {(uintptr_t)&f, edge[i], edge[j]};
                bool invalid = type == TISA_TYPE_U32Z && (edge[i] > UINT32_MAX || edge[j] > UINT32_MAX);
                TcIsaOutcome expected = invalid ? TISA_OUTCOME_INVALID_INPUT
                    : budget < 2 ? TISA_OUTCOME_EXHAUSTED : TISA_OUTCOME_FIRED;
                assert(tisa_x86_run(&p, &image, &f, v) == expected);
                assert(f.status == expected);
                assert(f.fuel_used == (invalid ? 0 : budget < 2 ? budget : 2));
                uint64_t length = edge[i] < edge[j] ? edge[i] : edge[j];
                assert(f.ret_val == (expected == TISA_OUTCOME_FIRED ? length : expected));
            }
    tisa_x86_free(&image);
}

int main(void) {
    prefix_length(TISA_TYPE_U64);
    prefix_length(TISA_TYPE_U32Z);
    TcIsaArena a;
    tisa_arena_init(&a, SIZE_MAX);
    assert(!tisa_stmt_return(&a, TISA_OUTCOME_FIRED, 1) && a.failed);
    tisa_arena_free(&a);
    puts("PASS: standalone t-ISA client, unsigned lengths, admission and exact work");
    return 0;
}
