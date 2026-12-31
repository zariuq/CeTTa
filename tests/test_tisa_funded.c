/* Check wire compatibility, literal selection and loop observations against
 * independent arithmetic, concrete traces and malformed programs. */
#define _POSIX_C_SOURCE 200809L
#include "tisa_load.h"
#include "tisa_shapes.h"

#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <string.h>

#define ST(kind_, field, ...) (&(TcIsaStmt){.kind = TISA_CTRL_##kind_, .u.field = {__VA_ARGS__}})
#define INS(code, ...) ST(INSTR, instr, .op = TISA_OP_##code, __VA_ARGS__)
#define SEQ(a, b) ST(SEQ, seq, (a), (b))
#define IF(c, a, b) ST(IF, if_cond, (c), (a), (b))
#define IMM(d, k) INS(IMM, .ty = TISA_TYPE_U64, .dst = (d), .imm64 = (k))
#define BOOL(d, k) INS(IMM, .ty = TISA_TYPE_BOOL, .dst = (d), .imm64 = (k))
#define RET(r) ST(RETURN, ret, TISA_OUTCOME_FIRED, (r))
#define PAUSE(r) ST(RETURN, ret, TISA_OUTCOME_UNSUPPORTED, (r))
#define FUND(u) ST(FUND, fund, (u))
#define PAID(u, b, p) ST(FUNDED_LOOP, funded_loop, (u), (b), (p))
#define LEAVE (&(TcIsaStmt){.kind = TISA_CTRL_LEAVE})
#define BIN(op_, ty_, d, s, k) INS(BIN, .subop = (op_), .ty = (ty_), .dst = (d), \
                                  .src1 = (s), .src2 = UINT8_MAX, .bit_width = 1, .imm64 = (k))
#define ADD(r, k) BIN(TISA_BIN_ADD, TISA_TYPE_U64, (r), (r), (k))
#define EQ(d, x, y) INS(CMP, .ty = TISA_TYPE_U64, .subop = TISA_CMP_EQ, .dst = (d), .src1 = (x), .src2 = (y))
#define FRAME(r, fld) INS(LOAD, .ty = TISA_TYPE_U64, .dst = (r), .region_id = TISA_REGION_FRAME, \
                          .subop = TISA_MEM_U64, .disp32 = offsetof(TcIsaRuntimeFrame, fld))

_Static_assert(TISA_CTRL_FUND == 6 && TISA_CTRL_FUNDED_LOOP == 7 && TISA_CTRL_LEAVE == 8,
               "control tags on the wire");
_Static_assert(TISA_OP_BIN == 2 && TISA_OP_CMP == 8 && TISA_BIN_SSUB_CHK == 7,
               "existing instruction tags");
_Static_assert(sizeof(TcIsaInstr) == 32 && sizeof(TcIsaStmt) == 40, "existing LP64 statement layout");

static unsigned observations, refusals;

static TcIsaProgram program(const TcIsaStmt *root) {
    return (TcIsaProgram){.root = root, .init_reg_mask = 6,
                          .init_reg_types = {[1] = TISA_TYPE_U64, [2] = TISA_TYPE_U64}};
}

static TcIsaX86 build(const TcIsaProgram *p) {
    char why[256];
    TcIsaX86 image = {0};
    if (!tisa_x86_emit(p, &image, why, sizeof why) || !tisa_x86_load(&image, why, sizeof why)) {
        fprintf(stderr, "cannot build test program: %s\n", why);
        abort();
    }
    size_t off = 0;
    for (size_t j = 0; j < image.nspans; ++j) {
        assert(image.spans[j].offset == off);
        off += image.spans[j].length;
    }
    assert(off == image.len);
    return image;
}

static void reject(TcIsaProgram p) {
    TcIsaX86 image = {0};
    char why[256];
    assert(!tisa_admit(&p, NULL, why, sizeof why) && *why);
    assert(!tisa_x86_emit(&p, &image, why, sizeof why) && *why);
    assert(!image.bytes && !image.code);
    ++refusals;
}

static void check(const TcIsaProgram *program, const TcIsaX86 *image, uint64_t x, uint64_t y,
                  uint64_t budget, uint64_t start, TcIsaOutcome status, uint64_t result, uint64_t receipt) {
    for (unsigned native = 0; native <= 1; ++native) {
        TcIsaRuntimeFrame frame = {.fuel_budget = budget, .fuel_used = start};
        uint64_t regs[TISA_NUM_VREGS] = {(uintptr_t)&frame, x, y};
        TcIsaOutcome got = native ? tisa_x86_run(program, image, &frame, regs) : tisa_run(program, &frame, regs);
        if (got != status || frame.status != status || frame.ret_val != result ||
            frame.fuel_budget != budget || frame.fuel_used != receipt) {
            fprintf(stderr, "%s run (%" PRIu64 ", %" PRIu64 ") at %" PRIu64 "/%" PRIu64
                    " got (%d, %" PRIu64 ", %" PRIu64 "), expected (%d, %" PRIu64 ", %" PRIu64 ")\n",
                    native ? "native" : "reference", x, y, start, budget, got, frame.ret_val, frame.fuel_used,
                    status, result, receipt);
            abort();
        }
    }
    ++observations;
}

/* Signed overflow changes the result's sign relative to two same-sign
 * summands (or the minuend of an opposite-sign difference). */
static uint64_t expected(unsigned op, TcIsaValType ty, uint64_t a, uint64_t b, TcIsaOutcome *status) {
    uint64_t r;
    *status = TISA_OUTCOME_FIRED;
    switch (op) {
    case TISA_BIN_ADD: r = a + b; break;
    case TISA_BIN_SUB: r = a - b; break;
    case TISA_BIN_AND: r = a & b; break;
    case TISA_BIN_OR: r = a | b; break;
    case TISA_BIN_XOR: r = a ^ b; break;
    case TISA_BIN_MULLO: r = a * b; break;
    case TISA_BIN_SADD_CHK:
        r = a + b;
        if (((a ^ r) & (b ^ r)) >> 63) *status = TISA_OUTCOME_OVERFLOW;
        break;
    case TISA_BIN_SSUB_CHK:
        r = a - b;
        if (((a ^ r) & (a ^ b)) >> 63) *status = TISA_OUTCOME_OVERFLOW;
        break;
    default: abort();
    }
    if (*status == TISA_OUTCOME_OVERFLOW) return *status;
    if (ty == TISA_TYPE_U32Z) r &= UINT32_MAX;
    if (ty == TISA_TYPE_I32S) r = (r & UINT32_MAX) | ((r & (UINT64_C(1) << 31)) ? UINT64_C(0xffffffff00000000) : 0);
    return r;
}

static void binary_matrix(void) {
    const uint64_t operands[] = {
        0, 1, 127, 128, UINT64_C(0xffffffffffffff80), UINT64_C(0xffffffffffffff7f),
        INT32_MAX, UINT64_C(0x80000000), UINT32_MAX, UINT64_C(0x100000000),
        UINT64_C(0xffffffff80000000), UINT64_C(0xffffffff7fffffff), INT64_MAX, UINT64_C(1) << 63, UINT64_MAX
    };
    const TcIsaValType types[] = {TISA_TYPE_U64, TISA_TYPE_I32S, TISA_TYPE_U32Z, TISA_TYPE_BOOL};
    for (unsigned op = 0; op < 8; ++op) {
        bool boolean = op == TISA_BIN_AND || op == TISA_BIN_OR || op == TISA_BIN_XOR;
        for (size_t kind = 0; kind < TISA_LEN(types); ++kind) {
            TcIsaValType type = types[kind];
            if (type == TISA_TYPE_BOOL && !boolean) continue;
            if (op >= 6 && type != TISA_TYPE_U64) continue;
            const size_t count = type == TISA_TYPE_BOOL ? 2 : TISA_LEN(operands);
            for (size_t j = 0; j < count; ++j) for (unsigned alias = 0; alias < 2; ++alias) {
                uint8_t dst = alias ? 1 : 11;
                const uint64_t k = operands[j];
                const TcIsaStmt *bin = BIN(op, type, dst, 1, k);
                TcIsaProgram p = program(SEQ(bin, RET(dst)));
                if (type == TISA_TYPE_BOOL) p.init_reg_types[1] = TISA_TYPE_BOOL;
                TcIsaAdmission info;
                assert(tisa_admit(&p, &info, NULL, 0));
                assert(info.read_regs == ((1u << 1) | (1u << dst)) && info.written_regs == (1u << dst));
                TcIsaX86 code = build(&p);
                assert(code.spans[1].stmt == bin && !strcmp(code.spans[1].template_name, "BIN-IMM"));
                if (type == TISA_TYPE_U64 && alias && (op == TISA_BIN_ADD || op == TISA_BIN_MULLO)) {
                    const uint8_t *bytes = code.bytes + code.spans[1].offset;
                    if (k <= 127 || k >= UINT64_MAX - 127) {
                        assert(code.spans[1].length == 4 && bytes[0] == 0x48);
                        assert(bytes[1] == (op == TISA_BIN_ADD ? 0x83 : 0x6B));
                    } else if (k <= INT32_MAX || k >= UINT64_MAX - INT32_MAX) {
                        assert(code.spans[1].length == 7 && bytes[0] == 0x48);
                        assert(bytes[1] == (op == TISA_BIN_ADD ? 0x81 : 0x69));
                    } else assert(code.spans[1].length > 7);
                }
                for (size_t n = 0; n < count; ++n) {
                    TcIsaOutcome status;
                    uint64_t result = expected(op, type, operands[n], k, &status);
                    check(&p, &code, operands[n], 31, 0, 0, status, result, 0);
                }
                tisa_x86_free(&code);
            }
        }
    }
    TcIsaProgram bad = program(SEQ(BIN(TISA_BIN_AND, TISA_TYPE_BOOL, 1, 1, 2), RET(1)));
    bad.init_reg_types[1] = TISA_TYPE_BOOL;
    reject(bad);
    reject(program(SEQ(BIN(TISA_BIN_SADD_CHK, TISA_TYPE_U32Z, 1, 1, 1), RET(1))));
    reject(program(SEQ(BIN(254, TISA_TYPE_U64, 1, 1, 0), RET(1))));
    reject(program(SEQ(ADD(TISA_V0, 1), RET(1))));
    reject(program(SEQ(ADD(TISA_S0, 1), RET(1))));
}

static void prices(void) {
    const uint32_t prices[] = {1, 3, 127, 128, INT32_MAX, UINT32_C(2147483648), UINT32_MAX};
    for (size_t n = 0; n < TISA_LEN(prices); ++n) {
        uint64_t u = prices[n];
        const TcIsaStmt *body = SEQ(ADD(1, 1), SEQ(EQ(3, 1, 2), IF(3, LEAVE, NULL)));
        TcIsaProgram p = program(SEQ(PAID((uint32_t)u, body, PAUSE(1)), RET(1)));
        TcIsaAdmission info;
        assert(tisa_admit(&p, &info, NULL, 0));
        assert(info.fund_points == 1 && !info.max_receipt_fits && info.max_receipt == UINT64_MAX);
        TcIsaX86 code = build(&p);
        assert(code.nloops == 1 && !code.loops[0].hoisted && code.loops[0].fund_units == u);
        for (unsigned step = 0; step < 5; ++step) {
            for (unsigned extra = 0; extra <= 1; ++extra) {
                uint64_t available = step * u + (extra ? u - 1 : 0);
                unsigned paid = step > 3 ? 3 : step;
                check(&p, &code, 8, 11, 42 + available, 42, paid == 3 ? TISA_OUTCOME_FIRED : TISA_OUTCOME_UNSUPPORTED,
                      8 + paid, 42 + paid * u);
            }
        }
        check(&p, &code, 0, 1, 0, 0, TISA_OUTCOME_UNSUPPORTED, 0, 0);
        check(&p, &code, 0, 1, 1, 2, TISA_OUTCOME_INVALID_INPUT, TISA_OUTCOME_INVALID_INPUT, 2);
        check(&p, &code, 0, 4, UINT64_MAX, 0, TISA_OUTCOME_FIRED, 4, 4 * u);
        check(&p, &code, 0, 4, UINT64_MAX, UINT64_MAX - u, TISA_OUTCOME_UNSUPPORTED, 1, UINT64_MAX);
        tisa_x86_free(&code);
    }
}

static void nested(void) {
    /* The same LEAVE node occurs at two lexical exits. The inner pause
     * falls through to the outer computation; neither pays twice. */
    const TcIsaStmt *end = LEAVE;
    const TcIsaStmt *inner = PAID(3, SEQ(ADD(1, 1), end), ADD(1, 10));
    const TcIsaStmt *body = SEQ(inner, SEQ(ADD(1, 100), end));
    TcIsaProgram p = program(SEQ(PAID(2, body, ADD(1, 1000)), RET(1)));
    TcIsaX86 code = build(&p);
    assert(code.nloops == 2);
    for (unsigned left = 0; left < 9; ++left)
        check(&p, &code, 7, 0, 9 + left, 9, TISA_OUTCOME_FIRED,
              left < 2 ? 1007 : left < 5 ? 117 : 108, left < 2 ? 9 : left < 5 ? 11 : 14);
    tisa_x86_free(&code);

    /* A counted loop cannot prepay a nested paid loop. */
    const TcIsaStmt *once = PAID(2, SEQ(ADD(1, 1), LEAVE), ADD(1, 10));
    p = program(SEQ(ST(COUNT_LOOP, count_loop, 3, 2, 4, once), RET(1)));
    code = build(&p);
    assert(code.nloops == 2 && !code.loops[0].hoisted);
    check(&p, &code, 0, 3, 5, 0, TISA_OUTCOME_FIRED, 12, 4);
    check(&p, &code, 0, 3, 6, 0, TISA_OUTCOME_FIRED, 3, 6);
    tisa_x86_free(&code);

    /* The unpaid arm may return, or deliberately use the failing FUND
     * convention. A paid return must bypass the shared exit. */
    p = program(SEQ(PAID(2, RET(1), FUND(2)), RET(2)));
    code = build(&p);
    check(&p, &code, 31, 47, 10, 9, TISA_OUTCOME_EXHAUSTED, TISA_OUTCOME_EXHAUSTED, 9);
    check(&p, &code, 31, 47, 11, 9, TISA_OUTCOME_FIRED, 31, 11);
    tisa_x86_free(&code);

    /* Read the receipt after a partial grant. An unpaid test must have
     * restored rbp before reading the frame. */
    p = program(PAID(UINT32_MAX, ADD(1, 1), SEQ(FRAME(3, fuel_used), RET(3))));
    code = build(&p);
    check(&p, &code, 17, 0, 3 * (uint64_t)UINT32_MAX + 29, 11, TISA_OUTCOME_FIRED,
          3 * (uint64_t)UINT32_MAX + 11, 3 * (uint64_t)UINT32_MAX + 11);
    tisa_x86_free(&code);

    /* The comparison result is live through LEAVE and through the back
     * edge into a later pause, even though the branch consumed the flags. */
    const TcIsaStmt *test = SEQ(EQ(3, 1, 2), IF(3, LEAVE, ADD(1, 1)));
    p = program(SEQ(BOOL(3, 1), SEQ(PAID(1, test, NULL), RET(3))));
    code = build(&p);
    check(&p, &code, 4, 6, 0, 0, TISA_OUTCOME_FIRED, 1, 0);
    check(&p, &code, 4, 6, 1, 0, TISA_OUTCOME_FIRED, 0, 1);
    check(&p, &code, 4, 6, 3, 0, TISA_OUTCOME_FIRED, 1, 3);
    tisa_x86_free(&code);

    /* Scope and immutable register controls. */
    reject(program(SEQ(LEAVE, RET(1))));
    reject(program(SEQ(PAID(1, SEQ(LEAVE, ADD(1, 1)), NULL), RET(1))));
    reject(program(SEQ(PAID(1, NULL, LEAVE), RET(1))));
    reject(program(SEQ(PAID(1, ST(COUNT_LOOP, count_loop, 3, 2, 2, LEAVE), NULL), RET(1))));
    reject(program(SEQ(PAID(0, NULL, NULL), RET(1))));
    reject(program(SEQ(ST(COUNT_LOOP, count_loop, 3, 2, 2, PAID(1, IMM(3, 1), NULL)), RET(1))));
    reject(program(SEQ(ST(COUNT_LOOP, count_loop, 3, 2, 2, PAID(1, NULL, IMM(2, 1))), RET(1))));
    reject(program(SEQ(PAID(1, SEQ(IMM(4, 8), LEAVE), NULL), RET(4))));
    reject(program(SEQ(BOOL(4, 1), SEQ(PAID(1, IF(4, IMM(4, 8), LEAVE), NULL), RET(1)))));
    /* A type learned only on the leaving branch is valid after this loop
     * since its unpaid branch returns directly. */
    p = program(SEQ(PAID(1, SEQ(IMM(4, 8), LEAVE), RET(2)), RET(4)));
    code = build(&p);
    check(&p, &code, 0, 71, 0, 0, TISA_OUTCOME_FIRED, 71, 0);
    check(&p, &code, 0, 71, 1, 0, TISA_OUTCOME_FIRED, 8, 1);
    tisa_x86_free(&code);
}

static void effects(void) {
    const TcIsaStmt *store = INS(STORE, .region_id = 0, .src1 = 2, .src2 = 1, .subop = TISA_MEM_U64);
    const TcIsaStmt *plus = BIN(TISA_BIN_SADD_CHK, TISA_TYPE_U64, 1, 1, 1);
    TcIsaProgram p = program(PAID(3, SEQ(plus, store), PAUSE(1)));
    p.init_reg_types[2] = TISA_TYPE_PTR;
    p.nregions = 1;
    p.regions[0] = (TcIsaRegionDecl){.mode = TISA_CAP_RW};
    TcIsaX86 code = build(&p);
    TcIsaAdmission info;
    assert(tisa_admit(&p, &info, NULL, 0) && info.written_regions == 1 && !info.read_regions);
    assert(info.fund_points == 1);
    for (unsigned native = 0; native <= 1; ++native) {
        for (unsigned trial = 0; trial < 5; ++trial) {
            uint64_t cell = 99;
            TcIsaRuntimeFrame f = {.s0_ptr = (uintptr_t)&cell, .s0_len = trial == 4 ? 0 : sizeof cell,
                                   .fuel_budget = (uint64_t[]){2, 3, 6, 9, 3}[trial]};
            uint64_t r[TISA_NUM_VREGS] = {(uintptr_t)&f, INT64_MAX - 2, f.s0_ptr};
            TcIsaOutcome got = native ? tisa_x86_run(&p, &code, &f, r) : tisa_run(&p, &f, r);
            TcIsaOutcome want = trial == 4 ? TISA_OUTCOME_INVALID_INPUT :
                                trial == 3 ? TISA_OUTCOME_OVERFLOW : TISA_OUTCOME_UNSUPPORTED;
            uint64_t completed = trial == 4 ? 0 : trial >= 2 ? 2 : trial;
            assert(got == want && f.status == want && f.fuel_used == 3u * (trial == 4 ? 1 : trial));
            assert(cell == (completed ? INT64_MAX - 2u + completed : 99));
            assert(f.ret_val == (trial >= 3 ? (uint64_t)want : INT64_MAX - 2u + completed));
        }
    }
    tisa_x86_free(&code);
}

/* The value of v4 is live on the exit edge of the paid arm, even if
 * the pause overwrites it. A fused checked addition may omit IMM only
 * when that register is dead after the addition. */
static void checked_paid_exit(void) {
    const TcIsaStmt *plus = INS(BIN, .subop = TISA_BIN_SADD_CHK, .ty = TISA_TYPE_U64,
                                 .dst = 1, .src1 = 1, .src2 = 4);
    const TcIsaStmt *body = SEQ(IMM(4, 17), SEQ(plus, LEAVE));
    TcIsaProgram p = program(SEQ(PAID(2, body, IMM(4, 91)), RET(4)));
    TcIsaX86 image = build(&p);
    check(&p, &image, 8, 0, 1, 0, TISA_OUTCOME_FIRED, 91, 0);
    check(&p, &image, 8, 0, 2, 0, TISA_OUTCOME_FIRED, 17, 2);
    check(&p, &image, INT64_MAX, 0, 2, 0, TISA_OUTCOME_OVERFLOW, TISA_OUTCOME_OVERFLOW, 2);
    tisa_x86_free(&image);

    /* A literal operand has no source register. Its unused src2 must
     * never be read by the IMM + register-operation optimization. */
    const TcIsaStmt *add_literal = BIN(TISA_BIN_SADD_CHK, TISA_TYPE_U64, 1, 4, 5);
    p = program(SEQ(PAID(1, SEQ(IMM(4, 17), SEQ(add_literal, LEAVE)), PAUSE(1)), RET(1)));
    char err[256];
    assert(tisa_x86_compile(&p, &image, err, sizeof err));
    check(&p, &image, 7, 0, 0, 0, TISA_OUTCOME_UNSUPPORTED, 7, 0);
    check(&p, &image, 7, 0, 1, 0, TISA_OUTCOME_FIRED, 22, 1);
    tisa_x86_free(&image);
}

static void grants(void) {
    const TcIsaStmt *body = SEQ(ADD(1, 7), SEQ(EQ(3, 1, 2), IF(3, LEAVE, NULL)));
    TcIsaProgram p = program(SEQ(PAID(3, body, PAUSE(1)), RET(1)));
    TcIsaX86 code = build(&p);
    /* A receipt of four and balance of five pays once. Preserve the two
     * unspent units when adding another seven and re-enter at the cursor. */
    check(&p, &code, 0, 28, 16, 4, TISA_OUTCOME_FIRED, 28, 16);
    for (unsigned native = 0; native <= 1; ++native) {
        TcIsaRuntimeFrame f = {.fuel_budget = 9, .fuel_used = 4};
        uint64_t r[TISA_NUM_VREGS] = {(uintptr_t)&f, 0, 28};
        TcIsaOutcome first = native ? tisa_x86_run(&p, &code, &f, r) : tisa_run(&p, &f, r);
        assert(first == TISA_OUTCOME_UNSUPPORTED && f.ret_val == 7 && f.fuel_used == 7);
        f.fuel_budget += 7;
        uint64_t resumed[TISA_NUM_VREGS] = {(uintptr_t)&f, f.ret_val, 28};
        TcIsaOutcome last = native ? tisa_x86_run(&p, &code, &f, resumed) : tisa_run(&p, &f, resumed);
        assert(last == TISA_OUTCOME_FIRED && f.ret_val == 28 && f.fuel_used == 16);
    }
    tisa_x86_free(&code);

    /* Observing the size of the grant invalidates split equivalence.
     * An inner payment can also fail after the outer one was committed. */
    p = program(PAID(1, SEQ(FRAME(3, fuel_budget), RET(3)), PAUSE(1)));
    code = build(&p);
    check(&p, &code, 0, 0, 1, 0, TISA_OUTCOME_FIRED, 1, 1);
    check(&p, &code, 0, 0, 2, 0, TISA_OUTCOME_FIRED, 2, 1);
    tisa_x86_free(&code);
    p = program(PAID(1, SEQ(FUND(1), RET(1)), PAUSE(1)));
    code = build(&p);
    check(&p, &code, 19, 0, 1, 0, TISA_OUTCOME_EXHAUSTED, TISA_OUTCOME_EXHAUSTED, 1);
    check(&p, &code, 19, 0, 2, 0, TISA_OUTCOME_FIRED, 19, 2);
    tisa_x86_free(&code);
}

static void print_exact(const TcIsaProgram *p, TcIsaTextStyle style, const char *want) {
    char *text = NULL;
    size_t size = 0;
    FILE *f = open_memstream(&text, &size);
    assert(f && tisa_print_program(f, style, p) && !fclose(f));
    assert(size == strlen(want) && !strcmp(text, want));
    free(text);
}

static void codec(void) {
    /* Independent literals anchor argument order, spelling and special
     * variants even if a single change affects both reader and writer. */
    const char *const forms[] = {
        "(TImm TyBool 5 1)", "(TMov TyPtr 2 4)", "(TBin BinSub TyU64 7 3 2)",
        "(TBinImm BinAnd TyU32Z 11 8 18446744073709551615)", "(TShift ShiftRightS TyI32S 1 4 17)",
        "(TExtract TyU64 2 5 31 16)", "(TAddr 5 2 4 NONE 1 -2147483648)",
        "(TAddr 7 11 5 (SOME 1) 3 2147483647)", "(TLoad TyU32Z 4 2 8 5 -9)",
        "(TLoadFrame TyPtr 5 6)", "(TStore 8 2 5 -3 7)", "(TCmp CondUlt TyU64 1 2 (OpReg 5))",
        "(TCmp CondSle TyI32S 2 3 (OpImm 18446744073709551615))", "(TSelect TyU64 3 4 5 6)"
    };
    bool seen[TISA_LEN(tisa_forms)] = {false};
    TisaProgram parsed;
    TisaTextError err;
    for (size_t j = 0; j < TISA_LEN(forms); ++j) {
        char text[160];
        snprintf(text, sizeof text, "(TProg () () (TInstr %s))", forms[j]);
        assert(tisa_parse(text, strlen(text), TISA_TEXT_SEXPR, &parsed, &err));
        print_exact(&parsed.prog, TISA_TEXT_SEXPR, text);
        const TcIsaInstr *i = &parsed.prog.root->u.instr;
        const TcIsaForm *form = tisa_form(i);
        assert(form);
        seen[form - tisa_forms] = true;
        if (j == 3) assert(i->bit_width && i->dst == 11 && i->src1 == 8 && i->imm64 == UINT64_MAX);
        if (j == 6) assert(i->disp32 == INT32_MIN && i->region_id == 5 && i->src2 == UINT8_MAX);
        if (j == 9) assert(i->src1 == TISA_V0 && i->subop == 8 && i->region_id == TISA_REGION_FRAME && i->disp32 == 48);
        if (j == 13) assert(i->dst == 3 && i->src3 == 4 && i->src1 == 5 && i->src2 == 6);
        tisa_program_free(&parsed);
    }
    for (size_t j = 0; j < TISA_LEN(seen); ++j) assert(seen[j]);
    const char *sexpr =
        "(TProg () ((1 TyU64 0) (2 TyU64 0)) (TSeq (TFundedLoop 3 "
        "(TSeq (TInstr (TBinImm BinAdd TyU64 1 1 1)) (TSeq (TInstr (TCmp CondEq TyU64 3 1 (OpReg 2))) "
        "(TIf 3 TLeave TSkip))) (TFund 3)) (TReturn 1 1)))";
    const char *hol =
        "(TProg [] [(1,TyU64,0); (2,TyU64,0)] (TSeq (TFundedLoop 3 "
        "(TSeq (TInstr (TBinImm BinAdd TyU64 1 1 (word 1))) (TSeq (TInstr (TCmp CondEq TyU64 3 1 (OpReg 2))) "
        "(TIf 3 TLeave TSkip))) (TFund 3)) (TReturn 1 1)))";
    for (unsigned j = 0; j <= 1; ++j) {
        const char *text = j ? hol : sexpr;
        assert(tisa_parse(text, strlen(text), j ? TISA_TEXT_HOL : TISA_TEXT_SEXPR, &parsed, &err));
        print_exact(&parsed.prog, TISA_TEXT_HOL, hol);
        print_exact(&parsed.prog, TISA_TEXT_SEXPR, sexpr);
        TcIsaX86 code = build(&parsed.prog);
        check(&parsed.prog, &code, 7, 9, 6, 0, TISA_OUTCOME_FIRED, 9, 6);
        check(&parsed.prog, &code, 7, 9, 5, 0, TISA_OUTCOME_EXHAUSTED, TISA_OUTCOME_EXHAUSTED, 3);
        char paths[48][256];
        assert(code.nspans < TISA_LEN(paths) && tisa_span_paths(&parsed.prog, &code, paths) == code.nspans);
        bool literal = false, unpaid = false;
        for (size_t k = 0; k < code.nspans; ++k) {
            if (!strcmp(code.spans[k].template_name, "BIN-IMM")) literal = !strcmp(paths[k], "0.0.0");
            if (!strcmp(code.spans[k].template_name, "FUND")) unpaid = !strcmp(paths[k], "0.1");
        }
        assert(literal && unpaid);
        tisa_x86_free(&code);
        tisa_program_free(&parsed);
    }
    const char *const bad[] = {
        "(TProg () () (TLeave))", "(TProg () () (TFundedLoop 0 TSkip))",
        "(TProg () () (TFundedLoop 4294967296 TLeave TSkip))",
        "(TProg () () (TInstr (TBinImm BinSAddChk TyBool 1 2 0)))",
        "(TProg () () (TInstr (TBinImm BinAdd TyU64 1 2 18446744073709551616)))",
        "(TProg () () (TInstr (TBinImm BinAdd TyU64 1 2 (OpImm 1))))",
        "(TProg () () (TInstr (TLoad TyPtr 8 255 1 0 0)))",
        "(TProg () () (TInstr (TAddr 0 1 2 (SOME 255) 1 0)))",
        "(TProg () () (TInstr (TLoadFrame TyU64 1 268435456)))"
    };
    for (size_t j = 0; j < TISA_LEN(bad); ++j) {
        assert(!tisa_parse(bad[j], strlen(bad[j]), TISA_TEXT_SEXPR, &parsed, &err));
        assert(err.message[0] && !parsed.blocks);
        ++refusals;
    }
}

static bool uses_prefix(const TcIsaX86 *image) {
    for (size_t j=0;j<image->nspans;++j)
        if (!strcmp(image->spans[j].template_name,"FUNDED-BYTE-PREFIX")) return true;
    return false;
}

/* All allocatable hardware registers occur as bases, indices and results.
 * The last element must fit in full, even with a partial trailing word. */
static void indexed_loads(void) {
    uint8_t bytes[64];
    for (unsigned j=0;j<sizeof bytes;++j) bytes[j]=(uint8_t)(197*j+41);
    uint8_t scales[]={0,2,3};
    for (size_t s=0;s<TISA_LEN(scales);++s) {
        uint8_t scale=scales[s], width=(uint8_t)(1u<<scale);
        for (uint8_t base=1;base<TISA_NUM_VREGS;++base) {
            uint8_t index=base==11 ? 1 : (uint8_t)(base+1);
            for (unsigned alias=0;alias<3;++alias) {
                uint8_t dest=alias==0 ? base : alias==1 ? index :
                    (uint8_t)(1+(base+1)%(TISA_NUM_VREGS-1));
                const TcIsaStmt *load_base=INS(LOAD,.ty=TISA_TYPE_PTR,.dst=base,
                                              .region_id=TISA_REGION_FRAME,.subop=8);
                const TcIsaStmt *address=INS(ADDR,.ty=TISA_TYPE_PTR,.dst=dest,.src1=base,
                                            .src2=index,.scale_lg2=scale);
                const TcIsaStmt *load_item=INS(LOAD,.ty=TISA_TYPE_U64,.dst=dest,
                                              .src1=dest,.subop=width);
                TcIsaProgram p={.nregions=1,.regions={{.mode=TISA_CAP_RO}},
                    .root=SEQ(FRAME(index,arg0),SEQ(load_base,SEQ(address,SEQ(load_item,RET(dest)))))};
                TcIsaX86 image={0};
                char why[256];
                assert(tisa_x86_emit_compact(&p,&image,why,sizeof why));
                assert(tisa_x86_load(&image,why,sizeof why));
                bool fused=false;
                for (size_t j=0;j<image.nspans;++j)
                    fused|=!strcmp(image.spans[j].template_name,"LOAD-ELEMENT");
                assert(fused);
                for (size_t len=0;len<=sizeof bytes;++len) {
                    uint64_t ix[]={0,1,len/width ? len/width-1 : 0,len/width,
                                   UINT64_C(1)<<63,UINT64_MAX};
                    for (size_t j=0;j<TISA_LEN(ix);++j) {
                        TcIsaRuntimeFrame f={.s0_ptr=(uintptr_t)bytes,.s0_len=len,.arg0=ix[j]};
                        uint64_t regs[TISA_NUM_VREGS]={(uintptr_t)&f};
                        TcIsaOutcome got=tisa_x86_run(&p,&image,&f,regs);
                        if (ix[j]>=len/width) assert(got==TISA_OUTCOME_INVALID_INPUT);
                        else {
                            uint64_t expected=0;
                            for (unsigned k=0;k<width;++k)
                                expected|=(uint64_t)bytes[ix[j]*width+k]<<(k*8);
                            assert(got==TISA_OUTCOME_FIRED && expected==f.ret_val);
                        }
                        ++observations;
                    }
                }
                tisa_x86_free(&image);
            }
        }
    }
}

/* The sentinel and both exit continuations are ordinary operands. This
 * exercise also checks the boundary with fewer than sixteen bytes left. */
static void byte_runs(void) {
    unsigned char storage[96];
    const unsigned char markers[]={0,10,128,255};
    char why[256];
    for (size_t m=0;m<TISA_LEN(markers);++m) {
        TcIsaStmt *load_base=INS(LOAD,.ty=TISA_TYPE_PTR,.dst=2,.region_id=TISA_REGION_FRAME,.subop=8);
        TcIsaStmt *address=INS(ADDR,.ty=TISA_TYPE_PTR,.dst=2,.src1=2,.src2=1);
        TcIsaStmt *load_byte=INS(LOAD,.ty=TISA_TYPE_U64,.dst=2,.src1=2,.subop=1);
        TcIsaStmt *stop=INS(CMP,.ty=TISA_TYPE_U64,.subop=TISA_CMP_EQ,.dst=2,.src1=2,
                            .bit_width=1,.imm64=markers[m]);
        TcIsaStmt *inc=ADD(1,1);
        TcIsaStmt *test=SEQ(load_base,SEQ(address,SEQ(load_byte,SEQ(stop,IF(2,RET(1),inc)))));
        TcIsaStmt *body=SEQ(FRAME(2,s0_len),SEQ(EQ(2,1,2),IF(2,RET(1),test)));
        TcIsaProgram p=program(PAID(1,body,PAUSE(1)));
        p.nregions=1;
        p.regions[0].mode=TISA_CAP_RO;
        TcIsaX86 img={0};
        assert(tisa_x86_emit_compact(&p,&img,why,sizeof why) && uses_prefix(&img));
        assert(tisa_x86_load(&img,why,sizeof why));
        for (size_t end=0;end<=64;++end) {
            size_t len=end%3==0 ? end : 65;
            unsigned char *src=storage+(end%16);
            memset(src,markers[m]^255,len);
            if (end<len) src[end]=markers[m];
            uint64_t grants[]={0,1,15,16,17,31,32,33,end,end+1,UINT64_MAX-7};
            for (size_t j=0;j<TISA_LEN(grants);++j) for (int ref=0;ref<2;++ref) {
                uint64_t u=grants[j];
                TcIsaRuntimeFrame f={.s0_ptr=(uintptr_t)src,.s0_len=len,.fuel_budget=u+7,.fuel_used=7};
                uint64_t regs[TISA_NUM_VREGS]={(uintptr_t)&f,0,UINT64_MAX};
                TcIsaOutcome result=ref ? tisa_run(&p,&f,regs) : tisa_x86_run(&p,&img,&f,regs);
                assert(result==(u>end ? TISA_OUTCOME_FIRED : TISA_OUTCOME_UNSUPPORTED));
                assert(f.ret_val==(u>end ? end : u) && f.fuel_used==7+(u>end ? end+1 : u));
                ++observations;
            }
        }
        for (unsigned j=0;j<2;++j) {
            TcIsaRuntimeFrame f={.s0_ptr=(uintptr_t)storage,.s0_len=64,.fuel_budget=UINT64_MAX};
            uint64_t regs[TISA_NUM_VREGS]={(uintptr_t)&f,j ? UINT64_MAX : 65};
            assert(tisa_x86_run(&p,&img,&f,regs)==TISA_OUTCOME_INVALID_INPUT && f.fuel_used==1);
            ++observations;
        }
        tisa_x86_free(&img);
        /* Any one of these changes invalidates the block law. */
        for (size_t k=0;k<4;++k) {
            inc->u.instr.imm64=k==0 ? 2 : 1;
            p.regions[0].mode=k==1 ? TISA_CAP_RW : TISA_CAP_RO;
            stop->u.instr.subop=k==2 ? TISA_CMP_NE : TISA_CMP_EQ;
            address->u.instr.disp32=k==3 ? 1 : 0;
            assert(tisa_x86_emit_compact(&p,&img,why,sizeof why) && !uses_prefix(&img));
            tisa_x86_free(&img);
        }
    }
}

static void shared_paths(void) {
    const TcIsaStmt *shared=ADD(1,1);
    TcIsaProgram p=program(SEQ(shared,SEQ(shared,RET(1))));
    TcIsaX86 code=build(&p);
    char paths[16][256];
    assert(code.nspans<16 && tisa_span_paths(&p,&code,paths)==code.nspans);
    assert(!strcmp(paths[1],"0") && !strcmp(paths[2],"1.0"));
    code.spans[2].occurrence=UINT32_MAX;
    assert(!tisa_span_paths(&p,&code,paths));
    tisa_x86_free(&code);

    /* At the first occurrence v2 holds an arbitrary word. Only the
     * second occurrence can rely on its having become a Boolean. */
    p=program(SEQ(shared,SEQ(BOOL(2,0),SEQ(shared,RET(1)))));
    code=build(&p);
    check(&p,&code,31,42,0,0,TISA_OUTCOME_FIRED,33,0);
    tisa_x86_free(&code);
}

int main(void) {
    shared_paths();
    codec();
    prices();
    nested();
    effects();
    grants();
    checked_paid_exit();
    binary_matrix();
    byte_runs();
    indexed_loads();
    printf("PASS t-ISA literals and paid loops: %u observations, %u refusals, effects and resumption.\n",
           observations, refusals);
    return 0;
}
