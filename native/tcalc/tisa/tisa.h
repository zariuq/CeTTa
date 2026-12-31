/*
 * tisa.h — Transform-Calculus-Native Structured Abstract ISA (`t-ISA`)
 *
 * Semantic authority (per shared contract 2026-11-10-tisa-joint-contract.md):
 *   t-ISA is the admitted, compilable profile of transform-calculus rules over
 *   canonical machine resources (registers, byte-addressed region capabilities,
 *   and structured continuation tokens). It adds only the minimal typed scalar,
 *   capability/layout admission, and native byte-lowering interface on top of
 *   tcalc's TAKE / KEEP / MAKE and guard mechanisms.
 */
#pragma once

#include "tisa_rows.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#ifdef __cplusplus
extern "C" {
#endif

/* =========================================================================
 * 1. Scalar Types, Registers, and Outcomes
 * ========================================================================= */

/* Cesta's Instructions.data gives every public tag its stable ABI number.
 * U64 is modular, U32Z zero-extends the low word and I32S sign-extends it.
 * BOOL holds 0 or 1. PTR belongs to one declared region. */
#define TISA_TYPE_ID(id, code, name) TISA_TYPE_##code = id,
typedef enum { CESTA_TABLE_TISA_TYPE_ROWS(TISA_TYPE_ID) } TcIsaValType;
#undef TISA_TYPE_ID

typedef enum {
    TISA_V0  = 0,  /* x86-64: rdi | AArch64: x0  | RV64: a0 (frame ptr on entry) */
    TISA_V1  = 1,  /* x86-64: rsi | AArch64: x1  | RV64: a1 (hot arg 0) */
    TISA_V2  = 2,  /* x86-64: rdx | AArch64: x2  | RV64: a2 (hot arg 1) */
    TISA_V3  = 3,  /* x86-64: rcx | AArch64: x3  | RV64: a3 (hot arg 2) */
    TISA_V4  = 4,  /* x86-64: r8  | AArch64: x4  | RV64: a4 (hot arg 3) */
    TISA_V5  = 5,  /* x86-64: r9  | AArch64: x5  | RV64: a5 (hot arg 4) */
    TISA_V6  = 6,  /* x86-64: r10 | AArch64: x6  | RV64: a6 */
    TISA_V7  = 7,  /* x86-64: r11 | AArch64: x7  | RV64: a7 */
    TISA_V8  = 8,  /* x86-64: rax | AArch64: x8  | RV64: t0 */
    TISA_V9  = 9,  /* x86-64: rbx | AArch64: x9  | RV64: t1 */
    TISA_V10 = 10, /* x86-64: r12 | AArch64: x10 | RV64: t2 */
    TISA_V11 = 11, /* x86-64: r13 | AArch64: x11 | RV64: t3 */
    TISA_NUM_VREGS = 12,
    /* Emitter-reserved macro scratch registers (never user-allocated): */
    TISA_S0  = 12, /* x86-64: r14 | AArch64: x12 | RV64: t4 */
    TISA_S1  = 13, /* x86-64: r15 | AArch64: x13 | RV64: t5 */
    TISA_TOTAL_REGS = 14
} TcIsaReg;

typedef enum {
    TISA_OUTCOME_REFUSED       = 0, /* Semantic guard / premise refusal (matches ORDINARY_FLAT_REFUSED = 0) */
    TISA_OUTCOME_FIRED         = 1, /* Rule / leaf succeeded (matches ORDINARY_FLAT_FIRED = 1) */
    TISA_OUTCOME_UNSUPPORTED   = 2, /* Declined compilation / out-of-profile capacity (matches ORDINARY_FLAT_UNSUPPORTED = 2) */
    TISA_OUTCOME_INVALID_INPUT = 3, /* Invalid machine input: null/overlapping RW capability, out-of-bounds, bad bool */
    TISA_OUTCOME_EXHAUSTED     = 4, /* Exhausted fuel / loop allowance */
    TISA_OUTCOME_OVERFLOW      = 5  /* Checked signed 64-bit arithmetic overflow */
} TcIsaOutcome;

/* =========================================================================
 * 2. Region Slice Capabilities and Runtime Frame ABI Layout
 * ========================================================================= */

#define TISA_MAX_REGIONS  9u
#define TISA_REGION_FRAME 0xFFu /* Validated TcIsaRuntimeFrame field read from v0 */

typedef enum {
    TISA_CAP_NONE = 0,
    TISA_CAP_RO   = 1, /* Borrowed read-only byte range (KEEP resource) */
    TISA_CAP_RW   = 2  /* Owned read-write byte range (TAKE -> MAKE resource; must be disjoint from all other live ranges) */
} TcIsaCapMode;

typedef enum {
    TISA_MEM_U8  = 1,
    TISA_MEM_U32 = 4,
    TISA_MEM_U64 = 8
} TcIsaMemWidth;

typedef struct {
    uint8_t      region_id;
    TcIsaCapMode mode;
    uint32_t     min_byte_len;
    uint32_t     align_bytes;
    const char  *name;
} TcIsaRegionDecl;

/*
 * Canonical Runtime Frame passed in v0 (rdi / x0 / a0).
 * Every field is a 64-bit word at a fixed 8-byte multiple offset so layout is
 * identical across x86-64, AArch64, and RV64 LP64 targets.
 */
typedef struct __attribute__((aligned(64))) TcIsaRuntimeFrame {
    uint64_t s0_ptr;      /* offset   0: region 0 base address */
    uint64_t s0_len;      /* offset   8: region 0 byte length */
    uint64_t s1_ptr;      /* offset  16: region 1 base address */
    uint64_t s1_len;      /* offset  24: region 1 byte length */
    uint64_t s2_ptr;      /* offset  32: region 2 base address */
    uint64_t s2_len;      /* offset  40: region 2 byte length */
    uint64_t s3_ptr;      /* offset  48: region 3 base address */
    uint64_t s3_len;      /* offset  56: region 3 byte length */
    uint64_t s4_ptr;      /* offset  64: region 4 base address */
    uint64_t s4_len;      /* offset  72: region 4 byte length */
    uint64_t s5_ptr;      /* offset  80: region 5 base address */
    uint64_t s5_len;      /* offset  88: region 5 byte length */
    uint64_t s6_ptr;      /* offset  96: region 6 base address */
    uint64_t s6_len;      /* offset 104: region 6 byte length */
    uint64_t s7_ptr;      /* offset 112: region 7 base address */
    uint64_t s7_len;      /* offset 120: region 7 byte length */
    uint64_t s8_ptr;      /* offset 128: region 8 base address */
    uint64_t s8_len;      /* offset 136: region 8 byte length */
    uint64_t status;      /* offset 144: TcIsaOutcome */
    uint64_t ret_val;     /* offset 152: primary return value */
    uint64_t fuel_budget; /* offset 160: execution step/loop allowance */
    uint64_t fuel_used;   /* offset 168: steps/iterations consumed */
    uint64_t arg0;        /* offset 176: auxiliary scalar parameter 0 */
    uint64_t arg1;        /* offset 184: auxiliary scalar parameter 1 */
} TcIsaRuntimeFrame;

_Static_assert(sizeof(TcIsaRuntimeFrame) == 192, "TcIsaRuntimeFrame must be 192 bytes");
_Static_assert(offsetof(TcIsaRuntimeFrame, s0_ptr) == 0, "s0_ptr offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, s7_ptr) == 112, "s7_ptr offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, s8_ptr) == 128, "s8_ptr offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, status) == 144, "status offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, ret_val) == 152, "ret_val offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, fuel_budget) == 160, "fuel_budget offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, fuel_used) == 168, "fuel_used offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, arg0) == 176, "arg0 offset");
_Static_assert(offsetof(TcIsaRuntimeFrame, arg1) == 184, "arg1 offset");

/* Public leaf entry signature: v0=frame, v1..v5=hot scalar/pointer args */
typedef uint64_t (*TcIsaNativeFn)(TcIsaRuntimeFrame *frame,
                                  uint64_t a1, uint64_t a2,
                                  uint64_t a3, uint64_t a4,
                                  uint64_t a5);

/* =========================================================================
 * 3. Transform-Calculus-Native Instruction Vocabulary
 * ========================================================================= */

/* Each instruction keeps its read operands, consumes and replaces its
 * destination (or memory for STORE), and retains the region capability.
 * Reserved scratch registers never belong to the instruction's inputs. */
/* The checked operations give the exact signed sum, difference or product when
 * it is a signed word; otherwise the run ends with OVERFLOW.
 * SDIV and SREM give the signed quotient, rounded towards zero, and the
 * remainder that goes with it, for every pair of words: x = y * (x quo y) +
 * (x rem y) modulo 2^64. x quo 0 = -1 and x rem 0 = x; -2^63 quo -1 = -2^63 and
 * x rem -1 = 0. */
#define TISA_BIN_ID(id, code, name, domain, commutes) TISA_BIN_##code = id,
typedef enum { CESTA_TABLE_TISA_BIN_ROWS(TISA_BIN_ID) } TcIsaBinOp;
#undef TISA_BIN_ID

#define TISA_SHIFT_ID(id, code, name) TISA_SHIFT_##code = id,
typedef enum { CESTA_TABLE_TISA_SHIFT_ROWS(TISA_SHIFT_ID) } TcIsaShiftOp;
#undef TISA_SHIFT_ID

#define TISA_CMP_ID(id, code, name) TISA_CMP_##code = id,
typedef enum { CESTA_TABLE_TISA_CMP_ROWS(TISA_CMP_ID) } TcIsaCmpCond;
#undef TISA_CMP_ID

#define TISA_OP_ID(id, code, result, access, failure) TISA_OP_##code = id,
typedef enum { CESTA_TABLE_TISA_OP_ROWS(TISA_OP_ID) } TcIsaOpcode;
#undef TISA_OP_ID

typedef struct {
    TcIsaOpcode   op;
    TcIsaValType  ty;       /* Result type (or value type for STORE / CMP) */
    uint8_t       dst;      /* Destination register (unused for STORE) */
    uint8_t       src1;     /* Source 1 register (or base pointer register for ADDR/LOAD/STORE) */
    uint8_t       src2;     /* Source 2 register (or index for ADDR, value for STORE, false-val for SELECT) */
    uint8_t       src3;     /* Source 3 register (condition register for SELECT) */
    uint8_t       subop;    /* TcIsaBinOp / TcIsaShiftOp / TcIsaCmpCond / TcIsaMemWidth */
    uint8_t       region_id;/* Region capability ID for ADDR / LOAD / STORE */
    uint8_t       scale_lg2;/* 0, 1, 2, 3 (scale 1, 2, 4, 8 for ADDR) or lsb for EXTRACT */
    uint8_t       bit_width;/* EXTRACT width, SHIFT amount, or whether imm64 stands in place of src2: the right operand of
                               BIN and CMP, the value of STORE */
    int32_t       disp32;   /* Signed byte displacement for ADDR / LOAD / STORE */
    uint64_t      imm64;    /* Literal of IMM and of the immediate variants of BIN, CMP and STORE, which stores its low bytes */
} TcIsaInstr;

/* =========================================================================
 * 4. Structured Control & Resource-Aware Transform Profile
 * ========================================================================= */

#define TISA_CTRL_ID(id, code, name, charge, a, b, c, d, e) TISA_CTRL_##code = id,
typedef enum { CESTA_TABLE_TISA_CTRL_ROWS(TISA_CTRL_ID) } TcIsaCtrlKind;
#undef TISA_CTRL_ID

typedef struct TcIsaStmt TcIsaStmt;

/* A statement may stand in several places of a program: it means there what
 * its fields say, whatever stands around it. */
struct TcIsaStmt {
    TcIsaCtrlKind kind;
    union {
        TcIsaInstr instr;
        struct {
            const TcIsaStmt *first;
            const TcIsaStmt *second;
        } seq;
        struct {
            uint8_t          cond_reg;   /* Must hold TISA_TYPE_BOOL */
            const TcIsaStmt *then_branch;
            const TcIsaStmt *else_branch;/* May be NULL (empty no-op) */
        } if_cond;
        struct {
            uint8_t          idx_reg;    /* Loop index register (0 .. bound-1), immutable in body */
            uint8_t          bound_reg;  /* Captured loop bound register, immutable in body */
            uint32_t         max_iters;  /* Static upper bound checked at entry */
            const TcIsaStmt *body;
        } count_loop;
        struct {
            uint8_t          idx_reg;    /* Loop index register, immutable in body */
            uint8_t          bound_reg;  /* Captured loop bound register, immutable in body */
            uint8_t          cont_reg;   /* Bool continuation register: exits when cont_reg == 0 */
            uint32_t         max_iters;  /* Static upper bound checked at entry */
            const TcIsaStmt *body;
        } early_exit_loop;
        struct {
            TcIsaOutcome     outcome;    /* TISA_OUTCOME_FIRED / REFUSED / UNSUPPORTED */
            uint8_t          ret_reg;    /* Register holding return value */
        } ret;
        struct {
            uint32_t         units;      /* 1 .. 2^32-1 units of the program's cost grading */
        } fund;
        /* On each entry the price is paid before any action in body, from what
         * is left of the allowance (fuel_budget - fuel_used), as FUND pays.
         * Falling through body repeats. With too little credit the original
         * balance is retained and pause executes once, then exits the loop.
         * A tail LEAVE in body goes directly to that same exit. RETURN
         * anywhere exits the program. NULL in either arm means TSkip.
         * Place FUND units in pause for the usual EXHAUSTED outcome.
         * Every run ends, because each entry pays: the loop has no index and no
         * bound. A pause that returns makes the outcome depend on the
         * allowance: with a larger one the same run would have gone on. */
        struct {
            uint32_t         units;      /* 1 .. UINT32_MAX */
            const TcIsaStmt *body;
            const TcIsaStmt *pause;
        } funded_loop;
    } u;
};

typedef struct {
    const char      *name;
    uint8_t          nregions;
    TcIsaRegionDecl  regions[TISA_MAX_REGIONS];
    uint16_t         init_reg_mask;             /* Registers initialized on entry */
    TcIsaValType     init_reg_types[TISA_NUM_VREGS];
    uint8_t          init_reg_region[TISA_NUM_VREGS]; /* For TISA_TYPE_PTR */
    const TcIsaStmt *root;
} TcIsaProgram;

#ifdef __cplusplus
}
#endif
