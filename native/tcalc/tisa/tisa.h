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

typedef enum {
    TISA_TYPE_UNINIT = 0,
    TISA_TYPE_U64    = 1, /* 64-bit modular unsigned word */
    TISA_TYPE_U32Z   = 2, /* 32-bit modular word, canonical zero-extended to 64 bits */
    TISA_TYPE_I32S   = 3, /* 32-bit modular word, canonical sign-extended to 64 bits */
    TISA_TYPE_BOOL   = 4, /* Canonical boolean in {0, 1} */
    TISA_TYPE_PTR    = 5  /* Derived pointer tied to a declared region capability */
} TcIsaValType;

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

typedef enum {
    TISA_BIN_ADD      = 0,
    TISA_BIN_SUB      = 1,
    TISA_BIN_AND      = 2,
    TISA_BIN_OR       = 3,
    TISA_BIN_XOR      = 4,
    TISA_BIN_MULLO    = 5,
    /* The exact signed sum, difference or product, when it is a signed word;
     * otherwise the run ends with OVERFLOW. */
    TISA_BIN_SADD_CHK = 6,
    TISA_BIN_SSUB_CHK = 7,
    TISA_BIN_SMUL_CHK = 8,
    /* The signed quotient, rounded towards zero, and the remainder that goes
     * with it, for every pair of words: x = y * (x quo y) + (x rem y) modulo
     * 2^64. x quo 0 = -1 and x rem 0 = x; -2^63 quo -1 = -2^63 and
     * x rem -1 = 0. */
    TISA_BIN_SDIV     = 9,
    TISA_BIN_SREM     = 10
} TcIsaBinOp;

static inline bool tisa_bin_checked(uint8_t op) { return op >= TISA_BIN_SADD_CHK && op <= TISA_BIN_SMUL_CHK; }

typedef enum {
    TISA_SHIFT_SHL  = 0,
    TISA_SHIFT_SHRU = 1,
    TISA_SHIFT_SHRS = 2
} TcIsaShiftOp;

typedef enum {
    TISA_CMP_EQ  = 0,
    TISA_CMP_NE  = 1,
    TISA_CMP_ULT = 2,
    TISA_CMP_ULE = 3,
    TISA_CMP_SLT = 4,
    TISA_CMP_SLE = 5
} TcIsaCmpCond;

typedef enum {
    TISA_OP_IMM     = 0, /* TAKE Reg(dst, old) -> MAKE Reg(dst, ty, imm64) */
    TISA_OP_MOV     = 1, /* TAKE Reg(dst, old), KEEP Reg({src}\{dst}) -> MAKE Reg(dst, ty) */
    TISA_OP_BIN     = 2, /* TAKE Reg(dst, old), KEEP Reg({s1,s2}\{dst}) -> MAKE Reg(dst, ty, binop(s1,s2)), or OVERFLOW of a
                            checked binop; s2 may be a constant */
    TISA_OP_SHIFT   = 3, /* TAKE Reg(dst, old), KEEP Reg({src}\{dst}) -> MAKE Reg(dst, ty, shift(src, imm)) */
    TISA_OP_EXTRACT = 4, /* TAKE Reg(dst, old), KEEP Reg({src}\{dst}) -> MAKE Reg(dst, ty, extract(src, lsb, width)) */
    TISA_OP_ADDR    = 5, /* TAKE Reg(dst, old), KEEP Cap(region), Reg({base,idx}\{dst}) -> MAKE Reg(dst, PTR(region)) */
    TISA_OP_LOAD    = 6, /* TAKE Reg(dst, old), KEEP Cap(region), Bytes(region, off..off+w), Reg({base}\{dst}) -> MAKE Reg(dst, ty) */
    TISA_OP_STORE   = 7, /* KEEP Cap(region, RW), Reg({base,src}), TAKE Bytes(region, off..off+w, old) -> MAKE Bytes(new);
                            src may be a constant, of which the low w bytes are stored */
    TISA_OP_CMP     = 8, /* TAKE Reg(dst, old), KEEP Reg({s1,s2}\{dst}) -> MAKE Reg(dst, BOOL, cmp(s1,s2)); s2 may be a constant */
    TISA_OP_SELECT  = 9  /* TAKE Reg(dst, old), KEEP Reg({cond,vtrue,vfalse}\{dst}) -> MAKE Reg(dst, ty) */
} TcIsaOpcode;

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
    uint8_t       bit_width;/* Bit width (1..64) for EXTRACT, or shift amount for SHIFT, or has_imm for BIN, CMP and STORE */
    int32_t       disp32;   /* Signed byte displacement for ADDR / LOAD / STORE */
    uint64_t      imm64;    /* Constant of IMM; with has_imm, in place of src2: the second operand of BIN and CMP, the
                               value of STORE */
} TcIsaInstr;

/* =========================================================================
 * 4. Structured Control & Resource-Aware Transform Profile
 * ========================================================================= */

typedef enum {
    TISA_CTRL_INSTR           = 0, /* Single primitive transform instruction */
    TISA_CTRL_SEQ             = 1, /* Sequential composition (s1 ; s2) */
    TISA_CTRL_IF              = 2, /* Conditional branch on canonical Bool register */
    TISA_CTRL_COUNT_LOOP      = 3, /* Counted loop for idx in 0 .. bound_reg (max_iters static cap) */
    TISA_CTRL_EARLY_EXIT_LOOP = 4, /* Bounded loop exiting early when guard_bool_reg == 0 */
    TISA_CTRL_RETURN          = 5, /* Structured return with status outcome and return register */
    TISA_CTRL_FUND            = 6, /* Pay u units of the program's cost grading */
    TISA_CTRL_FUNDED_LOOP     = 7, /* Loop bounded by the allowance alone: each entry pays */
    TISA_CTRL_LEAVE           = 8  /* End the funded loop in whose body this stands */
} TcIsaCtrlKind;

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
        /* Each entry pays units from what is left of the allowance
         * (fuel_budget - fuel_used), as FUND does, and runs body; when body
         * comes to its end, the next entry follows. An entry that the
         * allowance does not cover pays nothing and runs pause instead of
         * body; when pause comes to its end, control goes on behind the loop.
         * LEAVE goes on behind the loop at once. Every run ends, because each
         * entry pays: the loop has no index and no bound.
         * A pause that returns makes the outcome depend on the allowance:
         * with a larger one the same run would have gone on. */
        struct {
            uint32_t         units;      /* 1 .. 2^32-1, the price of an entry */
            const TcIsaStmt *body;       /* LEAVE stands only where it ends: as the second part of a SEQ
                                            there, or as a branch of an IF there */
            const TcIsaStmt *pause;      /* without LEAVE; NULL is the empty statement, as everywhere;
                                            FUND units ends the run as an unpaid FUND does */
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
