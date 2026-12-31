/* A prepared pure program's register code lowered to t-ISA and emitted by
 * the in-house x86 emitter (prepared_pure_native.h).
 *
 * The native program keeps each activation's registers as words in the
 * `frames` region: a frame is the arm that goes on with the answer of the call
 * that the activation waits for, the value class that it owes at return, then
 * the registers.  A callee's frame follows its caller's.
 * The `state` region holds the arm to run and its frame's offset, the answer
 * or the arguments that it begins with, the heap's next free offset and words
 * for values that find no register.
 * Expressions live in the `heap` region as records (prepared_pure_native.h).
 *
 * A dispatch loop runs one arm per turn.  An arm is all that the register code
 * does from one place on, along each of its ways, up to where the activation
 * changes: a call goes to its callee's arm in the next frame, a last call goes
 * there in the same one, a return goes back to the caller's frame and to the
 * arm after the call.  The first arguments and the answer go along in t-ISA
 * registers, the other arguments through the state.
 * On these ways the registers' values are in t-ISA registers, too; the frame
 * gets only what is read behind the end of the way.  A head
 * that calls itself last is a loop: its arguments stay in registers from turn
 * to turn, and each turn pays for itself, so that a pause between two turns
 * stages them as the call would have done.
 * A call selects its equation as the register code does: the one equation
 * whose patterns and scalar guard admit the arguments; what a call does that
 * none takes, its head says (PpnUnmatched).  An answer of none that comes from
 * a call goes to the nearest key that a PROTECT guards, in one step over every
 * frame between, or is the run's answer: the state holds the frame of that key,
 * and the frame where it goes on and the frame of the next such key outside.
 * Where the key itself gives none the way on is known, and the way just goes
 * on there.
 * Integers are words; an operation whose exact result is not a word declines,
 * and the register code computes it.  A register keeps the representation of
 * its type, an integer or truth value as such or a term word, and a value
 * converts where it meets another type; one outside the type it converts to
 * declines.
 * Every slice of turns the run returns so the host can poll.  When the frames
 * region is full a call returns so the host can grow it, and where the heap has
 * no room for all records of a way the run returns before it builds the first;
 * nothing that the arm began with has been written over by then, so the arm
 * begins again. */
#include "prepared_pure_native.h"

#include "../native/tcalc/tisa/tisa_builder.h"
#include "../native/tcalc/tisa/tisa_x86.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

PpnAutoMode ppn_auto_mode(void) {
    static _Thread_local int mode = -1;
    if (mode < 0) {
        const char *setting = getenv("CETTA_PREPARED_PURE_NATIVE");
        mode = setting && !strcmp(setting, "0") ? PPN_AUTO_OFF
             : setting && !strcmp(setting, "eager") ? PPN_AUTO_EAGER : PPN_AUTO_WORK;
    }
    return (PpnAutoMode)mode;
}

/* How many turns a run makes between two polls: the most, or fewer. */
enum { PPN_SLICE = 1u << 20 };
static uint64_t ppn_slice(void) {
    static _Thread_local uint64_t turns = 0u;
    if (turns == 0u) {
        const char *setting = getenv("CETTA_PREPARED_PURE_SLICE");
        turns = setting ? strtoull(setting, NULL, 10) : 0u;
        turns = turns > 0u && turns < PPN_SLICE ? turns : PPN_SLICE;
    }
    return turns;
}

bool ppn_debug_enabled(void) {
    static _Thread_local int enabled = -1;
    if (enabled < 0) {
        const char *debug = getenv("CETTA_PREPARED_PURE_DEBUG");
        enabled = debug && debug[0] != '\0' && debug[0] != '0';
    }
    return enabled != 0;
}

enum {
    PPN_REGION_FRAMES = 0,
    PPN_REGION_STATE = 1,
    PPN_REGION_HEAP = 2,
    PPN_LEAST_HEAP = 512, /* words */
    /* the arm that waits for the activation's call, the class that the
     * activation owes at return (PpnClass) */
    PPN_FRAME_HEADER = 2u,
    PPN_FRAME_WAITS = 0, PPN_FRAME_OWED = 8,
    PPN_STATE_PC = 0, PPN_STATE_FRAME = 8,
    PPN_STATE_VALUE = 16, PPN_STATE_SCRATCH = 24, PPN_STATE_HEAP_TOP = 32,
    /* PPN_FLAG, while it serves something else */
    PPN_STATE_ASIDE = 56,
    /* the arm of the equation that takes a call (Choice) */
    PPN_STATE_CHOSEN = 40,
    /* the frame of the nearest protected key, or PPN_NONE */
    PPN_STATE_NEAREST = 48,
    PPN_STATE_MARK = 64,
    PPN_STATE_ARGS = PPN_STATE_MARK + 8 * PPN_MARK_SLOTS,
    /* a word for each value of a path, for when no register is free */
    PPN_VALUES = 128,
    PPN_STATE_SPILL = PPN_STATE_ARGS + 8 * PPN_MAX_ARITY,
    PPN_STATE_PREFIX = PPN_STATE_SPILL + 8 * PPN_VALUES,
    PPN_STATE_LAST = PPN_STATE_PREFIX + 8,
    PPN_STATE_FIELD = PPN_STATE_LAST + 8,
    PPN_POSITION_BYTES = PPN_STATE_FIELD + 8 - PPN_STATE_PREFIX,
};
#define PPN_NONE UINT64_MAX

/* The run's codes, in ret_val. */
enum { PPN_CODE_ANSWER = 0, PPN_CODE_EMPTY, PPN_CODE_DECLINE, PPN_CODE_ROOM,
       PPN_CODE_YIELD, PPN_CODE_HEAP, PPN_CODE_OPEN, PPN_CODE_PIECE, PPN_CODE_ASK };

/* t-ISA registers.  A division wants R2 and R8 for itself. */
enum { R1 = 1, R2, R3, R4, R_PC, R6, R7, R8, R_FRAME, R_STATE, R_FRAMES };

/* Between two arms: the answer, for the arm after a call; and the first
 * arguments, for the arms that begin with one. */
enum { R_ANSWER = R2, PPN_REGISTER_ARGUMENTS = 3 };
static const uint8_t argument_register[PPN_REGISTER_ARGUMENTS] = {R3, R6, R7};

/* A question of the code: words [first, +count) of its answer go to the registers
 * that `places` says; without an answer the run goes on at `target`. */
typedef struct {
    uint32_t number, target, first, count;
} Question;

/* Word `word` of an answer goes to register `reg`, whose type is `type`. */
typedef struct {
    uint32_t word, reg;
    PpnType type;
} AnswerPlace;

struct PpnImage {
    TcIsaProgram entry; /* only the region and argument declarations survive compilation */
    TcIsaX86 code;
    uint32_t frame_bytes;
    uint32_t root_code, root_registers, root_argument_base, root_arguments;
    uint32_t piece_results;
    PpnType root_type;
    PpnType argument_types[PPN_MAX_ARITY];
#ifdef CETTA_PREPARED_SCALAR_SLOTS
    size_t tail_entry_count;
    uint8_t *tail_arities;
    PpnType *tail_parameters;
    PpnType *tail_results;
#endif
    uint8_t *frames;
    size_t frames_len;
    uint8_t *state;
    size_t state_len;
    PpnHeap heap;
    size_t constant_words; /* the heap's prefix of the program's constants */
    PpnOpen *open;
    PpnAsk *ask;
    void *asker;
    Question *questions; /* by code, NULL without any */
    AnswerPlace *places;
    PpnCapturePrefix *capture_prefix;
    size_t most_bytes, most_heap, most_frames; /* the program's limit, the call's; 0: none */
    /* What the collector reads: each body's register types, the body of
     * each code index, the registers that are still read from there on, as
     * a set of live_words words, and the most heap words one block builds. */
    PpnType *body_types;
    uint32_t *body_of;
    uint64_t *live;
    uint32_t width, live_words;
    uint32_t *absent; /* where none goes on (find_absent), NULL without keys */
    /* Of each head the arguments that a call looks at and that are terms, a
     * bit each; the head of each equation; and the words behind the heap's
     * last record that a look at one can span. */
    uint32_t *reads, *terms, *head_of;
    uint32_t *awaited; /* of each call the register that its answer goes to */
    size_t head_len, slack_words;
    uint64_t waiting_arms; /* the number of the first arm that goes on after a call */
#ifdef CETTA_PREPARED_TERM_LOANS
    bool transports_expressions;
#endif
    size_t code_len;
    size_t block_words;
    const char *declined;  /* why the last run declined, */
    bool overflowed;       /* and whether for that */
    uint32_t tight;        /* its collections that gave little */
    uint64_t turns;        /* of the last run */
};

static bool heap_reserve(PpnHeap *heap, size_t words);

/* The arguments and constants have their storage already. Only these three
 * operations can ask for more room and go on in the middle of a run. */
static bool may_grow_heap(const PpnImage *im) {
    return im->block_words != 0u || im->open != NULL || im->questions != NULL;
}

/* ---- statements ---------------------------------------------------------- */

typedef TcIsaArena Builder;

/* Short forms for nested t-ISA blocks. */
static const TcIsaStmt *seq(Builder *b, const TcIsaStmt *x, const TcIsaStmt *y) {
    return tisa_stmt_seq(b, x, y);
}

static const TcIsaStmt *when(Builder *b, uint8_t cond, const TcIsaStmt *then_b,
                             const TcIsaStmt *else_b) {
    return tisa_stmt_if(b, cond, then_b, else_b);
}

static const TcIsaStmt *leave(Builder *b, uint64_t code) {
    return seq(b, tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_U64,
                                                  .dst = R1, .imm64 = code}),
               tisa_stmt_return(b, TISA_OUTCOME_FIRED, R1));
}

/* A loop whose turns each pay `units` of the run's allowance; one that is not
 * paid for runs `pause` instead. */
static const TcIsaStmt *funded(Builder *b, uint32_t units, const TcIsaStmt *body,
                               const TcIsaStmt *pause) {
    TcIsaStmt *s = tisa_stmt_new(b, TISA_CTRL_FUNDED_LOOP);
    if (!s)
        return NULL;
    s->u.funded_loop.units = units;
    s->u.funded_loop.body = body;
    s->u.funded_loop.pause = pause;
    return s;
}

/* The end of the innermost such loop. */
static const TcIsaStmt *leave_loop(Builder *b) {
    return tisa_stmt_new(b, TISA_CTRL_LEAVE);
}

static const TcIsaStmt *imm(Builder *b, uint8_t dst, uint64_t value) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_U64,
                                           .dst = dst, .imm64 = value});
}

static const TcIsaStmt *imm_bool(Builder *b, uint8_t dst, bool value) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_BOOL,
                                           .dst = dst, .imm64 = value ? 1u : 0u});
}

static const TcIsaStmt *mov(Builder *b, uint8_t dst, uint8_t src) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_MOV, .ty = TISA_TYPE_U64,
                                           .dst = dst, .src1 = src});
}

static const TcIsaStmt *bin(Builder *b, TcIsaBinOp op, TcIsaValType ty,
                            uint8_t dst, uint8_t x, uint8_t y) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op,
                                           .ty = ty, .dst = dst, .src1 = x, .src2 = y});
}

/* dst := x op the constant k. */
static const TcIsaStmt *bin_imm(Builder *b, TcIsaBinOp op, TcIsaValType ty,
                                uint8_t dst, uint8_t x, uint64_t k) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op,
                                           .ty = ty, .dst = dst, .src1 = x,
                                           .bit_width = 1u, .imm64 = k});
}

static const TcIsaStmt *shift(Builder *b, TcIsaShiftOp op, uint8_t dst,
                              uint8_t src, uint8_t by) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_SHIFT, .subop = (uint8_t)op,
                                           .ty = TISA_TYPE_U64, .dst = dst, .src1 = src,
                                           .bit_width = by});
}

static const TcIsaStmt *shl(Builder *b, uint8_t dst, uint8_t src, uint8_t by) {
    return shift(b, TISA_SHIFT_SHL, dst, src, by);
}

static const TcIsaStmt *shru(Builder *b, uint8_t dst, uint8_t src, uint8_t by) {
    return shift(b, TISA_SHIFT_SHRU, dst, src, by);
}

static const TcIsaStmt *shrs(Builder *b, uint8_t dst, uint8_t src, uint8_t by) {
    return shift(b, TISA_SHIFT_SHRS, dst, src, by);
}

static const TcIsaStmt *pick(Builder *b, uint8_t dst, uint8_t cond,
                             uint8_t if_true, uint8_t if_false) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_SELECT, .ty = TISA_TYPE_U64,
                                           .dst = dst, .src3 = cond, .src1 = if_true,
                                           .src2 = if_false});
}

static const TcIsaStmt *cmp(Builder *b, TcIsaCmpCond cond, uint8_t dst,
                            uint8_t x, uint8_t y) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)cond,
                                           .ty = TISA_TYPE_U64, .dst = dst, .src1 = x,
                                           .src2 = y});
}

static const TcIsaStmt *cmp_imm(Builder *b, TcIsaCmpCond cond, uint8_t dst,
                                uint8_t x, uint64_t k) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)cond,
                                           .ty = TISA_TYPE_U64, .dst = dst, .src1 = x,
                                           .bit_width = 1u, .imm64 = k});
}

static const TcIsaStmt *base(Builder *b, uint8_t dst, uint8_t region) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_PTR,
                                           .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                                           .dst = dst, .src1 = TISA_V0,
                                           .disp32 = (int32_t)(16u * region)});
}

static const TcIsaStmt *length(Builder *b, uint8_t dst, uint8_t region) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64,
                                           .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                                           .dst = dst, .src1 = TISA_V0,
                                           .disp32 = (int32_t)(16u * region + 8u)});
}

static const TcIsaStmt *addr(Builder *b, uint8_t region, uint8_t dst,
                             uint8_t base_reg, uint8_t index, int32_t disp) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_ADDR, .ty = TISA_TYPE_PTR,
                                           .region_id = region, .dst = dst, .src1 = base_reg,
                                           .src2 = index, .scale_lg2 = 0u, .disp32 = disp});
}

static const TcIsaStmt *load(Builder *b, uint8_t region, uint8_t dst,
                             uint8_t ptr, int32_t disp) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64,
                                           .subop = TISA_MEM_U64, .region_id = region,
                                           .dst = dst, .src1 = ptr, .disp32 = disp});
}

static const TcIsaStmt *store(Builder *b, uint8_t region, uint8_t ptr,
                              int32_t disp, uint8_t value) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_STORE, .ty = TISA_TYPE_U64,
                                           .subop = TISA_MEM_U64, .region_id = region,
                                           .src1 = ptr, .src2 = value, .disp32 = disp});
}

/* The constant k to memory. */
static const TcIsaStmt *store_imm(Builder *b, uint8_t region, uint8_t ptr,
                                  int32_t disp, uint64_t k) {
    return tisa_stmt_instr(b, (TcIsaInstr){.op = TISA_OP_STORE, .ty = TISA_TYPE_U64,
                                           .subop = TISA_MEM_U64, .region_id = region,
                                           .src1 = ptr, .disp32 = disp, .bit_width = 1u, .imm64 = k});
}

/* ---- types --------------------------------------------------------------- */

typedef struct {
    const PpnView *view;
    PpnType *params;      /* heads' parameters, PPN_MAX_ARITY each */
    PpnType *results;     /* heads' results; the root's at head_len */
    PpnType *regs;        /* per body (equation, then the root), per register */
    uint32_t width;       /* registers per body */
    uint32_t *body_of;    /* the body each code index belongs to */
    uint32_t *head_of;    /* the head of each equation */
    bool *enters;         /* per head: a call that no equation takes enters its
                             unmatched_equation (enter_unmatched) */
    bool changed;
} Types;

/* Two known types meet in a term. */
static void join(Types *t, PpnType *slot, PpnType ty) {
    if (ty == PPN_TYPE_UNKNOWN || *slot == ty || *slot == PPN_TYPE_TERM)
        return;
    *slot = *slot == PPN_TYPE_UNKNOWN ? ty : PPN_TYPE_TERM;
    t->changed = true;
}

static PpnType operand_type(const Types *t, uint32_t body, PpnOperand o) {
    if (o.literal)
        return o.literal_type;
    return o.reg < t->width ? t->regs[(size_t)body * t->width + o.reg]
                            : PPN_TYPE_UNKNOWN;
}

static PpnType *reg_type(Types *t, uint32_t body, uint32_t reg) {
    return reg < t->width ? &t->regs[(size_t)body * t->width + reg] : NULL;
}

static bool op_is_comparison(uint8_t op) { return op >= PPN_EQ; }
static bool op_is_boolean(uint8_t op) { return op >= PPN_AND && op <= PPN_NOT; }

/* Whether the host may compute the code (PpnCode.hosted), or always does. */
static bool can_ask(const PpnCode *code) {
    return code->kind == PPN_ASK ||
        (code->hosted && (code->kind == PPN_BINARY || code->kind == PPN_BRANCH_BINARY));
}

static bool falls_through(const PpnCode *code) {
    return !code->returns && code->kind != PPN_JUMP && code->kind != PPN_TAIL_CALL &&
        code->kind != PPN_RETURN && code->kind != PPN_FAIL && code->kind != PPN_DECLINE &&
        code->kind != PPN_RELEASE;
}
static bool can_jump(const PpnCode *code) {
    return code->kind == PPN_BRANCH || code->kind == PPN_BRANCH_BINARY ||
        code->kind == PPN_JUMP || (code->kind == PPN_MATCH && code->target != PPN_NO_TARGET) ||
        code->kind == PPN_PROTECT || code->kind == PPN_RELEASE ||
        (code->kind == PPN_ASK && code->target != PPN_NO_TARGET);
}

/* Whether a call or a question puts its answer in register reg. */
static bool answers_in(const PpnView *v, const PpnCode *code, uint32_t reg) {
    if (code->kind == PPN_CALL || code->kind == PPN_BINARY)
        return !code->returns && code->dst == reg;
    for (uint32_t k = 0u; code->kind == PPN_ASK && k < code->op_count; k++)
        if (v->match_ops[code->first_op + k].operand == reg)
            return true;
    return false;
}

/* For each code where an answer of none goes on that it gives, or a call that
 * it makes, in its own activation: at the target of the innermost PROTECT
 * around it, or PPN_NO_TARGET.  A PROTECT and its RELEASE are outside of the
 * key between them.  *calls, for both: whether the key calls, so that its
 * frame has to be found from a callee.  False where the keys do not nest, or
 * one holds the end of its body. */
static bool find_absent(const PpnView *v, uint32_t *absent, bool *calls) {
    uint32_t *open = malloc(sizeof(*open) * (v->code_len + 1u));
    bool ok = open != NULL;
    for (size_t body = 0u; ok && body <= v->equation_len; body++) {
        uint32_t first = body < v->equation_len ? v->equations[body].first_code : v->root_code;
        uint32_t end = body < v->equation_len ? v->equations[body].end_code : v->root_end;
        size_t depth = 0u;
        for (uint32_t c = first; ok && c < end && c < v->code_len; c++) {
            const PpnCode *code = &v->code[c];
            if (code->kind == PPN_RELEASE) {
                uint32_t protect = depth > 0u ? open[--depth] : c;
                ok = protect < c && v->code[protect].target == c + 1u && c + 1u < end &&
                    code->target > c + 1u && code->target < end;
                if (!ok)
                    break;
                calls[c] = calls[protect];
                if (calls[c] && depth > 0u)
                    calls[open[depth - 1u]] = true;
            }
            absent[c] = depth > 0u ? v->code[open[depth - 1u]].target : PPN_NO_TARGET;
            if (code->kind == PPN_PROTECT) {
                open[depth++] = c;
            } else if (depth > 0u) {
                ok = !code->returns && code->kind != PPN_RETURN &&
                    code->kind != PPN_TAIL_CALL && code->kind != PPN_EXTEND;
                calls[open[depth - 1u]] |= code->kind == PPN_CALL;
            }
        }
        ok = ok && depth == 0u;
    }
    free(open);
    return ok;
}

/* The body a code index belongs to: reached from a body's first code by
 * falling through, branching and jumping, not across calls' callees. */
static bool assign_bodies(const PpnView *v, uint32_t *body_of) {
    size_t bodies = v->equation_len + 1u;
    uint32_t *stack = malloc(sizeof(*stack) * (2u * v->code_len + 1u));
    if (!stack)
        return false;
    for (size_t c = 0u; c < v->code_len; c++)
        body_of[c] = UINT32_MAX;
    bool ok = true;
    for (size_t body = 0u; ok && body < bodies; body++) {
        uint32_t first = body < v->equation_len ? v->equations[body].first_code
                                                : v->root_code;
        uint32_t end = body < v->equation_len ? v->equations[body].end_code
                                              : v->root_end;
        if (first >= end || end > v->code_len) {
            ok = false;
            break;
        }
        size_t top = 0u;
        stack[top++] = first;
        while (ok && top > 0u) {
            uint32_t c = stack[--top];
            if (c < first || c >= end) {
                ok = false;
                break;
            }
            if (body_of[c] == body)
                continue;
            if (body_of[c] != UINT32_MAX) {
                ok = false; /* code shared by two bodies */
                break;
            }
            body_of[c] = (uint32_t)body;
            const PpnCode *code = &v->code[c];
            if (falls_through(code))
                stack[top++] = c + 1u;
            if (can_jump(code))
                stack[top++] = code->target;
        }
    }
    free(stack);
    return ok;
}

static void live_operand(uint64_t *live, uint32_t width, PpnOperand o) {
    if (!o.literal && o.reg < width)
        live[o.reg / 64u] |= UINT64_C(1) << o.reg % 64u;
}
static void dead_register(uint64_t *live, uint32_t width, uint32_t reg) {
    if (reg < width)
        live[reg / 64u] &= ~(UINT64_C(1) << reg % 64u);
}

/* For each code index of a body the registers that the code from there on
 * reads before it writes them, `words` words each.  A pass goes backwards;
 * where a jump goes back there is one more until nothing changes.  The last
 * set is for the work.  A code of a protected key can go on where its absence
 * does, before it has written anything, and so can a call that comes back to
 * the RELEASE: what is read there stays live. */
static void find_live(const PpnView *v, const uint32_t *body_of, const uint32_t *absent,
                      uint32_t width, uint64_t *live, uint32_t words) {
    uint64_t *now = live + v->code_len * words;
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t c = v->code_len; c-- > 0u;) {
            if (body_of[c] == UINT32_MAX)
                continue;
            const PpnCode *code = &v->code[c];
            if (falls_through(code))
                memcpy(now, live + (c + 1u) * words, words * sizeof(*now));
            else
                memset(now, 0, words * sizeof(*now));
            const PpnMatchOp *ops = &v->match_ops[code->first_op];
            uint32_t op_count = code->kind == PPN_MATCH || code->kind == PPN_ASK
                ? code->op_count : 0u;
            if (code->kind == PPN_MOVE || code->kind == PPN_BINARY || code->kind == PPN_BUILD ||
                code->kind == PPN_CALL)
                dead_register(now, width, code->dst);
            for (uint32_t k = 0u; k < op_count; k++)
                if (ops[k].kind == PPN_MATCH_BIND)
                    dead_register(now, width, ops[k].operand);
            for (uint32_t w = 0u; can_jump(code) && w < words; w++)
                now[w] |= live[(size_t)code->target * words + w];
            size_t none = !absent ? PPN_NO_TARGET
                : code->kind == PPN_RELEASE ? c + 1u : absent[c];
            for (uint32_t w = 0u; none != PPN_NO_TARGET && w < words; w++)
                now[w] |= live[none * words + w];
            for (uint32_t k = 0u; k < op_count; k++) {
                bool own = false; /* the pattern itself has bound it before */
                for (uint32_t j = 0u; j < k && !own; j++)
                    own = ops[j].kind == PPN_MATCH_BIND && ops[j].operand == ops[k].operand;
                if (ops[k].kind == PPN_MATCH_SAME && !own)
                    live_operand(now, width, (PpnOperand){.reg = ops[k].operand});
            }
            if (code->kind == PPN_BUILD || code->kind == PPN_EXTEND || code->kind == PPN_ASK ||
                code->kind == PPN_CALL || code->kind == PPN_TAIL_CALL) {
                for (uint32_t i = 0u; i < code->argc; i++)
                    live_operand(now, width, v->args[code->first_arg + i]);
            } else if (code->kind != PPN_JUMP && code->kind != PPN_FAIL &&
                       code->kind != PPN_DECLINE && code->kind != PPN_MARK &&
                       code->kind != PPN_PROTECT && code->kind != PPN_RELEASE)
                live_operand(now, width, code->a);
            if (code->kind == PPN_BINARY || code->kind == PPN_BRANCH_BINARY)
                live_operand(now, width, code->b);
            if (memcmp(now, live + c * words, words * sizeof(*now))) {
                memcpy(live + c * words, now, words * sizeof(*now));
                changed = true;
            }
        }
    }
}

/* The types a match program gives the locals it binds, its registers typed
 * `first` (the first `first_count`) and terms (the rest).  False where a
 * program reads a register nothing loaded. */
static bool infer_match(Types *t, uint32_t body, const PpnMatchOp *ops,
                        uint32_t op_count, const PpnType *first,
                        uint32_t first_count) {
    PpnType regs[PPN_MATCH_REGISTERS];
    for (uint32_t r = 0u; r < PPN_MATCH_REGISTERS; r++)
        regs[r] = r < first_count ? first[r] : PPN_TYPE_UNKNOWN;
    for (uint32_t i = 0u; i < op_count; i++) {
        const PpnMatchOp *op = &ops[i];
        if (op->source >= PPN_MATCH_REGISTERS)
            return false;
        switch (op->kind) {
        case PPN_MATCH_BIND: {
            PpnType *local = reg_type(t, body, op->operand);
            if (!local)
                return false;
            join(t, local, regs[op->source]);
            break;
        }
        case PPN_MATCH_EXPR:
            if (op->operand + op->length > PPN_MATCH_REGISTERS)
                return false;
            for (uint32_t k = 0u; k < op->length; k++)
                regs[op->operand + k] = PPN_TYPE_TERM;
            break;
        case PPN_MATCH_SAME:
            if (!reg_type(t, body, op->operand))
                return false;
            break;
        default:
            break;
        }
    }
    return true;
}

/* UINT32_MAX for an equation of no head. */
static void assign_heads(const PpnView *v, uint32_t *head_of) {
    for (size_t e = 0u; e < v->equation_len; e++)
        head_of[e] = UINT32_MAX;
    for (size_t h = v->head_len; h-- > 0u;)
        for (uint32_t i = 0u; i < v->heads[h].equation_count; i++)
            if ((size_t)v->heads[h].first_equation + i < v->equation_len)
                head_of[v->heads[h].first_equation + i] = (uint32_t)h;
    for (size_t h = v->head_len; h-- > 0u;)
        if (v->heads[h].unmatched == PPN_UNMATCHED_ENTERS &&
            v->heads[h].unmatched_equation < v->equation_len)
            head_of[v->heads[h].unmatched_equation] = (uint32_t)h;
}

/* Whether equation e is what an unmatched call of its head does. */
static bool is_unmatched_equation(const Types *t, size_t e) {
    uint32_t h = t->head_of[e];
    return h != UINT32_MAX && t->view->heads[h].unmatched == PPN_UNMATCHED_ENTERS &&
        t->view->heads[h].unmatched_equation == e;
}

/* The type of a op b.  Two integers give one, or the run declines; the host gives any
 * number, and so does a quotient that it may compute (PpnCode.hosted). */
static PpnType binary_type(const Types *t, uint32_t body, const PpnCode *code) {
    if (op_is_comparison(code->op))
        return PPN_TYPE_BOOL;
    return code->hosted && (code->op == PPN_DIV ||
                            operand_type(t, body, code->a) == PPN_TYPE_TERM ||
                            operand_type(t, body, code->b) == PPN_TYPE_TERM)
        ? PPN_TYPE_TERM : PPN_TYPE_INT;
}

static bool infer(Types *t) {
    const PpnView *v = t->view;
    size_t root = v->equation_len;
    for (uint32_t i = 0u; i < v->root_arguments; i++)
        t->regs[root * t->width + v->root_argument_base + i] =
            v->root_argument_types[i];
    for (int round = 0; round < 64; round++) {
        t->changed = false;
        for (size_t e = 0u; e < v->equation_len; e++) {
            const PpnEquation *eq = &v->equations[e];
            uint32_t head = t->head_of[e];
            if (head != UINT32_MAX && is_unmatched_equation(t, e) && !t->enters[head])
                continue;
            if (head == UINT32_MAX || eq->arity > PPN_MAX_ARITY ||
                !infer_match(t, (uint32_t)e, &v->match_ops[eq->first_op],
                             eq->op_count,
                             &t->params[(size_t)head * PPN_MAX_ARITY], eq->arity))
                return false;
            if (eq->result_type != PPN_TYPE_UNKNOWN) {
                if ((unsigned)eq->result_type > PPN_TYPE_TERM)
                    return false;
                join(t, &t->results[head], eq->result_type);
            }
        }
        /* An argument's type goes to the functions called and a result's
         * back to their callers, so every other round goes backwards. */
        for (size_t turn = 0u; turn < v->code_len; turn++) {
            size_t c = round % 2 ? v->code_len - 1u - turn : turn;
            const PpnCode *code = &v->code[c];
            uint32_t body = t->body_of[c];
            if (body == UINT32_MAX)
                continue;
            PpnType *result = body < v->equation_len
                ? NULL : &t->results[v->head_len];
            if (body < v->equation_len) {
                uint32_t h = t->head_of[body];
                if (h != UINT32_MAX)
                    result = &t->results[h];
            }
            if (!result)
                return false;
            PpnType value = PPN_TYPE_UNKNOWN;
            switch (code->kind) {
            case PPN_MOVE:
                value = operand_type(t, body, code->a);
                break;
            case PPN_BINARY:
                value = binary_type(t, body, code);
                break;
            case PPN_BUILD:
                value = PPN_TYPE_TERM;
                break;
            case PPN_EXTEND:
                join(t, result, PPN_TYPE_TERM);
                break;
            case PPN_MATCH: {
                PpnType matched = operand_type(t, body, code->a);
                if (!infer_match(t, body, &v->match_ops[code->first_op],
                                 code->op_count, &matched, 1u))
                    return false;
                break;
            }
            case PPN_ASK: {
                PpnType answered[PPN_MATCH_REGISTERS];
                for (uint32_t k = 0u; k < PPN_MATCH_REGISTERS; k++)
                    answered[k] = PPN_TYPE_TERM;
                if (code->argc > PPN_MAX_ARITY || code->returns ||
                    !infer_match(t, body, &v->match_ops[code->first_op], code->op_count,
                                 answered, PPN_MATCH_REGISTERS))
                    return false;
                break;
            }
            case PPN_CALL:
            case PPN_TAIL_CALL:
                if (code->callee >= v->head_len || code->argc > PPN_MAX_ARITY)
                    return false;
                for (uint32_t i = 0u; i < code->argc; i++)
                    join(t, &t->params[(size_t)code->callee * PPN_MAX_ARITY + i],
                         operand_type(t, body, v->args[code->first_arg + i]));
                /* A callee answers in its result type into the register (or
                 * the answer) its call takes: the two have one type. */
                if (code->kind == PPN_TAIL_CALL) {
                    join(t, result, t->results[code->callee]);
                    join(t, &t->results[code->callee], *result);
                } else {
                    value = t->results[code->callee];
                    PpnType *dst = code->returns ? result : reg_type(t, body, code->dst);
                    if (dst)
                        join(t, &t->results[code->callee], *dst);
                }
                break;
            case PPN_RETURN:
                join(t, result, operand_type(t, body, code->a));
                break;
            default:
                break;
            }
            if (code->kind == PPN_MOVE || code->kind == PPN_BINARY ||
                code->kind == PPN_BUILD || code->kind == PPN_CALL) {
                PpnType *dst = reg_type(t, body, code->dst);
                if (code->returns)
                    join(t, result, value);
                else if (dst)
                    join(t, dst, value);
                else
                    return false;
            }
        }
        if (!t->changed)
            return true;
    }
    return false;
}

/* An unmatched call is a term.  Where the head's other answers are integers or
 * truth values it stays with the register code, so that these keep their own
 * representation: the types are inferred without the unmatched equations, and
 * then with those of the heads that answer terms, whose types they leave as
 * they are.  `own_body` holds the body of each code. */
static bool enter_unmatched(Types *t, const uint32_t *own_body) {
    const PpnView *v = t->view;
    bool some = false;
    for (size_t h = 0u; h < v->head_len; h++) {
        bool enters = v->heads[h].unmatched == PPN_UNMATCHED_ENTERS &&
            t->results[h] == PPN_TYPE_TERM;
        for (uint32_t i = 0u; enters && i < v->heads[h].arity; i++)
            enters = t->params[h * PPN_MAX_ARITY + i] != PPN_TYPE_UNKNOWN;
        t->enters[h] = enters;
        some |= enters;
    }
    for (size_t c = 0u; some && c < v->code_len; c++)
        if (own_body[c] < v->equation_len && is_unmatched_equation(t, own_body[c]) &&
            t->enters[t->head_of[own_body[c]]])
            t->body_of[c] = own_body[c];
    return !some || infer(t);
}

/* Every operand's type known and fitting its use. */
static bool check_types(const Types *t, char *why, size_t why_size) {
    const PpnView *v = t->view;
    for (size_t c = 0u; c < v->code_len; c++) {
        const PpnCode *code = &v->code[c];
        uint32_t body = t->body_of[c];
        if (body == UINT32_MAX)
            continue;
        PpnType a = operand_type(t, body, code->a);
        PpnType b2 = operand_type(t, body, code->b);
        bool ok = true;
        switch (code->kind) {
        case PPN_MARK:
            ok = code->position < PPN_MARK_SLOTS;
            break;
        case PPN_MOVE:
        case PPN_RETURN:
        case PPN_MATCH:
        case PPN_BRANCH:
        case PPN_OF_CLASS:
            ok = a != PPN_TYPE_UNKNOWN;
            break;
        case PPN_BINARY:
        case PPN_BRANCH_BINARY:
            ok = a != PPN_TYPE_UNKNOWN && b2 != PPN_TYPE_UNKNOWN;
            if (code->kind == PPN_BRANCH_BINARY)
                ok = ok && op_is_comparison(code->op);
            if (code->op == PPN_SAME_TYPED && !code->hosted)
                ok = ok && a == b2 && a != PPN_TYPE_TERM;
            if (code->hosted && code->returns)
                ok = false; /* the value has a register, where the host puts it */
            break;
        case PPN_EXTEND: {
            const PpnCode *next = c + 1u < v->code_len ? code + 1 : NULL;
            bool followed = next && (next->kind == PPN_EXTEND
                ? code->position < next->position
                : next->kind == PPN_TAIL_CALL && next->callee == 0u &&
                  next->argc == v->root_arguments);
            if (code->dst >= code->argc || code->returns ||
                code->position >= v->piece_results || !followed ||
                body >= v->equation_len || t->head_of[body] != 0u ||
                v->heads[0].range != PPN_CLASS_ANY || v->heads[0].range_from_parameter) {
                snprintf(why, why_size, "code %zu: invalid result position", c);
                return false;
            }
        }
        /* fall through */
        case PPN_BUILD:
        case PPN_CALL:
        case PPN_TAIL_CALL:
        case PPN_ASK:
            for (uint32_t i = 0u; ok && i < code->argc; i++)
                ok = operand_type(t, body, v->args[code->first_arg + i]) !=
                    PPN_TYPE_UNKNOWN;
            break;
        default:
            break;
        }
        if (!ok) {
            snprintf(why, why_size, "code %zu: an operand of unknown or unfit type", c);
            return false;
        }
    }
    for (size_t e = 0u; e < v->equation_len; e++) {
        const PpnEquation *eq = &v->equations[e];
        if (eq->guarded &&
            (operand_type(t, (uint32_t)e, eq->guard.a) == PPN_TYPE_UNKNOWN ||
             operand_type(t, (uint32_t)e, eq->guard.b) == PPN_TYPE_UNKNOWN)) {
            snprintf(why, why_size, "equation %zu: a guard over an untyped local", e);
            return false;
        }
    }
    if (t->results[v->head_len] == PPN_TYPE_UNKNOWN) {
        snprintf(why, why_size, "the root's answer has no known type");
        return false;
    }
    return true;
}

/* ---- code ---------------------------------------------------------------- */

/* What lies ahead of a code on the ways from it to where its path leaves. */
typedef struct {
    uint32_t ways;   /* how many ways come to it */
    uint32_t size;   /* the codes from it on, where ways part each on its own */
    uint32_t copies; /* how often it stands in an arm that began elsewhere */
    uint32_t bytes;  /* the most that one way builds in the heap */
    bool returns;    /* the arm may begin again: it builds, calls or looks at a loan */
} Ahead;

/* The dispatch goes on at an arm, by number: at a code; at a call of a head;
 * at the choice among the equations that such a call has from one of them on;
 * and after a call that has been answered. */
typedef enum {
    CHOICE_OPEN = 0,  /* none before it takes the call */
    CHOICE_REFUTED,   /* nor here, and a guard has refuted one */
    CHOICE_MADE,      /* one before it does, whose CHOICE_ENTERED the state names */
    CHOICE_ENTERED,   /* this one takes it */
    CHOICES,
} Choice;

typedef struct {
    Builder *b;
    const PpnView *v;
    const Types *t;
    PpnImage *im;
    uint32_t frame_bytes;
    uint32_t width;       /* registers per frame */
    uint32_t longest;     /* elements of the longest expression that a pattern asks for */
    bool owes;            /* some typed head owes a class at return */
    /* find_absent's, or NULL where no key is protected.  A frame then has two
     * words more: where none goes on, and the frame of the next key outside. */
    const uint32_t *absent;
    const bool *calls;
    Ahead *ahead;         /* per code */
    Ahead *choices;       /* per equation: the choice from it on, without `ways` */
    bool *loops;          /* per head: its call is a loop */
    bool *restarts;       /* per head: some code of it can make an arm begin again */
    bool *wanted;         /* per arm: some way goes there */
    uint32_t *arms;       /* those that are wanted, in the order in which they were */
    size_t arm_len;
} Gen;

static int32_t reg_disp(uint32_t reg) {
    return (int32_t)(8u * (PPN_FRAME_HEADER + reg));
}

static uint64_t call_arm(const PpnView *v, uint32_t head) {
    return v->code_len + head;
}

static uint64_t choice_arm(const PpnView *v, uint32_t equation, Choice choice) {
    return v->code_len + v->head_len + (uint64_t)equation * CHOICES + choice;
}

static uint64_t waiting_arm(const PpnView *v, uint32_t c) {
    return v->code_len + v->head_len + v->equation_len * CHOICES + c;
}

static size_t arm_count(const PpnView *v) {
    return waiting_arm(v, (uint32_t)v->code_len);
}

/* The arm's number: some way goes there. */
static uint64_t to_arm(Gen *g, uint64_t arm) {
    if (!g->wanted[arm]) {
        g->wanted[arm] = true;
        g->arms[g->arm_len++] = (uint32_t)arm;
    }
    return arm;
}

static const TcIsaStmt *frame_pointer(Gen *g) {
    /* Every live frame offset satisfies R_FRAME + frame_bytes <= s0_len:
     * ppn_run sizes frames >= max(64*frame_bytes, root_bytes) for frame 0,
     * a call checks that there is room for one frame more, a tail call keeps
     * the frame, and answer() goes back to a live caller frame.
     * Forming R4 at +S then stepping back -S establishes F_ROOM = S in tisa_x86. */
    Builder *b = g->b;
    int32_t s = (int32_t)g->frame_bytes;
    return seq(b, addr(b, PPN_REGION_FRAMES, R4, R_FRAMES, R_FRAME, s),
               addr(b, PPN_REGION_FRAMES, R4, R4, 0xFFu, -s));
}

static const TcIsaStmt *decline(Gen *g) {
    return leave(g->b, PPN_CODE_DECLINE);
}

/* An answer of none that a callee may give: on at the nearest protected key,
 * in its frame, with every frame above it gone; or the run's answer.  Sets
 * R4, R_FRAME and R_PC; uses R1 and R2. */
static const TcIsaStmt *none(Gen *g) {
    Builder *b = g->b;
    if (!g->absent)
        return leave(b, g->v->none_declines ? PPN_CODE_DECLINE : PPN_CODE_EMPTY);
    const TcIsaStmt *there =
        seq(b, mov(b, R_FRAME, R1),
        seq(b, frame_pointer(g),
               load(b, PPN_REGION_FRAMES, R_PC, R4, reg_disp(g->width))));
    return seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_NEAREST),
           seq(b, cmp_imm(b, TISA_CMP_EQ, R2, R1, PPN_NONE),
               when(b, R2, leave(b, PPN_CODE_EMPTY), there)));
}

/* Whether some value does not match. */
static bool can_mismatch(const PpnView *v, const PpnCode *code) {
    for (uint32_t k = 0u; k < code->op_count; k++)
        if (v->match_ops[code->first_op + k].kind != PPN_MATCH_BIND)
            return true;
    return false;
}

/* The type a body answers in: its head's result, or the root's. */
static PpnType body_result_type(const Gen *g, uint32_t body) {
    if (body >= g->v->equation_len)
        return g->t->results[g->v->head_len];
    uint32_t head = g->t->head_of[body];
    return head == UINT32_MAX ? PPN_TYPE_UNKNOWN : g->t->results[head];
}

/* What an equation's patterns ask of argument i: anything, an atom, or an
 * expression of some length, headed by an atom or not. */
typedef struct {
    uint8_t kind;        /* 0 anything, 1 an atom, 2 an expression */
    PpnOperand atom;     /* the atom, or the expression's head */
    bool headed;
    uint32_t length;
} Shape;

static Shape argument_shape(const PpnView *v, const PpnEquation *eq, uint32_t i) {
    const PpnMatchOp *ops = &v->match_ops[eq->first_op];
    Shape shape = {0};
    for (uint32_t k = 0u; k < eq->op_count; k++) {
        if (ops[k].source != i)
            continue;
        if (ops[k].kind == PPN_MATCH_ATOM) {
            shape.kind = 1u;
            shape.atom = ops[k].literal;
        } else if (ops[k].kind == PPN_MATCH_EXPR) {
            shape.kind = 2u;
            shape.length = ops[k].length;
            for (uint32_t j = 0u; j < eq->op_count; j++)
                if (ops[j].kind == PPN_MATCH_ATOM && ops[k].length > 0u &&
                    ops[j].source == ops[k].operand) {
                    shape.headed = true;
                    shape.atom = ops[j].literal;
                }
        }
    }
    return shape;
}

static bool same_literal(PpnOperand x, PpnOperand y) {
    return x.literal_type == y.literal_type && x.value == y.value;
}

/* Whether no arguments meet both equations' patterns: at some position
 * they ask for different atoms, an atom and an expression, or expressions
 * of different lengths or heads. */
static bool disjoint(const PpnView *v, const PpnEquation *x, const PpnEquation *y) {
    for (uint32_t i = 0u; i < x->arity && i < y->arity; i++) {
        Shape a = argument_shape(v, x, i), c = argument_shape(v, y, i);
        if (a.kind == 0u || c.kind == 0u)
            continue;
        if (a.kind != c.kind ||
            (a.kind == 1u && !same_literal(a.atom, c.atom)) ||
            (a.kind == 2u && (a.length != c.length ||
                              (a.headed && c.headed && !same_literal(a.atom, c.atom)))))
            return true;
    }
    return false;
}

/* dst, a value of type `from`, := the same value as type `to`; a value
 * outside `to` declines.  Uses flag. */
static const TcIsaStmt *convert(Gen *g, uint8_t dst, PpnType from, PpnType to,
                                uint8_t flag) {
    Builder *b = g->b;
    if (from == to)
        return NULL;
    if (to == PPN_TYPE_TERM && from == PPN_TYPE_INT)
        return bin(b, TISA_BIN_SADD_CHK, TISA_TYPE_U64, dst, dst, dst);
    if (to == PPN_TYPE_TERM && from == PPN_TYPE_BOOL)
        return seq(b, shl(b, dst, dst, 3u),
                   bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, dst, dst, PPN_WORD_BOOL));
    if (from != PPN_TYPE_TERM) {
        b->failed = true;
        return NULL;
    }
    bool integer = to == PPN_TYPE_INT;
    const TcIsaStmt *bits = integer ? bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, flag, dst, 1u)
        : seq(b, bin_imm(b, TISA_BIN_XOR, TISA_TYPE_U64, flag, dst, PPN_WORD_BOOL),
                 bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, flag, flag, 7u));
    return seq(b, bits,
           seq(b, cmp_imm(b, TISA_CMP_NE, flag, flag, 0u),
           seq(b, when(b, flag, decline(g), NULL),
                  integer ? shrs(b, dst, dst, 1u) : shru(b, dst, dst, 3u))));
}

/* ---- paths ---------------------------------------------------------------
 *
 * An arm is lowered along the paths of the register code from where it begins
 * to where each leaves.  What the body's registers hold on the way is known
 * here, and stays in t-ISA registers, in the word that it came from, as a
 * constant, or as a computation that is still due.  Where a way parts, both
 * go on with that knowledge each on its own, so that they never have to agree
 * before they leave.  Frames and staged arguments are written only where a
 * path leaves: up to there the arm can begin again. */

enum {
    PPN_PATH_STEPS = 256u, /* the codes and patterns on one way through an arm, about */
    /* What several ways come to stands once more for each of them, as long as
     * its copies together take no more steps than this; for one that is short
     * four times as many, for one in a loop twice as many. */
    PPN_COPIES = 128u,
    PPN_SHORT_PATH = 24u,
    PPN_NO_PATH = 4u,      /* no longer than the way to an arm: stands wherever it is needed */
    PPN_FLAG = R1,         /* conditions, and a word on its way to memory: holds no value */
    PPN_GIVEN = PPN_MAX_ARITY + 1u,
    PPN_CALLS_ON_A_PATH = 8u,
    PPN_KIND_LOAN = 16u,   /* beside PPN_KIND_INT to PPN_KIND_BOOL */
};
#define PPN_NO_HEAD UINT32_MAX
#define PPN_NO_EQUATION UINT32_MAX

typedef enum {
    VALUE_FREE = 0,
    VALUE_WORD,       /* in register `reg`, in memory, or in both */
    VALUE_LITERAL,    /* `word`; `reg` may have it as well */
    VALUE_DUE,        /* a op b */
    VALUE_RECORD,     /* in `reg`: a pointer to the record of expression a, with room for the
                         header and g->longest elements; or to records under construction */
} ValueKind;

/* Computations beside PpnOp's ADD, SUB, MUL, REM and QUOT (by b that is not 0, nor -1
 * for QUOT) and the comparisons of integers. */
enum {
    DUE_OFFSET = 64,  /* a + the constant b, as words */
    DUE_AND,          /* the bits that both a and b have, */
    DUE_OR,           /* one of them, */
    DUE_XOR,          /* or one alone */
    DUE_UNTAG,        /* the integer of a term word */
    DUE_UNTAG_BOOL,   /* the truth value of one */
    DUE_TAG_BOOL,     /* the term word of a truth value */
};

typedef struct {
    uint8_t kind;     /* ValueKind */
    uint8_t type;     /* PpnType of the word */
    uint8_t kinds;    /* of a term word: the PPN_KIND_* that it can be */
    uint8_t reg;      /* the t-ISA register that has the word, or 0 */
    uint8_t region;   /* the word of a region that has it, at `at`; none if at < 0 */
    uint8_t base;     /* in the heap: the VALUE_RECORD that `at` counts from */
    uint8_t op, a, b;
    uint8_t record;   /* of an expression: its VALUE_RECORD, as long as that names it; of a
                         record its first element, as long as that names it in `owner` */
    uint8_t owner;
    uint8_t shown;    /* of a loan: the value that a look at it gave, as long as that names
                         it in `loan` */
    uint8_t loan;
    int32_t at;
    uint64_t word;    /* of a literal; of a record its length, or PPN_NONE where unknown:
                         then `at` is one that it does not have, or -1 */
} Value;

typedef struct {
    uint32_t reg;     /* a register of the body */
    uint8_t value;    /* what it holds */
    bool fresh;       /* bound by the pattern that is matched now */
} Held;

typedef unsigned __int128 Set;
#define ONE(v) ((Set)1 << (v))
#define EACH(v, set) \
    for (Set each_ = (set); each_ != 0 && ((v) = first_of(each_), true); each_ &= each_ - 1)

static uint32_t first_of(Set s) {
    uint64_t low = (uint64_t)s;
    return low ? (uint32_t)__builtin_ctzll(low)
               : 64u + (uint32_t)__builtin_ctzll((uint64_t)(s >> 64));
}

/* Where a path goes on after a miss: at a code; or, for the call of a head, at
 * the choice of an equation from the at-th on. */
typedef struct {
    uint32_t head;  /* PPN_NO_HEAD: a code, or PPN_NO_TARGET where there is no answer */
    uint32_t at;
} Place;

typedef struct {
    const TcIsaStmt *code;           /* what has been lowered */
    uint32_t steps;                  /* codes and patterns on the way so far */
    bool knows;                      /* what the next code asks: no place to stop at */
    Place asked;                     /* the arm whose question ask_at_once has answered last, */
    uint32_t asked_op;               /* and its number among the questions of that arm, from 1 */
    uint32_t body;                   /* whose registers are held */
    const uint64_t *live;            /* those that are read later on, or NULL for none */
    Value values[PPN_VALUES];
    Held held[PPN_VALUES];
    uint32_t held_len;
    uint32_t used;                   /* the places in VALUES that are taken */
    Set pinned;                      /* values in use beside those */
    uint16_t locked;                 /* t-ISA registers in use */
    uint16_t fixed;                  /* t-ISA registers that have their last word */
    uint8_t given[PPN_GIVEN];        /* what the arm begins with: the arguments of its call, or
                                        the answer that it waited for; 0 where unused */
    bool keeps;                      /* these are still needed */
    uint8_t args[PPN_MAX_ARITY];     /* of the call whose equation is chosen now */
    bool choosing;                   /* these are still needed */
    uint32_t called[PPN_CALLS_ON_A_PATH]; /* the heads of the last calls that the path went on with */
    uint32_t called_len;
    bool sealed;                     /* the arm cannot begin again, and has all the room */
    bool framed;                     /* R4 points to the frame */
    uint8_t area, top;               /* records under construction, and where they begin */
    uint32_t built;                  /* bytes from there on that are records */
    int32_t room;                    /* and those that there is room for */
    uint16_t match[PPN_MATCH_REGISTERS]; /* a pattern's registers: a value, or MATCH_ELEMENT */
    uint32_t chosen;                 /* the equation that takes the call, or PPN_NO_EQUATION */
    bool chosen_in_state;            /* one does, and the state names it */
    bool entered;                    /* the next one is known to take it */
    bool refuted;                    /* a guard has refuted one whose patterns match */
    Held bound[PPN_MATCH_REGISTERS]; /* what the chosen one has bound */
    uint32_t bound_len;
} Path;

/* Element k of the expression whose record is r. */
#define MATCH_ELEMENT(r, k) (uint16_t)(0x8000u | (uint32_t)(r) << 7 | (k))

typedef struct {
    Gen *g;
    uint16_t pool;                /* the t-ISA registers that can hold values */
    uint16_t homes;               /* those that hold arguments at the top of the loop */
    uint8_t home[PPN_MAX_ARITY];
    uint32_t loop;                /* the head whose calls of itself are this arm's turns */
    uint64_t start;               /* the arm */
    bool begun;                   /* it has lowered something */
    /* The code whose operands are looked at now, if the host computes it where the
     * code does not (refused), else PPN_NO_TARGET. */
    uint32_t hosted;
} Walk;

static void put(Walk *w, Path *p, const TcIsaStmt *s) {
    p->code = seq(w->g->b, p->code, s);
}

static const uint64_t *live_at(const Gen *g, size_t c) {
    return g->im->live + c * g->im->live_words;
}

static bool is_live(const uint64_t *live, uint32_t width, uint32_t reg) {
    return live && reg < width && live[reg / 64u] >> reg % 64u & 1u;
}

/* ---- values -------------------------------------------------------------- */

static uint8_t kind_of_word(uint64_t word) {
    return ppn_word_is_int(word) ? PPN_KIND_INT : ppn_word_is_symbol(word) ? PPN_KIND_SYMBOL
        : ppn_word_is_expression(word) ? PPN_KIND_EXPRESSION
        : ppn_word_is_bool(word) ? PPN_KIND_BOOL : PPN_KIND_LOAN;
}

static uint8_t any_kind(const Gen *g) {
    return PPN_KIND_INT | PPN_KIND_SYMBOL | PPN_KIND_EXPRESSION | PPN_KIND_BOOL |
        (g->v->open ? PPN_KIND_LOAN : 0u);
}

static uint8_t new_value(Walk *w, Path *p, Value x) {
    for (uint32_t v = 1u; v < PPN_VALUES; v++)
        if (p->values[v].kind == VALUE_FREE) {
            p->values[v] = x;
            p->pinned |= ONE(v);
            return (uint8_t)v;
        }
    w->g->b->failed = true;
    return 0u;
}

static uint8_t literal(Walk *w, Path *p, PpnType type, uint64_t word) {
    return new_value(w, p, (Value){.kind = VALUE_LITERAL, .type = (uint8_t)type, .at = -1,
        .kinds = type == PPN_TYPE_TERM ? kind_of_word(word) : 0u, .word = word});
}

/* A word that memory has. */
static uint8_t word_at(Walk *w, Path *p, PpnType type, uint8_t region, int32_t at) {
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = (uint8_t)type,
        .kinds = type == PPN_TYPE_TERM ? any_kind(w->g) : 0u, .region = region, .at = at});
}

/* What is known of v by a look at it, if it can be a loan; else v itself. */
static uint8_t seen(const Path *p, uint8_t v) {
    const uint8_t u = p->values[v].shown;
    const Value *x = &p->values[u];
    return u && x->loan == v &&
        (x->kind == VALUE_LITERAL || (x->kind == VALUE_WORD && (x->reg || x->at >= 0))) ? u : v;
}

/* The values that something still reads, `but` counting as computed already. */
static Set needed(const Path *p, uint32_t width, uint8_t but) {
    Set set = p->pinned;
    for (uint32_t i = 0u; i < p->held_len; i++)
        if (p->held[i].fresh || is_live(p->live, width, p->held[i].reg))
            set |= ONE(p->held[i].value);
    for (uint32_t i = 0u; p->keeps && i < PPN_GIVEN; i++)
        set |= ONE(p->given[i]);
    for (uint32_t i = 0u; p->choosing && i < PPN_MAX_ARITY; i++)
        set |= ONE(p->args[i]);
    for (uint32_t i = 0u; i < p->bound_len; i++)
        set |= ONE(p->bound[i].value);
    if (p->area)
        set |= ONE(p->area) | ONE(p->top);
    for (Set todo = set; todo != 0;) {
        uint32_t v = first_of(todo);
        todo &= todo - 1;
        const Value *x = &p->values[v];
        Set more = 0;
        if (v != but && x->kind == VALUE_DUE)
            more = ONE(x->a) | ONE(x->b);
        else if (v != but && x->kind == VALUE_WORD && !x->reg && x->at >= 0 &&
                 x->region == PPN_REGION_HEAP)
            more = ONE(x->base);
        more &= ~set;
        set |= more;
        todo |= more;
    }
    return set & ~(Set)1;
}

/* The value of a record's first element, if it is known. */
static uint8_t first_element(const Path *p, uint8_t record) {
    uint8_t v = p->values[record].kind == VALUE_RECORD ? p->values[record].record : 0u;
    return v && p->values[v].kind != VALUE_FREE && p->values[v].owner == record ? v : 0u;
}

/* Whether v tells more about a value of `kept`: what a look at a loan found, the
 * record of an expression, or that record's first element.  It is known as long
 * as its register is not taken. */
static bool tells_of(const Path *p, uint8_t v, Set kept) {
    const Value *x = &p->values[v];
    if (x->kind == VALUE_RECORD)
        return x->a && (kept >> x->a & 1) && p->values[x->a].record == v;
    if (x->owner && (kept >> x->owner & 1) && first_element(p, x->owner) == v)
        return x->reg || x->kind == VALUE_LITERAL;
    return x->loan && (kept >> x->loan & 1) && seen(p, x->loan) == v;
}

/* What nothing reads any more is forgotten, but not what is known of the rest. */
static void sweep(Walk *w, Path *p) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < p->held_len; i++)
        if (p->held[i].fresh || is_live(p->live, w->g->width, p->held[i].reg))
            p->held[n++] = p->held[i];
    p->held_len = n;
    Set need = needed(p, w->g->width, 0u), rest = 0;
    for (uint32_t v = 1u; v < PPN_VALUES; v++)
        if (p->values[v].kind != VALUE_FREE && !(need >> v & 1))
            rest |= ONE(v);
    p->used = 0u;
    for (Set before = 0; before != need;) {
        uint32_t v;
        before = need;
        EACH(v, rest)
            if (tells_of(p, (uint8_t)v, need))
                need |= ONE(v);
        rest &= ~need;
    }
    for (uint32_t v = 1u; v < PPN_VALUES; v++)
        if (need >> v & 1)
            p->used += p->values[v].kind != VALUE_FREE;
        else
            p->values[v].kind = VALUE_FREE;
}

/* ---- registers ----------------------------------------------------------- */

static uint16_t registers_of(const Path *p, Set set) {
    uint16_t taken = 0u;
    uint32_t v;
    EACH(v, set)
        if (p->values[v].kind != VALUE_FREE && p->values[v].reg)
            taken |= (uint16_t)(1u << p->values[v].reg);
    return taken;
}

/* A register that nothing needed stands in, or 0. */
static uint8_t free_register(Walk *w, Path *p) {
    Set need = needed(p, w->g->width, 0u);
    uint16_t open = w->pool & (uint16_t)~(registers_of(p, need) | p->locked | p->fixed);
    uint16_t idle = registers_of(p, ~need & ~(Set)1);
    uint16_t best = open & (uint16_t)~(idle | w->homes);
    if (!best)
        best = open & (uint16_t)~idle;
    if (!best)
        best = open;
    return best ? (uint8_t)__builtin_ctz(best) : 0u;
}

static void spill(Walk *w, Path *p, uint32_t v, uint8_t from) {
    Value *x = &p->values[v];
    x->region = PPN_REGION_STATE;
    x->base = 0u;
    x->at = PPN_STATE_SPILL + 8 * (int32_t)v;
    put(w, p, store(w->g->b, PPN_REGION_STATE, R_STATE, x->at, from));
}

/* The pointer to a record gives its register away: what is still needed of the
 * record goes to memory.  One to records under construction is formed again
 * when it is needed (area_register). */
static void evict_record(Walk *w, Path *p, uint32_t record) {
    Builder *b = w->g->b;
    Value *x = &p->values[record];
    const Set need = needed(p, w->g->width, 0u);
    const bool aside = p->locked >> PPN_FLAG & 1u;
    if (record != p->area) {
        uint32_t v;
        if (aside)
            put(w, p, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_ASIDE, PPN_FLAG));
        EACH(v, need) {
            Value *y = &p->values[v];
            if (y->kind != VALUE_WORD || y->reg || y->at < 0 || y->region != PPN_REGION_HEAP ||
                y->base != record)
                continue;
            put(w, p, load(b, PPN_REGION_HEAP, PPN_FLAG, x->reg, y->at));
            spill(w, p, v, PPN_FLAG);
        }
        if (aside)
            put(w, p, load(b, PPN_REGION_STATE, PPN_FLAG, R_STATE, PPN_STATE_ASIDE));
        x->kind = VALUE_FREE; /* a pattern that goes on in it asks for it anew */
    }
    x->reg = 0u;
}

/* The register of a needed value, which memory has from now on: rather of one
 * that memory has already, and rather not of one that is in use now. */
static uint8_t evict(Walk *w, Path *p) {
    Set need = needed(p, w->g->width, 0u);
    uint32_t v, best = 0u, cost = UINT32_MAX;
    EACH(v, need) {
        const Value *x = &p->values[v];
        uint16_t bit = (uint16_t)(1u << x->reg);
        if (!x->reg || !(w->pool & bit) || ((p->locked | p->fixed) & bit))
            continue;
        uint32_t c = x->kind == VALUE_RECORD ? 4u
            : (x->kind == VALUE_LITERAL || x->at >= 0 ? 0u : 2u) + (p->pinned >> v & 1 ? 1u : 0u);
        if (c < cost) {
            cost = c;
            best = v;
        }
    }
    if (!best) {
        w->g->b->failed = true;
        return R2;
    }
    Value *x = &p->values[best];
    uint8_t reg = x->reg;
    if (x->kind == VALUE_RECORD)
        evict_record(w, p, best);
    else if (x->kind != VALUE_LITERAL && x->at < 0)
        spill(w, p, best, reg);
    x->reg = 0u;
    return reg;
}

/* Nothing that is needed, but for value `but`, stands in r any more.  What r
 * has is still there. */
static void claim(Walk *w, Path *p, uint8_t r, uint8_t but) {
    Set need = needed(p, w->g->width, but);
    for (uint32_t v = 1u; v < PPN_VALUES; v++) {
        Value *x = &p->values[v];
        if (x->kind == VALUE_FREE || x->reg != r || v == but)
            continue;
        if (!(need >> v & 1)) {
            x->reg = 0u;
            if (x->kind == VALUE_RECORD || (x->kind == VALUE_WORD && x->at < 0))
                x->kind = VALUE_FREE;
            continue;
        }
        if (x->kind == VALUE_LITERAL || (x->kind == VALUE_WORD && x->at >= 0)) {
            x->reg = 0u;
            continue;
        }
        uint16_t locked = p->locked;
        p->locked |= (uint16_t)(1u << r);
        uint8_t other = free_register(w, p);
        p->locked = locked;
        if (!other && x->kind == VALUE_RECORD) {
            evict_record(w, p, v);
        } else if (other) {
            claim(w, p, other, but);
            put(w, p, x->kind == VALUE_RECORD
                ? tisa_stmt_instr(w->g->b, (TcIsaInstr){
                      .op = TISA_OP_MOV, .ty = TISA_TYPE_PTR, .dst = other, .src1 = r})
                : mov(w->g->b, other, r));
            x->reg = other;
        } else {
            spill(w, p, v, r);
            x->reg = 0u;
        }
    }
}

/* A register for a new word, locked. */
static uint8_t take(Walk *w, Path *p) {
    uint8_t r = free_register(w, p);
    if (!r)
        r = evict(w, p);
    claim(w, p, r, 0u);
    p->locked |= (uint16_t)(1u << r);
    return r;
}

/* ---- computing ----------------------------------------------------------- */

static bool commutes(uint8_t op) {
    return op == PPN_ADD || op == PPN_MUL || op == PPN_EQ || op == DUE_AND || op == DUE_OR ||
        op == DUE_XOR;
}

static uint8_t mirrored(uint8_t op) {
    switch (op) {
    case PPN_LT: return PPN_GT;
    case PPN_GT: return PPN_LT;
    case PPN_LE: return PPN_GE;
    case PPN_GE: return PPN_LE;
    default: return op;
    }
}

/* r := x op y, or x op the constant k. */
static const TcIsaStmt *operation(Builder *b, uint8_t op, uint8_t r, uint8_t x, uint8_t y,
                                  bool constant, uint64_t k) {
    TcIsaCmpCond cond = TISA_CMP_EQ;
    switch (op) {
    case PPN_ADD:
    case PPN_SUB:
    case PPN_MUL:
    case PPN_REM:
    case PPN_QUOT:
    case DUE_OFFSET:
    case DUE_AND:
    case DUE_OR:
    case DUE_XOR: {
        TcIsaBinOp kind = op == PPN_ADD ? TISA_BIN_SADD_CHK : op == PPN_SUB ? TISA_BIN_SSUB_CHK
            : op == PPN_MUL ? TISA_BIN_SMUL_CHK : op == PPN_REM ? TISA_BIN_SREM
            : op == PPN_QUOT ? TISA_BIN_SDIV
            : op == DUE_AND ? TISA_BIN_AND : op == DUE_OR ? TISA_BIN_OR
            : op == DUE_XOR ? TISA_BIN_XOR : TISA_BIN_ADD;
        return constant ? bin_imm(b, kind, TISA_TYPE_U64, r, x, k)
                        : bin(b, kind, TISA_TYPE_U64, r, x, y);
    }
    case DUE_UNTAG:
        return shrs(b, r, x, 1u);
    case DUE_UNTAG_BOOL:
        return shru(b, r, x, 3u);
    case DUE_TAG_BOOL:
        return seq(b, shl(b, r, x, 3u),
                   bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, r, r, PPN_WORD_BOOL));
    case PPN_EQ: cond = TISA_CMP_EQ; break;
    case PPN_LT: cond = TISA_CMP_SLT; break;
    case PPN_LE: cond = TISA_CMP_SLE; break;
    case PPN_GT:
    case PPN_GE:
        if (!constant)
            return cmp(b, op == PPN_GT ? TISA_CMP_SLT : TISA_CMP_SLE, r, y, x);
        /* fall through */
    default:
        b->failed = true;
        return NULL;
    }
    return constant ? cmp_imm(b, cond, r, x, k) : cmp(b, cond, r, x, y);
}

static uint8_t compute(Walk *w, Path *p, uint8_t v, uint8_t r);

/* The register that has v's word, locked. */
static uint8_t in_register(Walk *w, Path *p, uint8_t v) {
    uint8_t r = p->values[v].reg ? p->values[v].reg : compute(w, p, v, 0u);
    p->locked |= (uint16_t)(1u << r);
    return r;
}

/* The registers that have the words of a and b, locked.  While b is computed
 * a can give way, so that deep computations need no more registers. */
static void in_registers(Walk *w, Path *p, uint8_t a, uint8_t b, uint8_t *ra, uint8_t *rb) {
    const uint16_t locked = p->locked;
    (void)in_register(w, p, a);
    p->locked = locked;
    *rb = in_register(w, p, b);
    *ra = in_register(w, p, a);
}

/* v's word comes to register r, or for r 0 to one that is found: the one of an
 * operand that nothing else reads, if there is one. */
static uint8_t compute(Walk *w, Path *p, uint8_t v, uint8_t r) {
    Builder *b = w->g->b;
    Value *x = &p->values[v];
    const Set pinned = p->pinned;
    const uint16_t locked = p->locked;
    p->pinned |= ONE(v);
    p->locked |= (uint16_t)(1u << r);
    switch (x->kind) {
    case VALUE_LITERAL:
        r = r ? r : take(w, p);
        claim(w, p, r, v);
        put(w, p, x->reg && x->reg != r ? mov(b, r, x->reg) : imm(b, r, x->word));
        break;
    case VALUE_WORD: {
        r = r ? r : take(w, p);
        const TcIsaStmt *fetch;
        if (!x->reg && x->at < 0)
            b->failed = true; /* its word is nowhere: never compile that */
        if (x->reg)
            fetch = x->reg == r ? NULL : mov(b, r, x->reg);
        else if (x->region == PPN_REGION_STATE)
            fetch = load(b, PPN_REGION_STATE, r, R_STATE, x->at);
        else if (x->region == PPN_REGION_HEAP) {
            uint8_t from = p->values[x->base].reg;
            fetch = load(b, PPN_REGION_HEAP, r, from, x->at);
            p->locked |= (uint16_t)(1u << from);
        } else
            fetch = load(b, PPN_REGION_FRAMES, r, R4, x->at);
        if (x->region == PPN_REGION_HEAP)
            x->at = -1; /* its record need not stay for it */
        claim(w, p, r, v);
        put(w, p, fetch);
        break;
    }
    case VALUE_DUE: {
        if (p->values[x->a].kind == VALUE_LITERAL && p->values[x->b].kind != VALUE_LITERAL &&
            (commutes(x->op) || mirrored(x->op) != x->op)) {
            uint8_t a = x->a;
            x->a = x->b;
            x->b = a;
            x->op = mirrored(x->op);
        }
        uint8_t first = x->a, second = x->b;
        bool constant = second && p->values[second].kind == VALUE_LITERAL &&
            x->op != PPN_GT && x->op != PPN_GE;
        /* An operand that has no register yet can have the result's. */
        if (r && !p->values[first].reg && !(needed(p, w->g->width, v) >> first & 1) &&
            !(registers_of(p, needed(p, w->g->width, 0u)) >> r & 1))
            compute(w, p, first, r);
        uint8_t ra, rb = 0u;
        if (second && !constant)
            in_registers(w, p, first, second, &ra, &rb);
        else
            ra = in_register(w, p, first);
        Set later = needed(p, w->g->width, v);
        uint16_t open = w->pool & (uint16_t)~p->fixed;
        if (!r)
            r = !(later >> first & 1) && open >> ra & 1u ? ra
                : rb && commutes(x->op) && !(later >> second & 1) && open >> rb & 1u ? rb
                : free_register(w, p);
        if (!r)
            r = open >> ra & 1u ? ra : rb && open >> rb & 1u ? rb : take(w, p);
        claim(w, p, r, v);
        put(w, p, operation(b, x->op, r, ra, rb, constant, p->values[second].word));
        x->kind = VALUE_WORD;
        x->a = x->b = 0u;
        x->at = -1;
        break;
    }
    default:
        b->failed = true;
        break;
    }
    x->reg = r;
    p->pinned = pinned;
    p->locked = locked;
    return r;
}

static Path *copy_of(Walk *w, const Path *p) {
    Path *q = malloc(sizeof(*q));
    if (!q) {
        w->g->b->failed = true;
        return NULL;
    }
    *q = *p;
    q->code = NULL;
    return q;
}

static void ask(Walk *w, Path *p, uint32_t c);

/* What becomes of the path where the code cannot go on with its operands: the host
 * computes w->hosted, or the run declines. */
static const TcIsaStmt *refused(Walk *w, const Path *p) {
    if (w->hosted == PPN_NO_TARGET)
        return decline(w->g);
    Path *q = copy_of(w, p);
    if (!q)
        return NULL;
    const uint32_t c = w->hosted;
    w->hosted = PPN_NO_TARGET;
    q->locked = 0u;
    ask(w, q, c);
    w->hosted = c;
    const TcIsaStmt *s = q->code;
    free(q);
    return s;
}

/* The path goes no further. */
static uint8_t give_up(Walk *w, Path *p) {
    put(w, p, refused(w, p));
    return 0u;
}

/* The value a op b, which is computed where it is read: two constants now.
 * 0 if the path has declined. */
static uint8_t due(Walk *w, Path *p, uint8_t op, uint8_t a, uint8_t b2, PpnType type,
                   uint8_t kinds) {
    const Value *x = &p->values[a], *y = &p->values[b2];
    if (x->kind == VALUE_LITERAL && y->kind == VALUE_LITERAL) {
        int64_t i = (int64_t)x->word, j = (int64_t)y->word, sum = 0;
        PpnComparison test = ppn_comparison(op, true);
        if (test.order != PPN_ORDER_INVALID)
            return literal(w, p, type, ppn_compare_integers(test, i, j));
        if (op == PPN_ADD ? __builtin_add_overflow(i, j, &sum)
            : op == PPN_SUB ? __builtin_sub_overflow(i, j, &sum)
            : op == PPN_MUL ? __builtin_mul_overflow(i, j, &sum) : false)
            return give_up(w, p);
        if (op == PPN_REM)
            sum = j == -1 ? 0 : i % j;
        if (op == PPN_QUOT)
            sum = i / j;
        if (op == PPN_ADD || op == PPN_SUB || op == PPN_MUL || op == PPN_REM || op == PPN_QUOT)
            return literal(w, p, type, (uint64_t)sum);
        if (op == DUE_AND || op == DUE_OR || op == DUE_XOR)
            return literal(w, p, type, op == DUE_AND ? x->word & y->word
                                       : op == DUE_OR ? x->word | y->word : x->word ^ y->word);
    }
    return new_value(w, p, (Value){.kind = VALUE_DUE, .type = (uint8_t)type, .kinds = kinds,
                                   .op = op, .a = a, .b = b2, .at = -1});
}

/* PPN_FLAG := bits that are 0 exactly if the term word in r is of the one kind. */
static const TcIsaStmt *tag_bits(Builder *b, uint8_t r, uint8_t kind) {
    if (kind == PPN_KIND_INT)
        return bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, PPN_FLAG, r, 1u);
    uint64_t tag = kind == PPN_KIND_SYMBOL ? PPN_WORD_SYMBOL
        : kind == PPN_KIND_EXPRESSION ? PPN_WORD_EXPRESSION
        : kind == PPN_KIND_BOOL ? PPN_WORD_BOOL : PPN_WORD_LOAN;
    return seq(b, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, PPN_FLAG, r, tag),
               bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, PPN_FLAG, PPN_FLAG, 7u));
}

/* v, a term word, is of the one kind PPN_KIND_INT or PPN_KIND_BOOL, or the
 * path declines: then false. */
static bool of_kind(Walk *w, Path *p, uint8_t v, uint8_t kind) {
    Builder *b = w->g->b;
    Value *x = &p->values[v];
    if (!(x->kinds & kind)) {
        give_up(w, p);
        return false;
    }
    if (x->kinds == kind)
        return true;
    const uint16_t locked = p->locked;
    uint8_t r = in_register(w, p, v);
    p->locked = locked;
    put(w, p, tag_bits(b, r, kind));
    put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, 0u));
    put(w, p, when(b, PPN_FLAG, refused(w, p), NULL));
    x->kinds = kind;
    return true;
}

/* The term word of integer v, where it is known without a computation. */
static uint8_t tagged_already(Walk *w, Path *p, uint8_t v) {
    const Value *x = &p->values[v];
    uint64_t word;
    if (x->kind == VALUE_DUE && x->op == DUE_UNTAG)
        return x->a;
    return x->kind == VALUE_LITERAL && ppn_word_from_int((int64_t)x->word, &word)
        ? literal(w, p, PPN_TYPE_TERM, word) : 0u;
}

/* v as a value of type `want`; one that has none makes the path decline, and
 * the result is 0.  Integers and truth values meet only in terms.  An integer's
 * term word is its double, which overflows exactly where it is no term word; so
 * a sum of doubles, or a product with one double, is the term word at once. */
static uint8_t as_type(Walk *w, Path *p, uint8_t v, PpnType want) {
    if (!v)
        return 0u;
    const Value x = p->values[v];
    uint64_t word;
    if (x.type == want)
        return v;
    if (want == PPN_TYPE_TERM && x.type == PPN_TYPE_INT) {
        if (x.kind == VALUE_LITERAL)
            return ppn_word_from_int((int64_t)x.word, &word)
                ? literal(w, p, PPN_TYPE_TERM, word) : give_up(w, p);
        if (x.kind == VALUE_DUE && x.op == DUE_UNTAG)
            return x.a;
        if (x.kind == VALUE_DUE && (x.op == PPN_ADD || x.op == PPN_SUB)) {
            uint8_t a = tagged_already(w, p, x.a), b2 = a ? tagged_already(w, p, x.b) : 0u;
            if (b2)
                return due(w, p, x.op, a, b2, PPN_TYPE_TERM, PPN_KIND_INT);
        }
        if (x.kind == VALUE_DUE && x.op == PPN_MUL) {
            uint8_t a = tagged_already(w, p, x.a), b2 = a ? x.b : tagged_already(w, p, x.b);
            if (b2)
                return due(w, p, x.op, a ? a : x.a, b2, PPN_TYPE_TERM, PPN_KIND_INT);
        }
        return due(w, p, PPN_ADD, v, v, PPN_TYPE_TERM, PPN_KIND_INT);
    }
    if (want == PPN_TYPE_TERM && x.type == PPN_TYPE_BOOL) {
        if (x.kind == VALUE_LITERAL)
            return literal(w, p, PPN_TYPE_TERM, ppn_word_from_bool(x.word != 0u));
        if (x.kind == VALUE_DUE && x.op == DUE_UNTAG_BOOL)
            return x.a;
        return due(w, p, DUE_TAG_BOOL, v, 0u, PPN_TYPE_TERM, PPN_KIND_BOOL);
    }
    if (x.type != PPN_TYPE_TERM || (want != PPN_TYPE_INT && want != PPN_TYPE_BOOL)) {
        w->g->b->failed = true;
        return 0u;
    }
    bool integer = want == PPN_TYPE_INT;
    if (integer && x.kind == VALUE_DUE && x.op == PPN_ADD && x.a == x.b &&
        p->values[x.a].type == PPN_TYPE_INT)
        return x.a;
    if (!of_kind(w, p, v, integer ? PPN_KIND_INT : PPN_KIND_BOOL))
        return 0u;
    if (x.kind == VALUE_LITERAL)
        return literal(w, p, want, integer ? (uint64_t)ppn_word_int(x.word) : ppn_word_bool(x.word));
    return due(w, p, integer ? DUE_UNTAG : DUE_UNTAG_BOOL, v, 0u, want, 0u);
}

/* ---- a way that parts ---------------------------------------------------- */

/* What a path becomes behind a condition: it goes on itself where the
 * condition holds, and `other` where not.  Without `other` the condition is
 * known, and `holds` says which way the path goes. */
typedef struct {
    const TcIsaStmt *before;
    Path *other;
    bool holds;
    bool opposite;   /* PPN_FLAG has the opposite of the condition */
} Fork;

static Fork part(Walk *w, Path *p, bool opposite) {
    Fork f = {.before = p->code, .other = copy_of(w, p), .holds = true, .opposite = opposite};
    if (f.other)
        p->code = NULL;
    return f;
}

/* Both ways have been lowered to their ends. */
static void meet(Walk *w, Path *p, Fork *f) {
    if (!f->other)
        return;
    const TcIsaStmt *yes = p->code, *no = f->other->code;
    free(f->other);
    p->code = seq(w->g->b, f->before,
                  when(w->g->b, PPN_FLAG, f->opposite ? no : yes, f->opposite ? yes : no));
}

/* PPN_FLAG := the truth value c, or its opposite: then the result is true. */
static bool test(Walk *w, Path *p, uint8_t c) {
    Builder *b = w->g->b;
    const uint16_t locked = p->locked;
    Value *x = &p->values[c];
    bool opposite = false;
    if (x->kind == VALUE_DUE && ppn_comparison(x->op, true).order != PPN_ORDER_INVALID) {
        if (p->values[x->a].kind == VALUE_LITERAL) {
            uint8_t a = x->a;
            x->a = x->b;
            x->b = a;
            x->op = mirrored(x->op);
        }
        uint8_t op = x->op, ra, rb;
        if (p->values[x->b].kind == VALUE_LITERAL) {
            opposite = op == PPN_GT || op == PPN_GE;
            op = op == PPN_GT ? PPN_LE : op == PPN_GE ? PPN_LT : op;
            ra = in_register(w, p, x->a);
            put(w, p, operation(b, op, PPN_FLAG, ra, 0u, true, p->values[x->b].word));
        } else {
            in_registers(w, p, x->a, x->b, &ra, &rb);
            put(w, p, operation(b, op, PPN_FLAG, ra, rb, false, 0u));
        }
    } else {
        put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, in_register(w, p, c), 0u));
    }
    p->locked = locked;
    return opposite;
}

/* The truth value c is known from here on, and what equals a constant. */
static void learn(Path *p, uint8_t c, bool holds) {
    Value *x = &p->values[c];
    if (holds && x->kind == VALUE_DUE && x->op == PPN_EQ &&
        p->values[x->b].kind == VALUE_LITERAL && p->values[x->a].kind == VALUE_WORD) {
        Value *y = &p->values[x->a];
        y->kind = VALUE_LITERAL;
        y->word = p->values[x->b].word;
        y->kinds = p->values[x->b].kinds;
        y->at = -1;
    }
    *x = (Value){.kind = VALUE_LITERAL, .type = PPN_TYPE_BOOL, .at = -1, .word = holds};
}

/* The path parts by the truth value c. */
static Fork split(Walk *w, Path *p, uint8_t c) {
    if (p->values[c].kind == VALUE_LITERAL)
        return (Fork){.holds = p->values[c].word != 0u};
    Fork f = part(w, p, test(w, p, c));
    if (f.other) {
        learn(f.other, c, false);
        learn(p, c, true);
    }
    return f;
}

/* The path parts by whether the term word v is of `kind`. */
static Fork split_kind(Walk *w, Path *p, uint8_t v, uint8_t kind) {
    Builder *b = w->g->b;
    if (!(p->values[v].kinds & (uint8_t)~kind) || !(p->values[v].kinds & kind))
        return (Fork){.holds = (p->values[v].kinds & kind) != 0u};
    const uint16_t locked = p->locked;
    uint8_t r = in_register(w, p, v);
    p->locked = locked;
    put(w, p, tag_bits(b, r, kind));
    put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u));
    Fork f = part(w, p, false);
    if (f.other) {
        p->values[v].kinds = kind;
        f.other->values[v].kinds &= (uint8_t)~kind;
    }
    return f;
}

/* ---- where a path leaves ------------------------------------------------- */

/* The register that points to the activation's frame, locked. */
static uint8_t frame(Walk *w, Path *p) {
    Builder *b = w->g->b;
    int32_t s = (int32_t)w->g->frame_bytes;
    if (w->loop == PPN_NO_HEAD) {
        if (!p->framed)
            put(w, p, frame_pointer(w->g));
        p->framed = true;
        return R4;
    }
    uint8_t r = take(w, p);
    put(w, p, load(b, PPN_REGION_STATE, r, R_STATE, PPN_STATE_FRAME));
    put(w, p, addr(b, PPN_REGION_FRAMES, r, R_FRAMES, r, s));
    put(w, p, addr(b, PPN_REGION_FRAMES, r, r, 0xFFu, -s));
    return r;
}

static uint8_t held_value(const Path *p, uint32_t reg) {
    for (uint32_t i = p->held_len; i-- > 0u;)
        if (p->held[i].reg == reg)
            return p->held[i].value;
    return 0u;
}

/* A register, or the word of a region at `at` from register `base`, that is
 * to get a value. */
typedef struct {
    uint8_t reg, region, base, value;
    bool done;
    int32_t at;
} Target;

static bool is_there(const Path *p, const Target *t) {
    const Value *x = &p->values[t->value];
    return t->reg ? x->kind != VALUE_DUE && x->reg == t->reg
                  : x->kind == VALUE_WORD && x->at == t->at && x->region == t->region;
}

/* Whether some value of the set is only where t goes. */
static bool stands_in(const Path *p, Set set, const Target *t) {
    uint32_t v;
    EACH(v, set) {
        const Value *x = &p->values[v];
        if (t->reg ? x->reg == t->reg && (x->kind == VALUE_RECORD ||
                                          (x->kind == VALUE_WORD && x->at < 0))
                   : x->kind == VALUE_WORD && !x->reg && x->at == t->at && x->region == t->region)
            return true;
    }
    return false;
}

/* The values of the targets that are not done, but for the i-th. */
static Set waiting(const Target *t, uint32_t n, uint32_t i) {
    Set set = 0;
    for (uint32_t j = 0u; j < n; j++)
        if (j != i && !t[j].done)
            set |= ONE(t[j].value);
    return set;
}

static void fill(Walk *w, Path *p, const Target *t) {
    Value *x = &p->values[t->value];
    if (t->reg) {
        compute(w, p, t->value, t->reg);
        return;
    }
    const uint16_t locked = p->locked;
    bool shared = needed(p, w->g->width, 0u) >> t->value & 1;
    bool constant = x->kind == VALUE_LITERAL;
    uint8_t r = constant ? 0u : x->reg ? x->reg : shared
        ? in_register(w, p, t->value) : compute(w, p, t->value, PPN_FLAG);
    /* What has given way for that may stand only in t's place now. */
    p->locked |= (uint16_t)(1u << r);
    uint32_t v;
    EACH(v, needed(p, w->g->width, 0u))
        if (stands_in(p, ONE(v), t))
            compute(w, p, (uint8_t)v, 0u);
    put(w, p, constant ? store_imm(w->g->b, t->region, t->base, t->at, x->word)
                       : store(w->g->b, t->region, t->base, t->at, r));
    for (v = 1u; v < PPN_VALUES; v++) {
        Value *y = &p->values[v];
        if (y->kind == VALUE_WORD && y->at == t->at && y->region == t->region)
            y->at = -1;
    }
    if (r == PPN_FLAG) {
        x->reg = 0u;
        if (!shared)
            x->kind = VALUE_FREE;
    }
    p->locked = locked;
}

/* Each of the targets that are left stands where the value of another one, or
 * one of `keep`, is still read.  One value gets a second place, or comes to a
 * register. */
static void make_way(Walk *w, Path *p, Target *t, uint32_t n, Set keep) {
    Builder *b = w->g->b;
    const uint16_t locked = p->locked;
    p->pinned = waiting(t, n, n) | keep;
    for (uint32_t i = 0u; i < n; i++) {
        const Value x = p->values[t[i].value];
        if (t[i].done || x.kind != VALUE_WORD)
            continue;
        for (uint32_t j = 0u; j < n; j++) {
            if (t[j].done || j == i || !stands_in(p, ONE(t[i].value), &t[j]))
                continue;
            uint8_t r = take(w, p);
            const Value *now = &p->values[t[i].value];
            put(w, p, now->reg ? mov(b, r, now->reg)
                : load(b, now->region, r, now->region == PPN_REGION_STATE ? R_STATE : R4, now->at));
            t[i].value = new_value(w, p, (Value){.kind = VALUE_WORD, .type = x.type,
                                                 .kinds = x.kinds, .reg = r, .at = -1});
            p->locked = locked;
            return;
        }
    }
    for (uint32_t i = 0u; i < n; i++) {
        const Value *x = &p->values[t[i].value];
        if (!t[i].done && !x->reg && x->kind != VALUE_LITERAL) {
            compute(w, p, t[i].value, 0u);
            return;
        }
    }
    uint32_t v;
    EACH(v, needed(p, w->g->width, 0u))
        for (uint32_t j = 0u; j < n; j++) {
            if (t[j].done || !stands_in(p, ONE(v), &t[j]))
                continue;
            if (t[j].reg)
                claim(w, p, t[j].reg, 0u);
            else
                compute(w, p, (uint8_t)v, 0u);
            return;
        }
    b->failed = true;
}

/* All targets get their values as if at once: no place is written while a
 * value that is still read stands only there.  It is a call's binding of its
 * arguments (SelfTailBackEdge.parallel_move_binds_like_call).  Beside them
 * only the values of `keep` are read any more. */
static void settle(Walk *w, Path *p, Target *t, uint32_t n, Set keep) {
    p->held_len = p->bound_len = 0u;
    p->live = NULL;
    p->keeps = p->choosing = false;
    uint32_t left = n;
    for (uint32_t round = 0u; left > 0u && !w->g->b->failed; round++) {
        bool moved = false;
        for (uint32_t i = 0u; i < n; i++) {
            if (t[i].done)
                continue;
            p->pinned = waiting(t, n, i) | keep;
            if (!is_there(p, &t[i])) {
                if (stands_in(p, needed(p, w->g->width, 0u), &t[i]))
                    continue;
                fill(w, p, &t[i]);
            }
            p->fixed |= t[i].reg ? (uint16_t)(1u << t[i].reg) : 0u;
            t[i].done = true;
            moved = true;
            left--;
        }
        if (!moved)
            make_way(w, p, t, n, keep);
        if (round > 4u * n + 4u)
            w->g->b->failed = true;
    }
    p->pinned = keep;
}

/* The word of the state for argument i of a call. */
static int32_t arg_at(uint32_t i) {
    return (int32_t)(PPN_STATE_ARGS + 8u * i);
}

/* Where argument i of a call is when its arm begins; where the run rests, in
 * the state. */
static Target arg_target(uint32_t i, uint8_t v, bool rests) {
    return (Target){.reg = i < PPN_REGISTER_ARGUMENTS && !rests ? argument_register[i] : 0u,
                    .region = PPN_REGION_STATE, .base = R_STATE, .at = arg_at(i), .value = v};
}

/* The arguments of a call as targets; how many. */
static uint32_t arg_targets(const uint8_t *args, Target *t, bool rests) {
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < PPN_MAX_ARITY; i++)
        if (args[i])
            t[n++] = arg_target(i, args[i], rests);
    return n;
}

/* Back to the host with `code`; the arm then begins again. */
static const TcIsaStmt *again(Walk *w, const Path *p, uint64_t code) {
    Builder *b = w->g->b;
    Path *q = copy_of(w, p);
    Target t[PPN_GIVEN];
    uint32_t n = arg_targets(p->given, t, true);
    if (p->given[PPN_MAX_ARITY])
        t[n++] = (Target){.region = PPN_REGION_STATE, .base = R_STATE, .at = PPN_STATE_VALUE,
                          .value = p->given[PPN_MAX_ARITY]};
    if (!q || p->sealed || (n > 0u && !p->keeps)) {
        b->failed = true;
        free(q);
        return NULL;
    }
    q->locked = 0u;
    q->area = q->top = 0u;
    settle(w, q, t, n, 0);
    if (w->loop == PPN_NO_HEAD)
        put(w, q, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME));
    put(w, q, store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PC, w->start));
    put(w, q, leave(b, code));
    const TcIsaStmt *s = q->code;
    free(q);
    return s;
}

static uint32_t slack_bytes(const Gen *g) {
    return 8u * (g->longest + 1u);
}

/* Room in the heap for all that the path builds from code c on, and a pointer
 * to it.  Behind the last record there is always room for the longest pattern
 * (record_of).  Without room the host makes some, and the arm begins again. */
static void reserve(Walk *w, Path *p, uint32_t c) {
    Builder *b = w->g->b;
    int32_t bytes = (int32_t)w->g->ahead[c].bytes;
    if (p->area || bytes == 0)
        return;
    const uint16_t locked = p->locked;
    uint8_t top = word_at(w, p, PPN_TYPE_INT, PPN_REGION_STATE, PPN_STATE_HEAP_TOP);
    uint8_t from = in_register(w, p, top), at = take(w, p);
    put(w, p, bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, at, from,
                      (uint64_t)bytes + slack_bytes(w->g)));
    put(w, p, length(b, PPN_FLAG, PPN_REGION_HEAP));
    put(w, p, cmp(b, TISA_CMP_ULT, PPN_FLAG, PPN_FLAG, at));
    put(w, p, when(b, PPN_FLAG,
                   seq(b, store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_SCRATCH,
                                    (uint64_t)bytes + slack_bytes(w->g)),
                       again(w, p, PPN_CODE_HEAP)), NULL));
    put(w, p, base(b, at, PPN_REGION_HEAP));
    put(w, p, addr(b, PPN_REGION_HEAP, at, at, from, bytes));
    put(w, p, addr(b, PPN_REGION_HEAP, at, at, 0xFFu, -bytes));
    p->area = new_value(w, p, (Value){.kind = VALUE_RECORD, .reg = at, .at = -1});
    p->top = top;
    p->built = 0u;
    p->room = bytes;
    p->locked = locked;
}

/* The register that points to the records under construction, locked. */
static uint8_t area_register(Walk *w, Path *p) {
    Builder *b = w->g->b;
    uint8_t at = p->values[p->area].reg;
    if (!at) {
        const uint16_t locked = p->locked;
        uint8_t from = in_register(w, p, p->top);
        at = take(w, p);
        put(w, p, base(b, at, PPN_REGION_HEAP));
        put(w, p, addr(b, PPN_REGION_HEAP, at, at, from, p->room));
        put(w, p, addr(b, PPN_REGION_HEAP, at, at, 0xFFu, -p->room));
        p->values[p->area].reg = at;
        p->locked = locked;
    }
    p->locked |= (uint16_t)(1u << at);
    return at;
}

/* The heap ends behind what the path has built. */
static void close_heap(Walk *w, Path *p) {
    if (!p->area)
        return;
    const uint16_t locked = p->locked;
    uint8_t from = in_register(w, p, p->top);
    put(w, p, bin_imm(w->g->b, TISA_BIN_ADD, TISA_TYPE_U64, PPN_FLAG, from, p->built));
    put(w, p, store(w->g->b, PPN_REGION_STATE, R_STATE, PPN_STATE_HEAP_TOP, PPN_FLAG));
    p->values[p->top].at = -1;
    p->area = p->top = 0u;
    p->locked = locked;
}

/* The dispatch goes on at the arm, in the frame that the path ran in. */
static void leave_for(Walk *w, Path *p, uint64_t arm) {
    Builder *b = w->g->b;
    if (w->loop != PPN_NO_HEAD)
        put(w, p, load(b, PPN_REGION_STATE, R_FRAME, R_STATE, PPN_STATE_FRAME));
    put(w, p, imm(b, R_PC, to_arm(w->g, arm)));
    if (w->loop != PPN_NO_HEAD)
        put(w, p, leave_loop(b));
}

/* The collector looks at each term register that counts as read behind the
 * path's end.  Where the body began in this arm one that no way has written is
 * not a term yet, so it becomes one, but for those where `last`, the call or the
 * question that the path ends with, has its answer: the frame is at `to`. */
static void clear_unwritten(Walk *w, Path *p, const uint64_t *live, uint8_t to,
                            const PpnCode *last) {
    if (p->called_len == 0u &&
        (w->start < w->g->v->code_len || w->start >= waiting_arm(w->g->v, 0u)))
        return;
    for (uint32_t i = 0u; i < w->g->im->live_words; i++)
        for (uint64_t set = live[i]; set; set &= set - 1u) {
            uint32_t reg = 64u * i + (uint32_t)__builtin_ctzll(set);
            if (operand_type(w->g->t, p->body, (PpnOperand){.reg = reg}) != PPN_TYPE_TERM ||
                (last && answers_in(w->g->v, last, reg)) || held_value(p, reg))
                continue;
            put(w, p, store_imm(w->g->b, PPN_REGION_FRAMES, to, reg_disp(reg), 0u));
        }
}

/* The registers of the body that a code reads are in the frame, and the arm
 * of that code goes on. */
static void go_to(Walk *w, Path *p, uint32_t c) {
    Target t[PPN_VALUES];
    uint32_t n = 0u;
    p->live = live_at(w->g, c);
    p->pinned = 0;
    p->keeps = p->choosing = false;
    p->bound_len = 0u;
    sweep(w, p);
    close_heap(w, p);
    const uint16_t locked = p->locked;
    bool reads = false;
    for (uint32_t i = 0u; i < w->g->im->live_words; i++)
        reads |= p->live[i] != 0u;
    uint8_t to = reads ? frame(w, p) : 0u;
    clear_unwritten(w, p, p->live, to, NULL);
    for (uint32_t i = 0u; i < p->held_len; i++)
        t[n++] = (Target){.region = PPN_REGION_FRAMES, .base = to, .at = reg_disp(p->held[i].reg),
                          .value = p->held[i].value};
    settle(w, p, t, n, 0);
    p->locked = locked;
    leave_for(w, p, c);
}

/* Decline unless x, a term word that is no integer, is a floating-point number.  Uses
 * `at` and flag. */
static const TcIsaStmt *floating_or_decline(Gen *g, uint8_t x, uint8_t at, uint8_t flag) {
    Builder *b = g->b;
    if (!g->v->floats)
        return decline(g);
    const TcIsaStmt *header =
        seq(b, base(b, at, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, at, at, flag, 0),
        seq(b, load(b, PPN_REGION_HEAP, at, at, 0),
        seq(b, cmp_imm(b, TISA_CMP_NE, flag, at, PPN_RECORD_FLOAT),
               when(b, flag, decline(g), NULL)))));
    return seq(b, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, at, x, PPN_WORD_EXPRESSION),
           seq(b, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, flag, at, 7u),
           seq(b, cmp_imm(b, TISA_CMP_NE, flag, flag, 0u),
           seq(b, when(b, flag, decline(g), NULL),
           seq(b, mov(b, flag, at), header)))));
}

/* Decline unless x, a value of type `have`, is of the class in register cls,
 * NUMBER or BOOL.  Uses flag and cls. */
static const TcIsaStmt *owed_class(Gen *g, uint8_t x, PpnType have, uint8_t cls, uint8_t flag) {
    Builder *b = g->b;
    if (have != PPN_TYPE_TERM)
        return seq(b, cmp_imm(b, TISA_CMP_NE, flag, cls,
                              have == PPN_TYPE_BOOL ? PPN_CLASS_BOOL : PPN_CLASS_NUMBER),
                   when(b, flag, decline(g), NULL));
    const TcIsaStmt *number =
        seq(b, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, flag, x, 1u),
        seq(b, cmp_imm(b, TISA_CMP_NE, flag, flag, 0u),
               when(b, flag, floating_or_decline(g, x, cls, flag), NULL)));
    const TcIsaStmt *truth =
        seq(b, bin_imm(b, TISA_BIN_XOR, TISA_TYPE_U64, flag, x, PPN_WORD_BOOL),
        seq(b, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, flag, flag, 7u),
        seq(b, cmp_imm(b, TISA_CMP_NE, flag, flag, 0u), when(b, flag, decline(g), NULL))));
    return seq(b, cmp_imm(b, TISA_CMP_EQ, flag, cls, PPN_CLASS_NUMBER),
               when(b, flag, number, truth));
}

/* v is the activation's answer: to the host at the root, else to the arm of
 * the caller that waits for it, in the callee's result type. */
static void answer(Walk *w, Path *p, uint8_t v) {
    Gen *g = w->g;
    Builder *b = g->b;
    PpnType have = p->values[v].type, want = body_result_type(g, p->body);
    p->live = NULL;
    p->keeps = p->choosing = false;
    p->bound_len = 0u;
    if (!g->owes && !(v = as_type(w, p, v, want)))
        return;
    p->pinned = ONE(v);
    sweep(w, p);
    close_heap(w, p);
    compute(w, p, v, R_ANSWER);
    p->locked = 1u << R_ANSWER;
    if (g->owes) {
        uint8_t from = frame(w, p);
        put(w, p, load(b, PPN_REGION_FRAMES, R3, from, PPN_FRAME_OWED));
        put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, R3, PPN_CLASS_ANY));
        put(w, p, when(b, PPN_FLAG, NULL, owed_class(g, R_ANSWER, have, R3, PPN_FLAG)));
        put(w, p, convert(g, R_ANSWER, have, want, PPN_FLAG));
    }
    if (w->loop != PPN_NO_HEAD)
        put(w, p, load(b, PPN_REGION_STATE, R_FRAME, R_STATE, PPN_STATE_FRAME));
    put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, R_FRAME, 0u));
    put(w, p, when(b, PPN_FLAG,
                   seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_VALUE, R_ANSWER),
                       leave(b, PPN_CODE_ANSWER)), NULL));
    put(w, p, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, R_FRAME, R_FRAME, g->frame_bytes));
    put(w, p, frame_pointer(g));
    put(w, p, load(b, PPN_REGION_FRAMES, R_PC, R4, PPN_FRAME_WAITS));
    if (w->loop != PPN_NO_HEAD)
        put(w, p, leave_loop(b));
}

/* The activation has no answer. */
static void no_answer(Walk *w, Path *p) {
    put(w, p, none(w->g));
    if (w->g->absent && w->loop != PPN_NO_HEAD)
        put(w, p, leave_loop(w->g->b));
}

/* ---- what a code computes ------------------------------------------------ */

static void hold(Walk *w, Path *p, uint32_t reg, uint8_t v, bool fresh) {
    for (uint32_t i = 0u; !fresh && i < p->held_len; i++)
        if (p->held[i].reg == reg) {
            p->held[i].value = v;
            return;
        }
    if (p->held_len == PPN_VALUES) {
        w->g->b->failed = true;
        return;
    }
    p->held[p->held_len++] = (Held){.reg = reg, .value = v, .fresh = fresh};
}

static PpnType register_type(const Walk *w, const Path *p, uint32_t reg) {
    return operand_type(w->g->t, p->body, (PpnOperand){.reg = reg});
}

/* A register that the path has not written is in the frame.  A loop has all
 * that it reads. */
static uint8_t value_of(Walk *w, Path *p, PpnOperand o) {
    if (o.literal)
        return literal(w, p, o.literal_type, (uint64_t)o.value);
    uint8_t v = held_value(p, o.reg);
    if (v) {
        p->pinned |= ONE(v);
        return v;
    }
    if (w->loop != PPN_NO_HEAD || o.reg >= w->g->width) {
        w->g->b->failed = true;
        return 0u;
    }
    (void)frame(w, p);
    v = word_at(w, p, register_type(w, p, o.reg), PPN_REGION_FRAMES, reg_disp(o.reg));
    hold(w, p, o.reg, v, false);
    return v;
}

/* r := the expression that it stands for, if it holds a loan.  Unless it is
 * open already, the host opens it, and the arm begins again.  Uses `at` and
 * PPN_FLAG. */
static const TcIsaStmt *revealed(Walk *w, const Path *p, uint8_t r, uint8_t at) {
    Builder *b = w->g->b;
    const TcIsaStmt *ask = seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_SCRATCH, r),
                               again(w, p, PPN_CODE_OPEN));
    const TcIsaStmt *read =
        seq(b, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, PPN_FLAG, r, PPN_WORD_LOAN),
        seq(b, base(b, at, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, at, at, PPN_FLAG, 0),
        seq(b, load(b, PPN_REGION_HEAP, at, at, 8),
        seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, at, 0u),
            when(b, PPN_FLAG, ask, mov(b, r, at)))))));
    return seq(b, tag_bits(b, r, PPN_KIND_LOAN),
           seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u),
               when(b, PPN_FLAG, read, NULL)));
}

/* What a look at v finds: the expression that it stands for if it is a loan.  The
 * host declines at a term that only it can judge, an unbound variable of Prolog.
 * V stays the loan that it is, so an answer gives back the very same term. */
static uint8_t shown(Walk *w, Path *p, uint8_t v) {
    if (p->values[v].type != PPN_TYPE_TERM || !(p->values[v].kinds & PPN_KIND_LOAN))
        return v;
    uint8_t known = seen(p, v);
    if (known != v) {
        p->pinned |= ONE(known);
        return known;
    }
    const uint16_t locked = p->locked;
    uint8_t r = in_register(w, p, v), to = take(w, p), at = take(w, p);
    put(w, p, mov(w->g->b, to, r));
    put(w, p, revealed(w, p, to, at));
    known = new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_TERM, .reg = to, .at = -1,
                                    .kinds = p->values[v].kinds & (uint8_t)~PPN_KIND_LOAN, .loan = v});
    p->values[v].shown = known;
    p->locked = locked;
    return known;
}

/* PPN_FLAG := whether the term word in r, an expression by its tag, is a floating-point
 * number.  Uses `at`. */
static const TcIsaStmt *is_floating(Builder *b, uint8_t r, uint8_t at) {
    return seq(b, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, PPN_FLAG, r, PPN_WORD_EXPRESSION),
           seq(b, base(b, at, PPN_REGION_HEAP),
           seq(b, addr(b, PPN_REGION_HEAP, at, at, PPN_FLAG, 0),
           seq(b, load(b, PPN_REGION_HEAP, at, at, 0),
                  cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, at, PPN_RECORD_FLOAT)))));
}

/* Of two distinct words, x and y, where a number can be floating: two expressions are
 * refused, and so is a floating number beside anything, whose value it can have. */
static const TcIsaStmt *refused_numbers(Walk *w, const Path *p, uint8_t rx, uint8_t ry, uint8_t at) {
    Builder *b = w->g->b;
    const TcIsaStmt *alone[2];
    for (uint32_t i = 0u; i < 2u; i++)
        alone[i] = seq(b, is_floating(b, i ? ry : rx, at), when(b, PPN_FLAG, refused(w, p), NULL));
    const TcIsaStmt *first =
        seq(b, tag_bits(b, ry, PPN_KIND_EXPRESSION),
        seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u),
               when(b, PPN_FLAG, refused(w, p), alone[0])));
    const TcIsaStmt *second =
        seq(b, tag_bits(b, ry, PPN_KIND_EXPRESSION),
        seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u), when(b, PPN_FLAG, alone[1], NULL)));
    return seq(b, tag_bits(b, rx, PPN_KIND_EXPRESSION),
           seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u),
                  when(b, PPN_FLAG, first, second)));
}

/* Whether the values x and y are the same term, a truth value; two distinct
 * expressions decline (their structures are not compared here). */
static uint8_t same(Walk *w, Path *p, uint8_t x, uint8_t y) {
    Builder *b = w->g->b;
    const uint8_t deep = PPN_KIND_EXPRESSION | PPN_KIND_LOAN;
    if (!x || !y)
        return 0u;
    PpnType as = p->values[x].type == p->values[y].type
        ? (PpnType)p->values[x].type : PPN_TYPE_TERM;
    if (!(x = as_type(w, p, x, as)) || !(y = as_type(w, p, y, as)))
        return 0u;
    uint8_t kx = p->values[x].kinds, ky = p->values[y].kinds;
    const bool lent = as == PPN_TYPE_TERM && ((kx | ky) & PPN_KIND_LOAN);
    /* The host compares two numbers by their values, a pattern does not. */
    const bool numbers = as == PPN_TYPE_TERM && w->hosted != PPN_NO_TARGET && w->g->v->floats &&
        ((kx & deep && ky & (deep | PPN_KIND_INT)) || (ky & deep && kx & PPN_KIND_INT));
    if (as != PPN_TYPE_TERM || (!lent && !numbers && (!(kx & deep) || !(ky & deep))))
        return as == PPN_TYPE_TERM && !(kx & ky) ? literal(w, p, PPN_TYPE_BOOL, 0u)
            : due(w, p, PPN_EQ, x, y, PPN_TYPE_BOOL, 0u);
    const uint16_t locked = p->locked;
    uint8_t rx, ry;
    in_registers(w, p, x, y, &rx, &ry);
    uint8_t equal = take(w, p), at = lent || numbers ? take(w, p) : 0u;
    /* what a look at them finds; they stay the loans that they are */
    uint8_t sx = kx & PPN_KIND_LOAN ? take(w, p) : rx, sy = ky & PPN_KIND_LOAN ? take(w, p) : ry;
    const TcIsaStmt *both = numbers ? refused_numbers(w, p, sx, sy, at) :
        seq(b, seq(b, tag_bits(b, sx, PPN_KIND_EXPRESSION),
                   cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u)),
            when(b, PPN_FLAG,
                 seq(b, seq(b, tag_bits(b, sy, PPN_KIND_EXPRESSION),
                            cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u)),
                     when(b, PPN_FLAG, refused(w, p), NULL)), NULL));
    if (lent) {
        /* a loan and what it stands for are the same term, too */
        const TcIsaStmt *look =
            seq(b, sx != rx ? seq(b, mov(b, sx, rx), revealed(w, p, sx, at)) : NULL,
                   sy != ry ? seq(b, mov(b, sy, ry), revealed(w, p, sy, at)) : NULL);
        both = seq(b, look,
               seq(b, cmp(b, TISA_CMP_EQ, equal, sx, sy), when(b, equal, NULL, both)));
    }
    put(w, p, cmp(b, TISA_CMP_EQ, equal, rx, ry));
    put(w, p, when(b, equal, NULL, both));
    p->locked = locked;
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_BOOL, .reg = equal,
                                   .at = -1});
}

/* Whether v is of one of `kinds`, a truth value. */
static uint8_t kind_in(Walk *w, Path *p, uint8_t v, uint8_t kinds) {
    Builder *b = w->g->b;
    PpnType type = p->values[v].type;
    if (type != PPN_TYPE_TERM)
        return literal(w, p, PPN_TYPE_BOOL,
                       (kinds & (type == PPN_TYPE_INT ? PPN_KIND_INT : PPN_KIND_BOOL)) != 0u);
    v = shown(w, p, v);
    uint8_t can = p->values[v].kinds;
    if (!(can & kinds) || !(can & (uint8_t)~kinds))
        return literal(w, p, PPN_TYPE_BOOL, (can & kinds) != 0u);
    const uint16_t locked = p->locked;
    uint8_t r = in_register(w, p, v), is = take(w, p);
    put(w, p, imm_bool(b, is, false));
    for (uint8_t kind = PPN_KIND_INT; kind <= PPN_KIND_BOOL; kind = (uint8_t)(kind << 1))
        if (can & kinds & kind) {
            put(w, p, tag_bits(b, r, kind));
            put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, 0u));
            put(w, p, bin(b, TISA_BIN_OR, TISA_TYPE_BOOL, is, is, PPN_FLAG));
        }
    p->locked = locked;
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_BOOL, .reg = is,
                                   .at = -1});
}

/* a REM d, with the sign of a, or a FMOD d, with the sign of d: the remainder,
 * and d more where it is not 0 and has the other sign.  A divisor of 0
 * declines. */
static uint8_t remainder_of(Walk *w, Path *p, uint8_t op, uint8_t a, uint8_t d) {
    Builder *b = w->g->b;
    const bool constant = p->values[d].kind == VALUE_LITERAL;
    const int64_t k = (int64_t)p->values[d].word;
    const uint16_t locked = p->locked;
    if (constant && k == 0)
        return give_up(w, p);
    if (constant && op == PPN_FMOD && k > 0 && (k & (k - 1)) == 0)
        return due(w, p, DUE_AND, a, literal(w, p, PPN_TYPE_INT, (uint64_t)k - 1u),
                   PPN_TYPE_INT, 0u);
    if (!constant) {
        put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, in_register(w, p, d), 0u));
        put(w, p, when(b, PPN_FLAG, refused(w, p), NULL));
        p->locked = locked;
    }
    uint8_t rest = due(w, p, PPN_REM, a, d, PPN_TYPE_INT, 0u);
    if (op == PPN_REM)
        return rest;
    if (a != d)
        p->pinned &= ~ONE(a);
    uint8_t r = in_register(w, p, rest), t = take(w, p);
    if (constant) {
        /* t := d where r has the other sign, else 0 */
        if (k > 0) {
            put(w, p, shrs(b, t, r, 63u));
        } else {
            put(w, p, imm(b, t, 0u));
            put(w, p, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, t, t, r));
            put(w, p, shrs(b, t, t, 63u));
        }
        put(w, p, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, t, t, (uint64_t)k));
        put(w, p, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, t, t, r));
    } else {
        uint8_t by = in_register(w, p, d), s = take(w, p); /* d is a word: it was compared with 0 */
        put(w, p, bin(b, TISA_BIN_XOR, TISA_TYPE_U64, s, r, by));
        put(w, p, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, t, r, by));
        put(w, p, cmp_imm(b, TISA_CMP_SLT, s, s, 0u));
        put(w, p, pick(b, t, s, t, r));
        put(w, p, cmp_imm(b, TISA_CMP_EQ, s, r, 0u));
        put(w, p, pick(b, t, s, r, t));
    }
    p->locked = locked;
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_INT, .reg = t, .at = -1});
}

/* a QUOT d, or a DIV d, which declines where d does not divide a.  A divisor of 0
 * declines, and so does a quotient that is no word. */
static uint8_t quotient_of(Walk *w, Path *p, uint8_t op, uint8_t a, uint8_t d) {
    Builder *b = w->g->b;
    const bool constant = p->values[d].kind == VALUE_LITERAL;
    const int64_t k = (int64_t)p->values[d].word;
    const uint16_t locked = p->locked;
    if (constant && k == 0)
        return give_up(w, p);
    if (constant && k == 1)
        return a;
    if (constant && k == -1)
        return due(w, p, PPN_SUB, literal(w, p, PPN_TYPE_INT, 0u), a, PPN_TYPE_INT, 0u);
    uint8_t q;
    if (constant) {
        q = due(w, p, PPN_QUOT, a, d, PPN_TYPE_INT, 0u);
    } else {
        /* a / -1 is 0 - a, which declines where that is no word */
        uint8_t ra, rd;
        in_registers(w, p, a, d, &ra, &rd);
        uint8_t r = take(w, p);
        put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, rd, 0u));
        put(w, p, when(b, PPN_FLAG, refused(w, p), NULL));
        put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, rd, (uint64_t)-1));
        put(w, p, when(b, PPN_FLAG,
                       seq(b, imm(b, r, 0u), bin(b, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, r, r, ra)),
                       bin(b, TISA_BIN_SDIV, TISA_TYPE_U64, r, ra, rd)));
        q = new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_INT, .reg = r, .at = -1});
        p->locked = locked;
    }
    if (op == PPN_QUOT)
        return q;
    if (p->values[q].kind == VALUE_LITERAL && p->values[a].kind == VALUE_LITERAL)
        return (int64_t)p->values[a].word % k == 0 ? q : give_up(w, p);
    /* the product of quotient and divisor is no longer than a, so it is a word */
    uint8_t ra, rq;
    in_registers(w, p, a, q, &ra, &rq);
    if (constant)
        put(w, p, bin_imm(b, TISA_BIN_MULLO, TISA_TYPE_U64, PPN_FLAG, rq, (uint64_t)k));
    else
        put(w, p, bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, PPN_FLAG, rq, in_register(w, p, d)));
    put(w, p, cmp(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, ra));
    put(w, p, when(b, PPN_FLAG, refused(w, p), NULL));
    p->locked = locked;
    return q;
}

/* The smaller or the larger of a and d. */
static uint8_t either_of(Walk *w, Path *p, uint8_t op, uint8_t a, uint8_t d) {
    Builder *b = w->g->b;
    if (p->values[a].kind == VALUE_LITERAL && p->values[d].kind == VALUE_LITERAL)
        return ((int64_t)p->values[a].word < (int64_t)p->values[d].word) == (op == PPN_MIN) ? a : d;
    const uint16_t locked = p->locked;
    uint8_t ra, rd;
    in_registers(w, p, a, d, &ra, &rd);
    uint8_t r = take(w, p);
    put(w, p, cmp(b, TISA_CMP_SLT, PPN_FLAG, ra, rd));
    put(w, p, op == PPN_MIN ? pick(b, r, PPN_FLAG, ra, rd) : pick(b, r, PPN_FLAG, rd, ra));
    p->locked = locked;
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_INT, .reg = r, .at = -1});
}

/* The absolute value of a, which declines where that is no word: with s the sign
 * of a, 0 or -1, it is (a xor s) - s. */
static uint8_t absolute(Walk *w, Path *p, uint8_t a) {
    Builder *b = w->g->b;
    const int64_t k = (int64_t)p->values[a].word;
    if (p->values[a].kind == VALUE_LITERAL)
        return k >= 0 ? a : k == INT64_MIN ? give_up(w, p) : literal(w, p, PPN_TYPE_INT, (uint64_t)-k);
    const uint16_t locked = p->locked;
    uint8_t ra = in_register(w, p, a), s = take(w, p), r = take(w, p);
    put(w, p, shrs(b, s, ra, 63u));
    put(w, p, bin(b, TISA_BIN_XOR, TISA_TYPE_U64, r, ra, s));
    put(w, p, bin(b, TISA_BIN_SSUB_CHK, TISA_TYPE_U64, r, r, s));
    p->locked = locked;
    return new_value(w, p, (Value){.kind = VALUE_WORD, .type = PPN_TYPE_INT, .reg = r, .at = -1});
}

/* Whether the path goes on with integers x and y: one of them that is none is refused,
 * both by one test. */
static bool both_integers(Walk *w, Path *p, uint8_t x, uint8_t y) {
    Builder *b = w->g->b;
    const uint8_t values[2] = {x, y};
    uint8_t open[2] = {0u}, n = 0u;
    for (uint32_t i = 0u; i < 2u; i++) {
        const Value *is = &p->values[values[i]];
        if (is->type == PPN_TYPE_BOOL || (is->type == PPN_TYPE_TERM && !(is->kinds & PPN_KIND_INT)))
            return give_up(w, p);
        if (is->type == PPN_TYPE_TERM && is->kinds != PPN_KIND_INT)
            open[n++] = values[i];
    }
    if (n < 2u || open[0] == open[1])
        return true; /* as_type looks at the one */
    const uint16_t locked = p->locked;
    uint8_t rx, ry;
    in_registers(w, p, x, y, &rx, &ry);
    p->locked = locked;
    put(w, p, bin(b, TISA_BIN_OR, TISA_TYPE_U64, PPN_FLAG, rx, ry));
    put(w, p, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, PPN_FLAG, PPN_FLAG, 1u));
    put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, 0u));
    put(w, p, when(b, PPN_FLAG, refused(w, p), NULL));
    p->values[x].kinds = p->values[y].kinds = PPN_KIND_INT;
    return true;
}

/* a op b, or 0 if the path has declined.  `after` is what is read behind it. */
static uint8_t binary(Walk *w, Path *p, uint8_t op, PpnOperand a, PpnOperand b2,
                      const uint64_t *after) {
    uint8_t x = value_of(w, p, a), y = value_of(w, p, b2);
    p->live = after;
    switch (op) {
    case PPN_SAME_TYPED:
        /* Of two terms the code compares integers, and the host the rest. */
        if (w->hosted != PPN_NO_TARGET && x && y &&
            (p->values[x].type != p->values[y].type || p->values[x].type == PPN_TYPE_TERM)) {
            op = PPN_EQ;
            break;
        }
        /* fall through */
    case PPN_SAME:
        return same(w, p, x, y);
    case PPN_KIND_IN:
        if (!b2.literal || b2.literal_type != PPN_TYPE_INT)
            w->g->b->failed = true;
        return kind_in(w, p, x, (uint8_t)b2.value);
    default:
        break;
    }
    if (op_is_boolean(op)) {
        if (!(x = as_type(w, p, x, PPN_TYPE_BOOL)) ||
            !(y = op == PPN_NOT ? literal(w, p, PPN_TYPE_BOOL, 1u) : as_type(w, p, y, PPN_TYPE_BOOL)))
            return 0u;
        return due(w, p, op == PPN_AND ? DUE_AND : op == PPN_OR ? DUE_OR : DUE_XOR, x, y,
                   PPN_TYPE_BOOL, 0u);
    }
    if (w->hosted != PPN_NO_TARGET && !both_integers(w, p, x, y))
        return 0u;
    if (!(x = as_type(w, p, x, PPN_TYPE_INT)) || !(y = as_type(w, p, y, PPN_TYPE_INT)))
        return 0u;
    if (op == PPN_REM || op == PPN_FMOD)
        return remainder_of(w, p, op, x, y);
    if (op == PPN_QUOT || op == PPN_DIV)
        return quotient_of(w, p, op, x, y);
    if (op == PPN_MIN || op == PPN_MAX)
        return either_of(w, p, op, x, y);
    if (op == PPN_ABS)
        return absolute(w, p, x);
    if (op <= PPN_MUL)
        return due(w, p, op, x, y, PPN_TYPE_INT, 0u);
    /* two term words are in the order of their integers */
    const Value i = p->values[x], j = p->values[y];
    if ((i.kind == VALUE_DUE && i.op == DUE_UNTAG) || (j.kind == VALUE_DUE && j.op == DUE_UNTAG)) {
        uint8_t s = tagged_already(w, p, x), t = s ? tagged_already(w, p, y) : 0u;
        if (t)
            return due(w, p, op, s, t, PPN_TYPE_BOOL, 0u);
    }
    return due(w, p, op, x, y, PPN_TYPE_BOOL, 0u);
}

/* The expression of the code's operands, in the room that the path has. */
static uint8_t build(Walk *w, Path *p, const PpnCode *code, uint32_t c, const uint64_t *after) {
    Builder *b = w->g->b;
    reserve(w, p, c);
    const uint16_t before = p->locked;
    int32_t at = (int32_t)p->built;
    put(w, p, store_imm(b, PPN_REGION_HEAP, area_register(w, p), at, code->argc));
    p->locked = before;
    for (uint32_t k = 0u; k < code->argc; k++) {
        const uint16_t locked = p->locked;
        p->pinned = 0;
        p->live = live_at(w->g, c);
        sweep(w, p);
        uint8_t v = as_type(w, p, value_of(w, p, w->g->v->args[code->first_arg + k]), PPN_TYPE_TERM);
        if (!v)
            return 0u;
        const bool constant = p->values[v].kind == VALUE_LITERAL;
        uint8_t r = constant ? 0u : in_register(w, p, v), to = area_register(w, p);
        const int32_t place = at + 8 * (int32_t)(k + 1u);
        put(w, p, constant ? store_imm(b, PPN_REGION_HEAP, to, place, p->values[v].word)
                           : store(b, PPN_REGION_HEAP, to, place, r));
        p->locked = locked;
    }
    p->live = after;
    p->pinned = 0;
    p->built += 8u * (code->argc + 1u);
    uint8_t offset = literal(w, p, PPN_TYPE_INT, (uint64_t)at + PPN_WORD_EXPRESSION);
    return due(w, p, DUE_OFFSET, p->top, offset, PPN_TYPE_TERM, PPN_KIND_EXPRESSION);
}

/* v, whatever its type, is of the value class, or the path declines: then
 * false.  As HE's cast reads it, an integer is a Number, a truth value a Bool,
 * and a term one of those by its tag. */
static bool of_class(Walk *w, Path *p, uint8_t v, uint8_t cls) {
    Builder *b = w->g->b;
    const uint8_t numbers = PPN_KIND_INT, truths = PPN_KIND_BOOL;
    if (!v)
        return false;
    Value *x = &p->values[v];
    uint8_t can = x->type == PPN_TYPE_INT ? numbers : x->type == PPN_TYPE_BOOL ? truths : x->kinds;
    uint8_t may = cls == PPN_CLASS_NUMBER ? numbers : cls == PPN_CLASS_BOOL ? truths
        : (uint8_t)(numbers | truths);
    if (cls == PPN_CLASS_ANY || !(can & (uint8_t)~may))
        return true;
    may &= can;
    if (!may) {
        give_up(w, p);
        return false;
    }
    const uint16_t locked = p->locked;
    if (may == numbers && w->g->v->floats && (x->kinds & PPN_KIND_EXPRESSION)) {
        uint8_t r = in_register(w, p, v), at = take(w, p);
        put(w, p, tag_bits(b, r, numbers));
        put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, 0u));
        put(w, p, when(b, PPN_FLAG, floating_or_decline(w->g, r, at, PPN_FLAG), NULL));
        p->locked = locked;
        return true;
    }
    if (may != (numbers | truths))
        return of_kind(w, p, v, may);
    uint8_t r = in_register(w, p, v);
    p->locked = locked;
    const TcIsaStmt *truth = seq(b, tag_bits(b, r, truths),
        seq(b, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, 0u),
            when(b, PPN_FLAG, decline(w->g), NULL)));
    put(w, p, tag_bits(b, r, numbers));
    put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, PPN_FLAG, 0u));
    put(w, p, when(b, PPN_FLAG, truth, NULL));
    x->kinds = may;
    return true;
}

/* ---- patterns ------------------------------------------------------------ */

typedef struct {
    const PpnMatchOp *ops;
    uint32_t count;
    uint32_t code;      /* of a MATCH; PPN_NO_TARGET for the patterns of */
    uint32_t equation;  /* an equation that a call may enter */
} Pattern;

static void walk(Walk *w, Path *p, uint32_t c);
static void choose(Walk *w, Path *p, uint32_t h, uint32_t k, bool known);
static void go_to_choice(Walk *w, Path *p, uint32_t e);

/* A pointer to the record of expression v, with room behind its header for as
 * many elements as any pattern asks for: behind the heap's last record there
 * is as much (reserve, ppn_run). */
static uint8_t record_of(Walk *w, Path *p, uint8_t v) {
    Builder *b = w->g->b;
    uint8_t known = p->values[v].record;
    if (known && p->values[known].kind == VALUE_RECORD && p->values[known].a == v &&
        p->values[known].reg) {
        p->pinned |= ONE(known);
        return known;
    }
    const uint16_t locked = p->locked;
    int32_t bytes = (int32_t)slack_bytes(w->g);
    uint8_t from = in_register(w, p, v), at = take(w, p);
    put(w, p, bin_imm(b, TISA_BIN_SUB, TISA_TYPE_U64, PPN_FLAG, from, PPN_WORD_EXPRESSION));
    put(w, p, base(b, at, PPN_REGION_HEAP));
    put(w, p, addr(b, PPN_REGION_HEAP, at, at, PPN_FLAG, bytes));
    put(w, p, addr(b, PPN_REGION_HEAP, at, at, 0xFFu, -bytes));
    known = new_value(w, p, (Value){.kind = VALUE_RECORD, .reg = at, .a = v, .at = -1,
                                    .word = PPN_NONE});
    p->values[v].record = known;
    p->locked = locked;
    return known;
}

/* The value in a register of the pattern. */
static uint8_t matched_value(Walk *w, Path *p, uint32_t source) {
    uint16_t m = p->match[source];
    if (!(m & 0x8000u))
        return (uint8_t)m;
    uint8_t v = (uint8_t)(m >> 7 & 0x7Fu);
    uint8_t record = record_of(w, p, v), element = (m & 0x7Fu) ? 0u : first_element(p, record);
    if (!element) {
        element = word_at(w, p, PPN_TYPE_TERM, PPN_REGION_HEAP, (int32_t)(8u * ((m & 0x7Fu) + 1u)));
        p->values[element].base = record;
        if (!(m & 0x7Fu)) {
            p->values[record].record = element;
            p->values[element].owner = record;
        }
    }
    p->pinned |= ONE(element);
    p->match[source] = element;
    return element;
}

/* What the pattern reads from op i on is in use. */
static void pin_pattern(Path *p, const Pattern *m, uint32_t i) {
    p->pinned = 0;
    for (; i < m->count; i++) {
        uint16_t s = p->match[m->ops[i].source];
        p->pinned |= ONE(s & 0x8000u ? s >> 7 & 0x7Fu : s);
    }
}

/* The path does not go on in this pattern: at the next equation, or at the
 * code for a mismatch; or it has no answer. */
static void missed(Walk *w, Path *p, const Pattern *m) {
    const PpnView *v = w->g->v;
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < p->held_len; i++)
        if (!p->held[i].fresh)
            p->held[n++] = p->held[i];
    p->held_len = n;
    p->pinned = 0;
    if (m->code == PPN_NO_TARGET) {
        uint32_t h = w->g->t->head_of[m->equation];
        if (is_unmatched_equation(w->g->t, m->equation) || p->entered)
            give_up(w, p);
        else
            choose(w, p, h, m->equation - v->heads[h].first_equation + 1u, false);
        return;
    }
    uint32_t target = v->code[m->code].target;
    if (target == PPN_NO_TARGET && w->g->absent)
        target = w->g->absent[m->code];
    if (target == PPN_NO_TARGET)
        no_answer(w, p);
    else
        walk(w, p, target);
}

/* Equation e takes the call, and what it binds is held. */
static void enter(Walk *w, Path *p, uint32_t e) {
    p->body = e;
    p->choosing = p->entered = false;
    p->chosen = PPN_NO_EQUATION;
    p->bound_len = 0u;
    walk(w, p, w->g->v->equations[e].first_code);
}

/* The patterns of equation e match, and so does its guard: it takes the call
 * if no other one does. */
static void admitted(Walk *w, Path *p, uint32_t e) {
    const PpnView *v = w->g->v;
    if (p->entered || is_unmatched_equation(w->g->t, e)) {
        enter(w, p, e);
        return;
    }
    uint32_t h = w->g->t->head_of[e];
    const PpnHead *head = &v->heads[h];
    if (p->chosen != PPN_NO_EQUATION || p->chosen_in_state) {
        give_up(w, p);
        return;
    }
    bool alone = true;
    for (uint32_t k = e + 1u; alone && k < head->first_equation + head->equation_count; k++)
        alone = disjoint(v, &v->equations[e], &v->equations[k]);
    if (alone) {
        enter(w, p, e);
        return;
    }
    p->chosen = e;
    p->bound_len = 0u;
    for (uint32_t i = 0u; i < p->held_len && p->bound_len < PPN_MATCH_REGISTERS; i++)
        p->bound[p->bound_len++] = p->held[i];
    p->held_len = 0u;
    choose(w, p, h, e - head->first_equation + 1u, false);
}

/* The path has matched the pattern. */
static void matched(Walk *w, Path *p, const Pattern *m) {
    const PpnView *v = w->g->v;
    p->pinned = 0;
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < p->held_len; i++) {
        bool bound_anew = false;
        for (uint32_t j = i + 1u; j < p->held_len && !bound_anew; j++)
            bound_anew = p->held[j].reg == p->held[i].reg;
        if (!bound_anew)
            p->held[n++] = (Held){.reg = p->held[i].reg, .value = p->held[i].value};
    }
    p->held_len = n;
    if (m->code != PPN_NO_TARGET) {
        walk(w, p, m->code + 1u);
        return;
    }
    const PpnEquation *eq = &v->equations[m->equation];
    if (!eq->guarded || p->entered) {
        admitted(w, p, m->equation);
        return;
    }
    /* A local that is no integer declines. */
    for (uint32_t i = 0u; i < p->held_len; i++)
        p->pinned |= ONE(p->held[i].value);
    uint8_t x = as_type(w, p, value_of(w, p, eq->guard.a), PPN_TYPE_INT);
    uint8_t y = x ? as_type(w, p, value_of(w, p, eq->guard.b), PPN_TYPE_INT) : 0u;
    if (!y)
        return;
    PpnComparison is = ppn_comparison(eq->guard.op, eq->guard.truth);
    uint8_t op = is.order == PPN_ORDER_LT ? PPN_LT : is.order == PPN_ORDER_LE ? PPN_LE : PPN_EQ;
    if (is.order == PPN_ORDER_INVALID)
        w->g->b->failed = true;
    uint8_t holds = due(w, p, op, is.swap ? y : x, is.swap ? x : y, PPN_TYPE_BOOL, 0u);
    Fork f = split(w, p, holds);
    bool refutes = is.order == PPN_ORDER_NE;
    Path *yes = refutes ? f.other : p, *no = refutes ? p : f.other;
    if (!f.other) {
        yes = f.holds != refutes ? p : NULL;
        no = f.holds != refutes ? NULL : p;
    }
    if (yes)
        admitted(w, yes, m->equation);
    if (no) {
        no->refuted = true;
        no->held_len = 0u;
        missed(w, no, m);
    }
    meet(w, p, &f);
}

/* ---- a run of questions --------------------------------------------------- */

/* What an arm does first, as far as the path knows. */
typedef enum {
    ASKS_NOTHING,   /* something else, or it takes everything */
    ASKS_FAILS,     /* it is known to miss */
    ASKS_CONSTANT,  /* whether a value is a constant */
} Asks;

/* What value v against `literal` asks; the constant's word in v's type. */
static Asks asks_constant(const Path *p, uint8_t v, PpnOperand literal, uint64_t *word) {
    const Value *x = &p->values[v];
    *word = (uint64_t)literal.value;
    if (x->type != PPN_TYPE_TERM) {
        if (literal.literal_type != x->type)
            return ASKS_FAILS;
    } else if (x->kinds & PPN_KIND_LOAN) {
        return ASKS_NOTHING;
    } else {
        if (literal.literal_type == PPN_TYPE_INT && !ppn_word_from_int(literal.value, word))
            return ASKS_FAILS;
        if (literal.literal_type == PPN_TYPE_BOOL)
            *word = ppn_word_from_bool(literal.value != 0);
        if (!(x->kinds & kind_of_word(*word)))
            return ASKS_FAILS;
    }
    return x->kind != VALUE_LITERAL ? ASKS_CONSTANT
        : x->word == *word ? ASKS_NOTHING : ASKS_FAILS;
}

/* What the pattern asks first, when `first` are the values that it begins with:
 * value *v against the constant *word, as its question number *number.  An
 * element counts only where it is known already. */
static Asks pattern_asks(const Path *p, const PpnMatchOp *ops, uint32_t count,
                         const uint8_t *first, uint32_t first_len, uint8_t *v, uint64_t *word,
                         uint32_t *number) {
    uint8_t values[PPN_MATCH_REGISTERS] = {0};
    memcpy(values, first, first_len);
    for (uint32_t i = 0u; i < count; i++) {
        const PpnMatchOp *op = &ops[i];
        const uint8_t x = seen(p, values[op->source]);
        if (op->kind == PPN_MATCH_BIND)
            continue;
        if (!x)
            return ASKS_NOTHING;
        const Value *is = &p->values[x];
        if (op->kind == PPN_MATCH_ATOM) {
            Asks asks = asks_constant(p, x, op->literal, word);
            if (asks == ASKS_NOTHING && is->kind == VALUE_LITERAL &&
                !(is->kinds & PPN_KIND_LOAN))
                continue; /* it is that constant */
            *v = x;
            *number = i + 1u;
            return asks;
        }
        if (op->kind != PPN_MATCH_EXPR || is->type != PPN_TYPE_TERM)
            return op->kind == PPN_MATCH_EXPR ? ASKS_FAILS : ASKS_NOTHING;
        if (!(is->kinds & (PPN_KIND_EXPRESSION | PPN_KIND_LOAN)))
            return ASKS_FAILS;
        const Value *record = &p->values[is->record];
        if (is->kinds != PPN_KIND_EXPRESSION || record->kind != VALUE_RECORD || record->a != x)
            return ASKS_NOTHING;
        if (record->word == PPN_NONE ? record->at == (int32_t)op->length
                                     : record->word != op->length)
            return ASKS_FAILS;
        if (record->word == PPN_NONE)
            return ASKS_NOTHING;
        for (uint32_t k = 0u; k < op->length; k++)
            values[op->operand + k] = k == 0u ? first_element(p, is->record) : 0u;
    }
    return ASKS_NOTHING;
}

/* What the arm at the place asks first; *miss is where it goes on otherwise. */
static Asks place_asks(const Walk *w, const Path *p, Place place, uint8_t *v, uint64_t *word,
                       uint32_t *number, Place *miss) {
    const PpnView *view = w->g->v;
    *number = 1u;
    if (place.head != PPN_NO_HEAD) {
        const PpnHead *head = &view->heads[place.head];
        if (place.at == head->equation_count)
            return ASKS_NOTHING;
        const PpnEquation *eq = &view->equations[head->first_equation + place.at];
        *miss = (Place){place.head, place.at + 1u};
        return pattern_asks(p, &view->match_ops[eq->first_op], eq->op_count, p->args,
                            head->arity, v, word, number);
    }
    if (place.at == PPN_NO_TARGET)
        return ASKS_NOTHING;
    const PpnCode *code = &view->code[place.at];
    *miss = (Place){PPN_NO_HEAD, code->target};
    const uint8_t x = code->a.literal ? 0u : held_value(p, code->a.reg);
    if (code->kind == PPN_MATCH && x) {
        if (code->target == PPN_NO_TARGET && w->g->absent)
            miss->at = w->g->absent[place.at];
        return pattern_asks(p, &view->match_ops[code->first_op], code->op_count, &x, 1u, v, word,
                            number);
    }
    if (code->kind != PPN_BRANCH_BINARY ||
        (code->op != PPN_EQ && code->op != PPN_SAME && code->op != PPN_SAME_TYPED))
        return ASKS_NOTHING;
    const PpnOperand against = code->a.literal ? code->a : code->b;
    *v = code->a.literal && !code->b.literal ? held_value(p, code->b.reg) : x;
    if (!against.literal || !*v ||
        ((code->op == PPN_EQ || (code->op == PPN_SAME_TYPED && code->hosted)) &&
         p->values[*v].type == PPN_TYPE_TERM && p->values[*v].kinds != PPN_KIND_INT))
        return ASKS_NOTHING;
    return asks_constant(p, *v, against, word);
}

/* Codes that do nothing on this path are no place to stop at. */
static Place next_place(const Walk *w, const Path *p, Place place) {
    const PpnView *view = w->g->v;
    while (place.head == PPN_NO_HEAD && place.at != PPN_NO_TARGET) {
        const PpnCode *code = &view->code[place.at];
        const uint8_t x = code->kind != PPN_OF_CLASS || code->a.literal ? 0u
            : held_value(p, code->a.reg);
        const Value *is = &p->values[x];
        const uint8_t can = !x ? 0xFFu : is->type == PPN_TYPE_INT ? PPN_KIND_INT
            : is->type == PPN_TYPE_BOOL ? PPN_KIND_BOOL : is->kinds;
        const uint8_t may = code->op == PPN_CLASS_NUMBER ? PPN_KIND_INT
            : code->op == PPN_CLASS_BOOL ? PPN_KIND_BOOL : PPN_KIND_INT | PPN_KIND_BOOL;
        if (code->kind == PPN_JUMP)
            place.at = code->target;
        else if (code->kind == PPN_OF_CLASS && x && !(can & (uint8_t)~may))
            place.at++;
        else
            break;
    }
    return place;
}

/* `known`: what the arm there asks first. */
static void go_on_at(Walk *w, Path *p, Place place, bool known) {
    if (place.head != PPN_NO_HEAD)
        choose(w, p, place.head, place.at, known);
    else if (place.at == PPN_NO_TARGET)
        no_answer(w, p);
    else {
        p->knows = known;
        walk(w, p, place.at);
    }
}

typedef struct {
    uint64_t word;
    Place place;                 /* the first arm that waits for it, */
    uint32_t number;             /* with this question */
    const TcIsaStmt *code;
} Leaf;

static int by_word(const void *a, const void *b) {
    const Leaf *x = a, *y = b;
    if (x->word != y->word)
        return x->word < y->word ? -1 : 1;
    return x->place.at < y->place.at ? -1 : x->place.at > y->place.at;
}

/* The leaf for the word in r, or `otherwise`: with n constants at most
 * ceil(log2 n) + 1 compares (DispatchQuestions.compiled_asks). */
static const TcIsaStmt *leaf_tree(Builder *b, uint8_t r, const Leaf *leaves, uint32_t n,
                                  const TcIsaStmt *otherwise) {
    if (n <= 2u) {
        const TcIsaStmt *s = otherwise;
        for (uint32_t i = n; i-- > 0u;)
            s = seq(b, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, r, leaves[i].word),
                    when(b, PPN_FLAG, leaves[i].code, s));
        return s;
    }
    const uint32_t mid = n / 2u;
    return seq(b, cmp_imm(b, TISA_CMP_ULT, PPN_FLAG, r, leaves[mid].word),
               when(b, PPN_FLAG, leaf_tree(b, r, leaves, mid, otherwise),
                    leaf_tree(b, r, leaves + mid, n - mid, otherwise)));
}

/* From this place on the arms ask one value against constants, one after the
 * other, each on the miss of the one before: such a run is one question that
 * each constant's first arm answers.  An arm that takes everything, or asks
 * something else, ends the run, and is where all other values go.  False if
 * the run is short, or begins with a question that has been answered on this
 * path and been forgotten: then nothing has been lowered. */
static bool ask_at_once(Walk *w, Path *p, Place place) {
    enum { LEAST = 4 };
    Builder *b = w->g->b;
    Leaf *leaves = NULL;
    uint32_t n = 0u, cap = 0u;
    uint8_t v = 0u;
    uint64_t word;
    Place end = place, miss = {PPN_NO_HEAD, PPN_NO_TARGET};
    for (;; end = next_place(w, p, miss)) {
        uint8_t x = 0u;
        uint32_t number;
        Asks asks = place_asks(w, p, end, &x, &word, &number, &miss);
        if (asks == ASKS_FAILS)
            continue;
        if (asks != ASKS_CONSTANT || (v && x != v))
            break;
        if (!v && end.head == p->asked.head && end.at == p->asked.at && number <= p->asked_op)
            return false;
        v = x;
        if (n == cap) {
            Leaf *more = realloc(leaves, (cap = cap ? 2u * cap : 32u) * sizeof(*leaves));
            if (!more)
                break;
            leaves = more;
        }
        leaves[n++] = (Leaf){.word = word, .place = end, .number = number};
    }
    if (n >= LEAST) {
        qsort(leaves, n, sizeof(*leaves), by_word);
        uint32_t distinct = 0u;
        for (uint32_t i = 0u; i < n; i++)
            if (i == 0u || leaves[i].word != leaves[i - 1u].word)
                leaves[distinct++] = leaves[i];
        n = distinct;
    }
    if (n < LEAST) {
        free(leaves);
        return false;
    }
    p->pinned |= ONE(v);
    const uint16_t locked = p->locked;
    const uint8_t r = in_register(w, p, v);
    p->locked = locked;
    const TcIsaStmt *before = p->code;
    for (uint32_t i = 0u; i < n; i++) {
        Path *hit = copy_of(w, p);
        if (!hit)
            break;
        Value *x = &hit->values[v];
        x->kind = VALUE_LITERAL;
        x->word = leaves[i].word;
        x->kinds = x->type == PPN_TYPE_TERM ? kind_of_word(x->word) : 0u;
        x->at = -1;
        hit->asked = leaves[i].place;
        hit->asked_op = leaves[i].number;
        go_on_at(w, hit, leaves[i].place, true);
        leaves[i].code = hit->code;
        free(hit);
    }
    p->code = NULL;
    /* All other values go on at one place, which stands at half of the leaves. */
    const uint32_t size = end.at == PPN_NO_TARGET ? 0u
        : end.head == PPN_NO_HEAD ? w->g->ahead[end.at].size
        : end.at == w->g->v->heads[end.head].equation_count ? 0u
        : w->g->choices[w->g->v->heads[end.head].first_equation + end.at].size;
    if (size <= PPN_NO_PATH || size * n <= 4u * PPN_COPIES)
        go_on_at(w, p, end, false);
    else if (end.head == PPN_NO_HEAD)
        go_to(w, p, end.at);
    else
        go_to_choice(w, p, w->g->v->heads[end.head].first_equation + end.at);
    p->code = seq(b, before, leaf_tree(b, r, leaves, n, p->code));
    free(leaves);
    return true;
}

/* The pattern has come to a constant that is not known to be there. */
static bool asks_at_once(Walk *w, Path *p, const Pattern *m) {
    if (p->entered)
        return false;
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < p->held_len; i++)
        if (!p->held[i].fresh)
            n++;
    if (m->code != PPN_NO_TARGET) {
        /* what the pattern has bound so far is bound again */
        Held held[PPN_VALUES];
        const uint32_t held_len = p->held_len;
        memcpy(held, p->held, sizeof(held));
        for (uint32_t i = 0u, k = 0u; i < held_len; i++)
            if (!held[i].fresh)
                p->held[k++] = held[i];
        p->held_len = n;
        if (ask_at_once(w, p, (Place){PPN_NO_HEAD, m->code}))
            return true;
        memcpy(p->held, held, sizeof(held));
        p->held_len = held_len;
        return false;
    }
    if (is_unmatched_equation(w->g->t, m->equation))
        return false;
    const uint32_t h = w->g->t->head_of[m->equation];
    return ask_at_once(w, p, (Place){h, m->equation - w->g->v->heads[h].first_equation});
}

/* The pattern from op i on.  Its checks nest, so that an element is loaded only
 * once the checks before it have passed. */
static void match_from(Walk *w, Path *p, const Pattern *m, uint32_t i) {
    Builder *b = w->g->b;
    for (; i < m->count; i++) {
        const PpnMatchOp *op = &m->ops[i];
        w->begun = true;
        p->steps++;
        pin_pattern(p, m, i);
        sweep(w, p);
        uint8_t x = matched_value(w, p, op->source);
        if (!x)
            continue; /* an argument that nothing reads */
        Fork f;
        switch (op->kind) {
        case PPN_MATCH_BIND:
            if (!(x = as_type(w, p, x, register_type(w, p, op->operand))))
                return;
            hold(w, p, op->operand, x, true);
            continue;
        case PPN_MATCH_ATOM: {
            /* A literal that the value's type does not have never matches; but
             * a loan can stand for it, and the look at that loan declines. */
            PpnType type = p->values[x].type;
            PpnOperand lit = op->literal;
            uint64_t word = (uint64_t)lit.value;
            bool possible = type == PPN_TYPE_TERM || lit.literal_type == type;
            if (type == PPN_TYPE_TERM) {
                x = shown(w, p, x);
                if (lit.literal_type == PPN_TYPE_INT)
                    possible = ppn_word_from_int(lit.value, &word);
                else if (lit.literal_type == PPN_TYPE_BOOL)
                    word = ppn_word_from_bool(lit.value != 0);
                possible = possible && (p->values[x].kinds & kind_of_word(word));
            }
            if (!possible) {
                missed(w, p, m);
                return;
            }
            if (p->values[x].kind != VALUE_LITERAL && asks_at_once(w, p, m))
                return;
            f = split(w, p, due(w, p, PPN_EQ, x, literal(w, p, type, word), PPN_TYPE_BOOL, 0u));
            break;
        }
        case PPN_MATCH_SAME: {
            uint8_t local = held_value(p, op->operand);
            uint8_t equal = local ? same(w, p, x, local)
                : same(w, p, x, value_of(w, p, (PpnOperand){.reg = op->operand}));
            if (!equal)
                return;
            f = split(w, p, equal);
            break;
        }
        case PPN_MATCH_EXPR: {
            if (p->values[x].type != PPN_TYPE_TERM) {
                missed(w, p, m);
                return;
            }
            x = shown(w, p, x);
            Fork tag = split_kind(w, p, x, PPN_KIND_EXPRESSION);
            if (!tag.other && !tag.holds) {
                missed(w, p, m);
                return;
            }
            uint8_t record = record_of(w, p, x);
            for (uint32_t k = 0u; k < op->length; k++)
                p->match[op->operand + k] = MATCH_ELEMENT(x, k);
            if (p->values[record].word != PPN_NONE ||
                p->values[record].at == (int32_t)op->length) {
                f = (Fork){.holds = p->values[record].word == op->length};
            } else {
                put(w, p, load(b, PPN_REGION_HEAP, PPN_FLAG, p->values[record].reg, 0));
                put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, PPN_FLAG, op->length));
                f = part(w, p, false);
                p->values[record].word = op->length;
                if (f.other)
                    f.other->values[record].at = (int32_t)op->length;
            }
            if (f.other || f.holds)
                match_from(w, p, m, i + 1u);
            if (f.other || !f.holds)
                missed(w, f.other ? f.other : p, m);
            meet(w, p, &f);
            if (tag.other)
                missed(w, tag.other, m);
            meet(w, p, &tag);
            return;
        }
        default:
            b->failed = true;
            return;
        }
        if (!f.other && f.holds)
            continue;
        if (f.other)
            match_from(w, p, m, i + 1u);
        missed(w, f.other ? f.other : p, m);
        meet(w, p, &f);
        return;
    }
    matched(w, p, m);
}

/* Whether what lies ahead stands in this arm as well: where there is room for
 * it in the arm and in the allowance of its copies. */
static bool stands_here(const Walk *w, const Path *p, Ahead *a) {
    if (a->size <= PPN_NO_PATH)
        return true;
    const uint32_t copies = PPN_COPIES * (a->size <= PPN_SHORT_PATH ? 4u : 1u) *
        (w->loop != PPN_NO_HEAD ? 2u : 1u);
    if ((a->size > PPN_SHORT_PATH && p->steps + a->size > PPN_PATH_STEPS) ||
        a->copies * a->size > copies)
        return false;
    a->copies++;
    return true;
}

/* ---- the choice of an equation ------------------------------------------- */

/* Whether the call of head h looks at its argument i. */
static bool reads_argument(const Gen *g, uint32_t h, uint32_t i) {
    const PpnView *v = g->v;
    const PpnHead *head = &v->heads[h];
    if (head->classes[i] != PPN_CLASS_ANY || (head->range_from_parameter && head->range_parameter == i))
        return true;
    for (uint32_t k = 0u; k <= head->equation_count; k++) {
        uint32_t e = head->first_equation + k;
        if (k == head->equation_count) {
            if (!g->t->enters[h])
                break;
            e = head->unmatched_equation;
        }
        const PpnEquation *eq = &v->equations[e];
        const PpnMatchOp *ops = &v->match_ops[eq->first_op];
        for (uint32_t o = 0u; o < eq->op_count; o++) {
            if (ops[o].source != i)
                continue;
            if (ops[o].kind != PPN_MATCH_BIND)
                return true;
            uint32_t local = ops[o].operand;
            bool read = is_live(live_at(g, eq->first_code), g->width, local) ||
                (eq->guarded && ((!eq->guard.a.literal && eq->guard.a.reg == local) ||
                                 (!eq->guard.b.literal && eq->guard.b.reg == local)));
            for (uint32_t s = 0u; s < eq->op_count && !read; s++)
                read = ops[s].kind == PPN_MATCH_SAME && ops[s].operand == local;
            if (read)
                return true;
        }
    }
    return false;
}

/* The path goes on at the choice among the equations of its call from e on. */
static void go_to_choice(Walk *w, Path *p, uint32_t e) {
    Builder *b = w->g->b;
    Choice choice = p->chosen_in_state || p->chosen != PPN_NO_EQUATION ? CHOICE_MADE
        : p->refuted ? CHOICE_REFUTED : CHOICE_OPEN;
    if (p->chosen != PPN_NO_EQUATION) {
        put(w, p, store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_CHOSEN,
                            to_arm(w->g, choice_arm(w->g->v, p->chosen, CHOICE_ENTERED))));
    }
    Target t[PPN_MAX_ARITY];
    settle(w, p, t, arg_targets(p->args, t, false), 0);
    leave_for(w, p, choice_arm(w->g->v, e, choice));
}

/* The call of head h whose equations before the k-th are decided: p->chosen
 * takes it, or none of them.  As the register code does, the call enters the
 * one equation whose patterns and guard admit its arguments; several decline.
 * One that no pattern matches does what the head says (PpnUnmatched), and one
 * whose matching equations are all refuted by their guards has no answer.
 * `known`: the k-th waits for what a run of questions has found out. */
static void choose(Walk *w, Path *p, uint32_t h, uint32_t k, bool known) {
    const PpnView *v = w->g->v;
    const PpnHead *head = &v->heads[h];
    Builder *b = w->g->b;
    p->choosing = true;
    p->held_len = 0u;
    p->pinned = 0;
    while (k < head->equation_count && p->chosen != PPN_NO_EQUATION &&
           disjoint(v, &v->equations[p->chosen], &v->equations[head->first_equation + k]))
        k++;
    uint32_t e = head->first_equation + k;
    if (k == head->equation_count) {
        if (p->chosen_in_state) {
            if (w->loop != PPN_NO_HEAD)
                b->failed = true; /* a choice from the state is an arm of its own */
            Target t[PPN_MAX_ARITY];
            settle(w, p, t, arg_targets(p->args, t, false), 0);
            put(w, p, load(b, PPN_REGION_STATE, R_PC, R_STATE, PPN_STATE_CHOSEN));
            return;
        }
        if (p->chosen != PPN_NO_EQUATION) {
            p->held_len = p->bound_len;
            for (uint32_t i = 0u; i < p->bound_len; i++)
                p->held[i] = p->bound[i];
            enter(w, p, p->chosen);
            return;
        }
        if (p->refuted || head->unmatched == PPN_UNMATCHED_FAILS) {
            no_answer(w, p);
            return;
        }
        if (!w->g->t->enters[h]) {
            give_up(w, p);
            return;
        }
        e = head->unmatched_equation;
    } else if (w->begun && !known && !stands_here(w, p, &w->g->choices[e])) {
        go_to_choice(w, p, e);
        return;
    }
    const PpnEquation *eq = &v->equations[e];
    Pattern m = {.ops = &v->match_ops[eq->first_op], .count = eq->op_count,
                 .code = PPN_NO_TARGET, .equation = e};
    p->body = e;
    p->live = live_at(w->g, eq->first_code);
    for (uint32_t i = 0u; i < PPN_MATCH_REGISTERS; i++)
        p->match[i] = i < head->arity ? p->args[i] : 0u;
    match_from(w, p, &m, 0u);
}

/* ---- calls and protected keys -------------------------------------------- */

/* Room for one more frame; without it the host makes some, and the arm begins
 * again. */
static void reserve_frame(Walk *w, Path *p) {
    Builder *b = w->g->b;
    if (p->sealed)
        return;
    const uint16_t locked = p->locked;
    uint8_t end = take(w, p), at = R_FRAME;
    if (w->loop != PPN_NO_HEAD)
        put(w, p, load(b, PPN_REGION_STATE, at = end, R_STATE, PPN_STATE_FRAME));
    put(w, p, bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, end, at, 2u * w->g->frame_bytes));
    put(w, p, length(b, PPN_FLAG, PPN_REGION_FRAMES));
    put(w, p, cmp(b, TISA_CMP_ULT, PPN_FLAG, PPN_FLAG, end));
    put(w, p, when(b, PPN_FLAG, again(w, p, PPN_CODE_ROOM), NULL));
    p->locked = locked;
}

/* The arguments of a call that the callee looks at, each in its parameter's
 * type, as targets; false if the path has declined.  They go to where the
 * callee's arm has them, or, where the call is the loop's next turn, to their
 * homes. */
static bool stage(Walk *w, Path *p, const PpnCode *code, Target *t, uint32_t *n) {
    const PpnType *params = &w->g->t->params[(size_t)code->callee * PPN_MAX_ARITY];
    for (uint32_t i = 0u; i < code->argc; i++) {
        if (!(w->g->im->reads[code->callee] >> i & 1u))
            continue;
        uint8_t v = as_type(w, p, value_of(w, p, w->g->v->args[code->first_arg + i]), params[i]);
        if (!v)
            return false;
        t[*n] = arg_target(i, v, false);
        if (code->kind == PPN_TAIL_CALL && code->callee == w->loop)
            t[*n].reg = w->home[i];
        ++*n;
    }
    return true;
}

static void begin_call(Walk *w, Path *p, uint32_t h);

/* Whether a last call of head h can go on here: it owes nothing of its own,
 * its choice of an equation is short enough, and no way leads back to it. */
static bool goes_on_with(const Gen *g, uint32_t h) {
    const PpnHead *head = &g->v->heads[h];
    return head->range == PPN_CLASS_ANY && !head->range_from_parameter &&
        head->equation_count > 0u && g->choices[head->first_equation].size <= PPN_COPIES;
}

/* A last call takes the frame over.  One of the loop's own head is the next
 * turn; one of another head goes on with that head's equations here, where
 * they are short, or in their arm. */
static void tail_call(Walk *w, Path *p, const PpnCode *code) {
    Target t[PPN_MAX_ARITY];
    uint32_t n = 0u;
    bool here = code->callee != w->loop && p->called_len < PPN_CALLS_ON_A_PATH &&
        !w->g->loops[code->callee] && goes_on_with(w->g, code->callee);
    for (uint32_t i = 0u; i < p->called_len; i++)
        here = here && p->called[i] != code->callee;
    here = here && !(p->sealed && w->g->restarts[code->callee]) && stands_here(w, p, &w->g->choices[w->g->v->heads[code->callee].first_equation]);
    if (!stage(w, p, code, t, &n))
        return;
    if (here) {
        memset(p->args, 0, sizeof(p->args));
        for (uint32_t i = 0u, k = 0u; i < code->argc; i++)
            if (w->g->im->reads[code->callee] >> i & 1u)
                p->args[i] = t[k++].value;
        p->called[p->called_len++] = code->callee;
        p->refuted = false;
        begin_call(w, p, code->callee);
        return;
    }
    settle(w, p, t, n, 0);
    if (code->callee != w->loop)
        leave_for(w, p, call_arm(w->g->v, code->callee));
}

/* A call whose answer is awaited: what is read behind it, or where it gives
 * none, is in the frame, and the callee gets a frame of its own. */
static void call(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    Builder *b = g->b;
    const PpnCode *code = &g->v->code[c];
    const uint64_t *after = live_at(g, c + 1u);
    const uint64_t *lacking = g->absent && g->absent[c] != PPN_NO_TARGET
        ? live_at(g, g->absent[c]) : NULL;
    const uint16_t locked = p->locked;
    Target args[PPN_MAX_ARITY], saved[PPN_VALUES];
    uint32_t arg_len = 0u, n = 0u;
    if (code->returns) {
        b->failed = true;
        return;
    }
    reserve_frame(w, p);
    if (!stage(w, p, code, args, &arg_len))
        return;
    uint8_t to = frame(w, p);
    for (uint32_t i = 0u; i < p->held_len; i++) {
        uint32_t reg = p->held[i].reg;
        if ((reg != code->dst && is_live(after, g->width, reg)) || is_live(lacking, g->width, reg))
            saved[n++] = (Target){.region = PPN_REGION_FRAMES, .base = to, .at = reg_disp(reg),
                                  .value = p->held[i].value};
    }
    clear_unwritten(w, p, after, to, code);
    if (lacking)
        clear_unwritten(w, p, lacking, to, NULL);
    settle(w, p, saved, n, waiting(args, arg_len, arg_len));
    put(w, p, store_imm(b, PPN_REGION_FRAMES, to, PPN_FRAME_WAITS, to_arm(g, waiting_arm(g->v, c))));
    if (g->owes) {
        /* the callee's activation owes nothing yet */
        uint8_t next = take(w, p), at = R_FRAME;
        if (w->loop != PPN_NO_HEAD)
            put(w, p, load(b, PPN_REGION_STATE, at = next, R_STATE, PPN_STATE_FRAME));
        put(w, p, addr(b, PPN_REGION_FRAMES, next, R_FRAMES, at, 2 * (int32_t)g->frame_bytes));
        put(w, p, addr(b, PPN_REGION_FRAMES, next, next, 0xFFu, -(int32_t)g->frame_bytes));
        put(w, p, store_imm(b, PPN_REGION_FRAMES, next, PPN_FRAME_OWED, PPN_CLASS_ANY));
    }
    p->locked = locked;
    settle(w, p, args, arg_len, 0);
    if (w->loop != PPN_NO_HEAD)
        put(w, p, load(b, PPN_REGION_STATE, R_FRAME, R_STATE, PPN_STATE_FRAME));
    put(w, p, bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, R_FRAME, R_FRAME, g->frame_bytes));
    put(w, p, imm(b, R_PC, to_arm(g, call_arm(g->v, code->callee))));
    if (w->loop != PPN_NO_HEAD)
        put(w, p, leave_loop(b));
}

/* The host answers a question, or computes an operation.  Its operands are in the
 * state, and in the frame is what is read behind it, with an answer or without one.
 * The host puts the answer there, too, and the run goes on with the arm behind it. */
static void ask(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    Builder *b = g->b;
    const PpnCode *code = &g->v->code[c];
    const bool jumps = can_jump(code), question = code->kind == PPN_ASK;
    const uint64_t *found = live_at(g, c + 1u), *none = jumps ? live_at(g, code->target) : NULL;
    const PpnOperand *operands = question ? &g->v->args[code->first_arg]
                                          : (const PpnOperand[2]){code->a, code->b};
    const uint32_t count = question ? code->argc : 2u;
    Target t[PPN_VALUES + PPN_MAX_ARITY];
    uint32_t n = 0u;
    close_heap(w, p);
    for (uint32_t i = 0u; i < count; i++) {
        uint8_t v = as_type(w, p, value_of(w, p, operands[i]), PPN_TYPE_TERM);
        if (!v)
            return;
        t[n++] = arg_target(i, v, true);
    }
    uint8_t to = frame(w, p);
    for (uint32_t i = 0u; i < p->held_len; i++) {
        uint32_t reg = p->held[i].reg;
        if ((is_live(found, g->width, reg) && !answers_in(g->v, code, reg)) ||
            is_live(none, g->width, reg))
            t[n++] = (Target){.region = PPN_REGION_FRAMES, .base = to, .at = reg_disp(reg),
                              .value = p->held[i].value};
    }
    clear_unwritten(w, p, found, to, code);
    if (none)
        clear_unwritten(w, p, none, to, NULL);
    settle(w, p, t, n, 0);
    if (w->loop == PPN_NO_HEAD)
        put(w, p, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME));
    put(w, p, store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_SCRATCH, c));
    (void)to_arm(g, c + 1u);
    if (jumps)
        (void)to_arm(g, code->target);
    put(w, p, leave(b, PPN_CODE_ASK));
}

/* From the PROTECT at c on, none goes on at its target.  The frame and the
 * state keep that for the calls of the key; so the arm, which cannot begin
 * again behind it, first gets all the room that it needs. */
static void protect(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    Builder *b = g->b;
    if (!g->absent || !g->calls[c])
        return;
    reserve(w, p, c);
    reserve_frame(w, p);
    p->sealed = true;
    const uint16_t locked = p->locked;
    uint8_t to = frame(w, p);
    if (g->absent[c] == PPN_NO_TARGET) {
        put(w, p, load(b, PPN_REGION_STATE, PPN_FLAG, R_STATE, PPN_STATE_NEAREST));
        put(w, p, store(b, PPN_REGION_FRAMES, to, reg_disp(g->width + 1u), PPN_FLAG));
        if (w->loop != PPN_NO_HEAD)
            put(w, p, load(b, PPN_REGION_STATE, PPN_FLAG, R_STATE, PPN_STATE_FRAME));
        put(w, p, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_NEAREST,
                        w->loop != PPN_NO_HEAD ? PPN_FLAG : R_FRAME));
    }
    put(w, p, store_imm(b, PPN_REGION_FRAMES, to, reg_disp(g->width),
                        to_arm(g, g->v->code[c].target)));
    p->locked = locked;
}

/* The key of the RELEASE at c is done, with a value or without: none goes on
 * where it did before the key. */
static void unprotect(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    Builder *b = g->b;
    if (!g->absent || !g->calls[c])
        return;
    const uint16_t locked = p->locked;
    uint8_t to = frame(w, p);
    if (g->absent[c] != PPN_NO_TARGET) {
        put(w, p, store_imm(b, PPN_REGION_FRAMES, to, reg_disp(g->width), g->absent[c]));
    } else {
        put(w, p, load(b, PPN_REGION_FRAMES, PPN_FLAG, to, reg_disp(g->width + 1u)));
        put(w, p, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_NEAREST, PPN_FLAG));
    }
    p->locked = locked;
}

/* The output under construction never appears in an input register.  Only this
 * instruction can extend it, immediately before a tail jump.  Its two ends stay
 * ordinary term words so that a collection can move either record. */
static void extend(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    Builder *b = g->b;
    const PpnCode *code = &g->v->code[c], *next = code + 1;
    const int32_t offset = PPN_POSITION_BYTES * code->position;
    const uint16_t locked = p->locked;
    /* A nested call owes its result to a waiting frame.  It cannot publish a
     * prefix of the root's answer. */
    uint8_t in = R_FRAME;
    if (w->loop != PPN_NO_HEAD)
        put(w, p, load(b, PPN_REGION_STATE, in = PPN_FLAG, R_STATE, PPN_STATE_FRAME));
    put(w, p, cmp_imm(b, TISA_CMP_NE, PPN_FLAG, in, 0u));
    put(w, p, when(b, PPN_FLAG, decline(g), NULL));
    uint8_t made = build(w, p, code, c, live_at(g, c + 1u));
    if (!made)
        return;
    uint8_t r = in_register(w, p, made), last = take(w, p), field = take(w, p);
    const TcIsaStmt *link =
        seq(b, load(b, PPN_REGION_STATE, field, R_STATE, PPN_STATE_FIELD + offset),
        seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, last, last, field),
        seq(b, base(b, field, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, field, field, last, 0),
               store(b, PPN_REGION_HEAP, field, 0, r)))));
    put(w, p, load(b, PPN_REGION_STATE, last, R_STATE, PPN_STATE_LAST + offset));
    put(w, p, cmp_imm(b, TISA_CMP_EQ, PPN_FLAG, last, 0u));
    put(w, p, when(b, PPN_FLAG,
                   store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PREFIX + offset, r), link));
    put(w, p, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_LAST + offset, r));
    put(w, p, store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FIELD + offset,
                        8u * (code->dst + 1u) - PPN_WORD_EXPRESSION));
    p->locked = locked;
    p->sealed = true;
    if (next->kind == PPN_EXTEND || !g->v->piece_bytes)
        return;
    /* A piece ends between calls, never in the middle of an equation.  The
     * host gets the new arguments, each as a term. */
    close_heap(w, p);
    put(w, p, load(b, PPN_REGION_STATE, PPN_FLAG, R_STATE, PPN_STATE_HEAP_TOP));
    put(w, p, cmp_imm(b, TISA_CMP_ULT, PPN_FLAG, PPN_FLAG, g->v->piece_bytes));
    Path *full = copy_of(w, p);
    if (!full)
        return;
    Target t[PPN_MAX_ARITY];
    uint32_t n = 0u;
    full->live = live_at(g, c + 1u);
    for (uint32_t i = 0u; i < next->argc; i++) {
        uint8_t v = as_type(w, full, value_of(w, full, g->v->args[next->first_arg + i]), PPN_TYPE_TERM);
        if (!v)
            break;
        t[n++] = (Target){.region = PPN_REGION_STATE, .base = R_STATE, .at = arg_at(i), .value = v};
    }
    if (n == next->argc) {
        settle(w, full, t, n, 0);
        put(w, full, leave(b, PPN_CODE_PIECE));
    }
    put(w, p, when(b, PPN_FLAG, NULL, full->code));
    free(full);
}

/* ---- the walk ------------------------------------------------------------ */

/* Whether the path goes to the arm of code c instead of on into it: one that
 * several ways come to, where too much would stand once more, or any where the
 * arm is long enough. */
static bool stops_before(const Walk *w, const Path *p, uint32_t c) {
    Ahead *a = &w->g->ahead[c];
    if (w->start == c && !w->begun)
        return false;
    if (p->held_len > PPN_VALUES / 3u || p->steps > 2u * PPN_PATH_STEPS)
        return true;
    return a->ways > 1u && !stands_here(w, p, a);
}

/* The path from code c on, with all ways that it parts into. */
static void walk(Walk *w, Path *p, uint32_t c) {
    Gen *g = w->g;
    const PpnView *v = g->v;
    for (;; c++) {
        if (c >= v->code_len || g->t->body_of[c] != p->body) {
            g->b->failed = true;
            return;
        }
        if (!p->knows && stops_before(w, p, c)) {
            go_to(w, p, c);
            return;
        }
        p->knows = false;
        const PpnCode *code = &v->code[c];
        const uint64_t *after = live_at(g, c + 1u);
        w->begun = true;
        p->steps++;
        p->pinned = 0;
        p->locked = 0u;
        p->keeps = g->ahead[c].returns && !p->sealed;
        p->live = live_at(g, c);
        sweep(w, p);
        if (g->ahead[c].bytes == 0u)
            close_heap(w, p);
        if (g->absent && c > 0u && v->code[c - 1u].kind == PPN_RELEASE)
            unprotect(w, p, c - 1u);
        uint8_t x = 0u;
        uint32_t next = PPN_NO_TARGET;
        switch (code->kind) {
        case PPN_MOVE:
            x = value_of(w, p, code->a);
            p->live = after;
            break;
        case PPN_BINARY:
            w->hosted = code->hosted ? c : PPN_NO_TARGET;
            x = binary(w, p, code->op, code->a, code->b, after);
            w->hosted = PPN_NO_TARGET;
            /* An operation waits until its value is asked for, and its operands
             * with it.  In a long sum the places for them would run out. */
            if (x && p->used > PPN_VALUES / 2u && p->values[x].kind == VALUE_DUE)
                (void)in_register(w, p, x);
            break;
        case PPN_BUILD:
            x = build(w, p, code, c, after);
            break;
        case PPN_MATCH: {
            Pattern m = {.ops = &v->match_ops[code->first_op], .count = code->op_count, .code = c};
            p->match[0] = value_of(w, p, code->a);
            match_from(w, p, &m, 0u);
            return;
        }
        case PPN_BRANCH:
        case PPN_BRANCH_BINARY: {
            w->hosted = code->hosted ? c : PPN_NO_TARGET;
            x = code->kind == PPN_BRANCH ? value_of(w, p, code->a)
                : binary(w, p, code->op, code->a, code->b, p->live);
            w->hosted = PPN_NO_TARGET;
            if (!(x = as_type(w, p, x, PPN_TYPE_BOOL)))
                return;
            if (code->target <= c) {
                g->b->failed = true;
                return;
            }
            if (p->values[x].kind == VALUE_DUE && p->values[x].op == PPN_EQ &&
                ask_at_once(w, p, (Place){PPN_NO_HEAD, c}))
                return;
            Fork f = split(w, p, x);
            if (f.other || f.holds)
                walk(w, p, c + 1u);
            if (f.other || !f.holds)
                walk(w, f.other ? f.other : p, code->target);
            meet(w, p, &f);
            return;
        }
        case PPN_JUMP:
            next = code->target;
            break;
        case PPN_RELEASE:
            unprotect(w, p, c);
            next = code->target;
            break;
        case PPN_PROTECT:
            protect(w, p, c);
            continue;
        case PPN_CALL:
            call(w, p, c);
            return;
        case PPN_TAIL_CALL:
            tail_call(w, p, code);
            return;
        case PPN_ASK:
            ask(w, p, c);
            return;
        case PPN_EXTEND:
            extend(w, p, c);
            continue;
        case PPN_RETURN:
            answer(w, p, value_of(w, p, code->a));
            return;
        case PPN_FAIL:
            if (!g->absent || g->absent[c] == PPN_NO_TARGET) {
                no_answer(w, p);
                return;
            }
            next = g->absent[c];
            break;
        case PPN_DECLINE:
            (void)give_up(w, p);
            return;
        case PPN_MARK:
            put(w, p, store_imm(g->b, PPN_REGION_STATE, R_STATE,
                                PPN_STATE_MARK + 8 * code->position, 1u));
            continue;
        case PPN_OF_CLASS:
            if (!of_class(w, p, value_of(w, p, code->a), code->op))
                return;
            continue;
        default:
            g->b->failed = true;
            return;
        }
        if (next != PPN_NO_TARGET) {
            if (next <= c) {
                g->b->failed = true;
                return;
            }
            c = next - 1u;
            continue;
        }
        if (!x)
            return;
        if (code->returns) {
            answer(w, p, x);
            return;
        }
        if (!(x = as_type(w, p, x, register_type(w, p, code->dst))))
            return;
        hold(w, p, code->dst, x, false);
    }
}

/* ---- arms ---------------------------------------------------------------- */

/* Whether head h can call itself last, so that its call is a loop.  One that
 * owes the class of an argument must know that class. */
static bool is_loop(const Gen *g, uint32_t h) {
    const PpnView *v = g->v;
    const PpnHead *head = &v->heads[h];
    if (head->range_from_parameter &&
        g->t->params[(size_t)h * PPN_MAX_ARITY + head->range_parameter] == PPN_TYPE_TERM)
        return false;
    for (size_t c = 0u; c < v->code_len; c++) {
        uint32_t body = g->t->body_of[c];
        if (v->code[c].kind == PPN_TAIL_CALL && v->code[c].callee == h && body < v->equation_len &&
            g->t->head_of[body] == h)
            return true;
    }
    return false;
}

/* The heads that call themselves last, or do so by way of others that go on
 * within the caller's arm: of each such ring one head is the loop, and an arm
 * that calls another of them goes on to it.  False without memory. */
static bool find_loops(Gen *g) {
    const PpnView *v = g->v;
    uint32_t *from = calloc(v->head_len + 1u, sizeof(*from)); /* the search that has met it */
    uint32_t *stack = calloc(v->head_len + 1u, sizeof(*stack));
    bool ok = from && stack;
    for (uint32_t h = 0u; ok && h < v->head_len; h++)
        g->loops[h] = is_loop(g, h);
    for (uint32_t h = 0u; ok && h < v->head_len; h++) {
        if (g->loops[h] || !goes_on_with(g, h))
            continue;
        uint32_t n = 0u;
        stack[n++] = h;
        while (n > 0u && !g->loops[h]) {
            uint32_t at = stack[--n];
            for (size_t c = 0u; c < v->code_len && !g->loops[h]; c++) {
                uint32_t body = g->t->body_of[c], to = v->code[c].callee;
                if (v->code[c].kind != PPN_TAIL_CALL || body >= v->equation_len ||
                    g->t->head_of[body] != at)
                    continue;
                if (to == h)
                    g->loops[h] = true;
                else if (from[to] != h + 1u && !g->loops[to] && goes_on_with(g, to)) {
                    from[to] = h + 1u;
                    stack[n++] = to;
                }
            }
        }
    }
    free(from);
    free(stack);
    return ok;
}

/* How often the bodies of head h read its argument i. */
static uint32_t argument_reads(const Gen *g, uint32_t h, uint32_t i) {
    const PpnView *v = g->v;
    const PpnHead *head = &v->heads[h];
    uint32_t reads = 0u;
    for (uint32_t e = head->first_equation; e < head->first_equation + head->equation_count; e++) {
        const PpnEquation *eq = &v->equations[e];
        for (uint32_t o = 0u; o < eq->op_count; o++) {
            const PpnMatchOp *op = &v->match_ops[eq->first_op + o];
            if (op->source != i)
                continue;
            reads++;
            for (uint32_t c = eq->first_code; op->kind == PPN_MATCH_BIND && c < eq->end_code; c++) {
                const PpnCode *code = &v->code[c];
                reads += !code->a.literal && code->a.reg == op->operand;
                reads += !code->b.literal && code->b.reg == op->operand;
                for (uint32_t k = 0u; k < code->argc; k++) {
                    PpnOperand arg = v->args[code->first_arg + k];
                    reads += !arg.literal && arg.reg == op->operand;
                }
            }
        }
    }
    return reads;
}

/* The arguments of a loop's turns that its bodies read most are in registers,
 * each where its call has it if it can be; the others are in their words of
 * the state. */
static void choose_homes(Walk *w, uint32_t h) {
    static const uint8_t registers[] = {R3, R6, R7, R4, R_PC, R_FRAME};
    const uint32_t arity = w->g->v->heads[h].arity;
    bool chosen[PPN_MAX_ARITY] = {false};
    for (uint32_t k = 0u; k < sizeof(registers); k++) {
        uint32_t best = arity, most = 0u;
        for (uint32_t i = 0u; i < arity; i++) {
            uint32_t reads = chosen[i] || !(w->g->im->reads[h] >> i & 1u)
                ? 0u : argument_reads(w->g, h, i);
            if (reads > most) {
                most = reads;
                best = i;
            }
        }
        if (best == arity)
            break;
        chosen[best] = true;
        if (best < PPN_REGISTER_ARGUMENTS)
            w->homes |= (uint16_t)(1u << (w->home[best] = argument_register[best]));
    }
    for (uint32_t i = PPN_REGISTER_ARGUMENTS, k = 0u; i < arity; i++) {
        while (chosen[i] && (w->homes >> registers[k] & 1u))
            k++;
        if (chosen[i])
            w->homes |= (uint16_t)(1u << (w->home[i] = registers[k]));
    }
}

/* The class that the activation of head h owes at its return, taken on, or met
 * with the one that the caller of a last call owes already.  Uses R1, R2 and
 * R8, which have nothing yet, and R4, the frame. */
static const TcIsaStmt *owe(Gen *g, uint32_t h) {
    Builder *b = g->b;
    const PpnHead *head = &g->v->heads[h];
    if (head->range == PPN_CLASS_ANY && !head->range_from_parameter)
        return NULL;
    PpnType type = head->range_from_parameter
        ? g->t->params[(size_t)h * PPN_MAX_ARITY + head->range_parameter] : PPN_TYPE_UNKNOWN;
    const TcIsaStmt *owed = !head->range_from_parameter ? imm(b, R1, head->range)
        : type != PPN_TYPE_TERM
            ? imm(b, R1, type == PPN_TYPE_BOOL ? PPN_CLASS_BOOL : PPN_CLASS_NUMBER)
        : seq(b, head->range_parameter < PPN_REGISTER_ARGUMENTS
                     ? mov(b, R1, argument_register[head->range_parameter])
                     : load(b, PPN_REGION_STATE, R1, R_STATE, arg_at(head->range_parameter)),
          seq(b, bin_imm(b, TISA_BIN_AND, TISA_TYPE_U64, R1, R1, 1u),
                 bin_imm(b, TISA_BIN_ADD, TISA_TYPE_U64, R1, R1, PPN_CLASS_NUMBER)));
    _Static_assert(PPN_CLASS_BOOL == PPN_CLASS_NUMBER + 1, "an integer's word is even");
    return seq(b, owed,
           seq(b, load(b, PPN_REGION_FRAMES, R2, R4, PPN_FRAME_OWED),
           seq(b, cmp_imm(b, TISA_CMP_EQ, R8, R2, PPN_CLASS_ANY),
               when(b, R8, store(b, PPN_REGION_FRAMES, R4, PPN_FRAME_OWED, R1),
                    seq(b, cmp(b, TISA_CMP_NE, R8, R2, R1),
                        when(b, R8, decline(g), NULL))))));
}

/* The call of head h with the path's arguments: each of the class that its
 * parameter asks for, then the choice of an equation. */
static void begin_call(Walk *w, Path *p, uint32_t h) {
    const PpnHead *head = &w->g->v->heads[h];
    p->choosing = true;
    p->held_len = 0u;
    p->live = NULL;
    for (uint32_t i = 0u; i < head->arity; i++)
        if (head->classes[i] != PPN_CLASS_ANY && !of_class(w, p, p->args[i], head->classes[i]))
            return;
    choose(w, p, h, 0u, false);
}

/* Head h as a loop: a call of itself that is its last is the next turn.  Its
 * arguments stay in registers from turn to turn.  A turn that is not paid for
 * stages them as a call would have done, and the run goes on with that call:
 * TIsa.FundedLoop.Turn.save_pending, and pause_resume for a later world. */
static const TcIsaStmt *loop_arm(Gen *g, Walk *w, Path *p, uint32_t h) {
    Builder *b = g->b;
    w->loop = h;
    w->pool |= 1u << R4 | 1u << R_FRAME;
    choose_homes(w, h);
    const TcIsaStmt *owed = owe(g, h);
    const TcIsaStmt *before = seq(b, owed ? seq(b, frame_pointer(g), owed) : NULL,
        store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME));
    const TcIsaStmt *pause = NULL;
    for (uint32_t i = 0u; i < PPN_REGISTER_ARGUMENTS; i++)
        if (p->given[i] && !w->home[i]) {
            before = seq(b, before, store(b, PPN_REGION_STATE, R_STATE, arg_at(i),
                                          argument_register[i]));
            p->values[p->given[i]].reg = 0u;
            p->values[p->given[i]].region = PPN_REGION_STATE;
            p->values[p->given[i]].at = arg_at(i);
        }
    for (uint32_t i = 0u; i < g->v->heads[h].arity; i++) {
        if (!w->home[i])
            continue;
        if (i >= PPN_REGISTER_ARGUMENTS)
            before = seq(b, before, load(b, PPN_REGION_STATE, w->home[i], R_STATE, arg_at(i)));
        pause = seq(b, pause, store(b, PPN_REGION_STATE, R_STATE, arg_at(i), w->home[i]));
        p->values[p->given[i]].reg = w->home[i];
        p->values[p->given[i]].at = -1;
    }
    pause = seq(b, pause, seq(b,
        store_imm(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PC, w->start),
        leave(b, PPN_CODE_YIELD)));
    begin_call(w, p, h);
    return seq(b, before, funded(b, 1u, p->code, pause));
}

/* The arm of the given number. */
static const TcIsaStmt *lower_arm(Gen *g, uint64_t arm) {
    const PpnView *v = g->v;
    Builder *b = g->b;
    Path *p = calloc(1u, sizeof(*p));
    if (!p) {
        b->failed = true;
        return NULL;
    }
    Walk w = {.g = g, .loop = PPN_NO_HEAD, .start = arm, .hosted = PPN_NO_TARGET,
              .pool = 1u << R2 | 1u << R3 | 1u << R_PC | 1u << R6 | 1u << R7 | 1u << R8};
    p->chosen = PPN_NO_EQUATION;
    const TcIsaStmt *s;
    if (arm < v->code_len) {
        p->body = g->t->body_of[arm];
        walk(&w, p, (uint32_t)arm);
        s = p->code;
        free(p);
        return s;
    }
    if (arm >= waiting_arm(v, 0u)) {
        /* the answer goes to the call's register */
        const uint32_t c = (uint32_t)(arm - waiting_arm(v, 0u));
        const uint32_t dst = v->code[c].dst;
        p->body = g->t->body_of[c];
        if (is_live(live_at(g, c + 1u), g->width, dst)) {
            uint8_t x = word_at(&w, p, register_type(&w, p, dst), 0u, -1);
            p->values[x].reg = R_ANSWER;
            p->given[PPN_MAX_ARITY] = x;
            hold(&w, p, dst, x, false);
        }
        walk(&w, p, c + 1u);
        s = p->code;
        free(p);
        return s;
    }
    const uint64_t choices = v->code_len + v->head_len;
    const uint32_t e = arm < choices ? PPN_NO_EQUATION : (uint32_t)((arm - choices) / CHOICES);
    const Choice choice = arm < choices ? CHOICE_OPEN : (Choice)((arm - choices) % CHOICES);
    const uint32_t h = arm < choices ? (uint32_t)(arm - v->code_len) : g->t->head_of[e];
    for (uint32_t i = 0u; i < v->heads[h].arity; i++)
        if (g->im->reads[h] >> i & 1u) {
            const bool there = i < PPN_REGISTER_ARGUMENTS;
            p->given[i] = word_at(&w, p, g->t->params[(size_t)h * PPN_MAX_ARITY + i],
                                  PPN_REGION_STATE, there ? -1 : arg_at(i));
            p->values[p->given[i]].reg = there ? argument_register[i] : 0u;
        }
    p->pinned = 0;
    memcpy(p->args, p->given, sizeof(p->args));
    p->keeps = true;
    if (e == PPN_NO_EQUATION && g->loops[h]) {
        s = loop_arm(g, &w, p, h);
    } else {
        if (e == PPN_NO_EQUATION) {
            const TcIsaStmt *owed = owe(g, h);
            if (owed)
                (void)frame(&w, p);
            put(&w, p, owed);
            begin_call(&w, p, h);
        } else {
            p->refuted = choice == CHOICE_REFUTED;
            p->chosen_in_state = choice == CHOICE_MADE;
            p->entered = choice == CHOICE_ENTERED;
            choose(&w, p, h, e - v->heads[h].first_equation, false);
        }
        s = p->code;
    }
    free(p);
    return s;
}

/* The codes that a way from code c goes on at in its arm; how many. */
static uint32_t ways_from(const Gen *g, size_t c, uint32_t *ways) {
    const PpnCode *code = &g->v->code[c];
    uint32_t n = 0u;
    if (code->kind == PPN_ASK)
        return 0u;
    if (falls_through(code) && code->kind != PPN_CALL)
        ways[n++] = (uint32_t)c + 1u;
    if (can_jump(code) && code->kind != PPN_PROTECT)
        ways[n++] = code->target;
    if (g->absent && g->absent[c] != PPN_NO_TARGET &&
        (code->kind == PPN_FAIL || (code->kind == PPN_MATCH && code->target == PPN_NO_TARGET &&
                                    can_mismatch(g->v, code))))
        ways[n++] = g->absent[c];
    return n;
}

/* A last call that goes on here can make the arm begin again as well as what
 * is ahead in its own body can. */
static void find_restarts(Gen *g) {
    const PpnView *v = g->v;
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t c = v->code_len; c-- > 0u;) {
            const uint32_t body = g->t->body_of[c];
            if (body == UINT32_MAX)
                continue;
            const PpnCode *code = &v->code[c];
            Ahead *a = &g->ahead[c];
            uint32_t ways[3], n = ways_from(g, c, ways);
            bool returns = a->returns || (code->kind == PPN_TAIL_CALL && !g->loops[code->callee] &&
                                          goes_on_with(g, code->callee) && g->restarts[code->callee]);
            for (uint32_t i = 0u; i < n; i++)
                returns = returns || g->ahead[ways[i]].returns;
            const uint32_t h = body < v->equation_len ? g->t->head_of[body] : UINT32_MAX;
            changed |= returns != a->returns || (returns && h != UINT32_MAX && !g->restarts[h]);
            a->returns = returns;
            if (returns && h != UINT32_MAX)
                g->restarts[h] = true;
        }
    }
}

/* What lies ahead of each code; false where a way goes back, or a path builds
 * more than an address can span. */
static bool survey(Gen *g) {
    const PpnView *v = g->v;
    const uint32_t many = 1u << 20;
    for (size_t o = 0u; o < v->match_op_len; o++)
        if (v->match_ops[o].kind == PPN_MATCH_EXPR && v->match_ops[o].length > g->longest)
            g->longest = v->match_ops[o].length;
    for (size_t e = 0u; e < v->equation_len; e++)
        g->ahead[v->equations[e].first_code].ways++;
    for (size_t c = v->code_len; c-- > 0u;) {
        if (g->t->body_of[c] == UINT32_MAX)
            continue;
        const PpnCode *code = &v->code[c];
        Ahead *a = &g->ahead[c];
        uint64_t size = 1u, bytes = 0u, own = 0u;
        uint32_t ways[3], n = ways_from(g, c, ways), checks = 0u;
        for (uint32_t o = 0u; code->kind == PPN_MATCH && o < code->op_count; o++)
            checks += v->match_ops[code->first_op + o].kind != PPN_MATCH_BIND;
        a->returns = code->kind == PPN_CALL || code->kind == PPN_BUILD || code->kind == PPN_EXTEND ||
            (v->open && (code->kind == PPN_MATCH || code->kind == PPN_BINARY ||
                         code->kind == PPN_BRANCH_BINARY));
        for (uint32_t i = 0u; i < n; i++) {
            if (ways[i] <= c || ways[i] >= v->code_len)
                return false;
            Ahead *to = &g->ahead[ways[i]];
            /* Behind a check that has failed most of what follows is known. */
            to->ways += i > 0u && checks > 1u ? 2u : 1u;
            size += to->size + (i > 0u && checks > 1u ? (checks - 1u) * (to->size < 8u ? to->size : 8u) : 0u);
            bytes = to->bytes > bytes ? to->bytes : bytes;
            a->returns |= to->returns;
        }
        if (code->kind == PPN_BUILD || code->kind == PPN_EXTEND)
            own = 8u * ((uint64_t)code->argc + 1u);
        if (code->kind == PPN_CALL || can_ask(code))
            g->ahead[c + 1u].ways++;
        if (can_ask(code) && can_jump(code)) {
            if (code->target <= c || code->target >= v->code_len)
                return false;
            g->ahead[code->target].ways++;
        }
        a->size = size < many ? (uint32_t)size : many;
        if (bytes + own > INT32_MAX / 4)
            return false;
        a->bytes = (uint32_t)(bytes + own);
        if (a->bytes / 8u > g->im->block_words)
            g->im->block_words = a->bytes / 8u;
    }
    for (size_t h = 0u; h < v->head_len; h++) {
        uint32_t size = 0u;
        for (uint32_t k = v->heads[h].equation_count; k-- > 0u;) {
            uint32_t e = v->heads[h].first_equation + k;
            size += v->equations[e].op_count + g->ahead[v->equations[e].first_code].size;
            g->choices[e].size = size = size < many ? size : many;
        }
    }
    return true;
}

/* The arms of the dispatch, numbers ascending, as a balanced tree of compares
 * on R_PC; a number that no arm has declines. */
static const TcIsaStmt *dispatch_tree(Gen *g, const uint32_t *ids,
                                      const TcIsaStmt *const *arms, size_t n) {
    Builder *b = g->b;
    if (n <= 3u) {
        const TcIsaStmt *d = decline(g);
        for (size_t i = n; i-- > 0u;)
            d = seq(b, cmp_imm(b, TISA_CMP_EQ, R1, R_PC, ids[i]), when(b, R1, arms[i], d));
        return d;
    }
    size_t mid = n / 2u;
    return seq(b, cmp_imm(b, TISA_CMP_ULT, R1, R_PC, ids[mid]),
               when(b, R1, dispatch_tree(g, ids, arms, mid),
                    dispatch_tree(g, ids + mid, arms + mid, n - mid)));
}

/* Every arm that some way goes to, from the root on, and the dispatch among
 * them. */
static const TcIsaStmt *lower_arms(Gen *g) {
    const size_t count = arm_count(g->v);
    const TcIsaStmt **lowered = calloc(count + 1u, sizeof(*lowered));
    if (!lowered)
        g->b->failed = true;
    (void)to_arm(g, g->v->root_code);
#ifdef CETTA_PREPARED_SCALAR_SLOTS
    for (uint32_t h = 0u; h < g->v->head_len; h++)
        (void)to_arm(g, call_arm(g->v, h));
#endif
    for (size_t i = 0u; i < g->arm_len && !g->b->failed; i++)
        lowered[g->arms[i]] = lower_arm(g, g->arms[i]);
    const TcIsaStmt *dispatch = NULL;
    if (!g->b->failed) {
        size_t n = 0u;
        for (size_t arm = 0u; arm < count; arm++)
            if (g->wanted[arm]) {
                lowered[n] = lowered[arm];
                g->arms[n++] = (uint32_t)arm;
            }
        dispatch = dispatch_tree(g, g->arms, lowered, n);
    }
    free(lowered);
    return dispatch;
}

/* What an arm can begin with goes to its registers, or, where the run rests
 * before one, to the state. */
static const TcIsaStmt *between_arms(Builder *b, bool rests) {
    static const struct { uint8_t reg; int32_t at; } words[] = {
        {R_PC, PPN_STATE_PC}, {R_FRAME, PPN_STATE_FRAME}, {R_ANSWER, PPN_STATE_VALUE}};
    const TcIsaStmt *s = NULL;
    for (uint32_t i = 0u; i < 3u + PPN_REGISTER_ARGUMENTS; i++) {
        uint8_t reg = i < 3u ? words[i].reg : argument_register[i - 3u];
        int32_t at = i < 3u ? words[i].at : arg_at(i - 3u);
        s = seq(b, s, rests ? store(b, PPN_REGION_STATE, R_STATE, at, reg)
                            : load(b, PPN_REGION_STATE, reg, R_STATE, at));
    }
    return s;
}

/* The words that any heap has: enough for a path that builds, as long as that
 * is not more than the least heap there is. */
static uint32_t least_heap(const PpnImage *im) {
    size_t words = im->block_words + im->slack_words;
    return words < PPN_LEAST_HEAP ? (uint32_t)words : PPN_LEAST_HEAP;
}

static bool generate(PpnImage *im, const PpnView *v, const Types *t,
                     const bool *calls, uint32_t width, char *why, size_t why_size) {
    Builder b = {0};
    const size_t arms = arm_count(v);
    Gen g = {.b = &b, .v = v, .t = t, .im = im, .absent = im->absent, .calls = calls,
             .frame_bytes = 8u * (PPN_FRAME_HEADER + width + (im->absent ? 2u : 0u)),
             .width = width,
             .ahead = calloc(v->code_len + 1u, sizeof(*g.ahead)),
             .choices = calloc(v->equation_len + 1u, sizeof(*g.choices)),
             .loops = calloc(v->head_len + 1u, sizeof(*g.loops)),
             .restarts = calloc(v->head_len + 1u, sizeof(*g.restarts)),
             .wanted = calloc(arms + 1u, sizeof(*g.wanted)),
             .arms = calloc(arms + 1u, sizeof(*g.arms))};
    for (size_t h = 0u; h < v->head_len; h++)
        g.owes = g.owes || v->heads[h].range != PPN_CLASS_ANY ||
            v->heads[h].range_from_parameter;
    im->frame_bytes = g.frame_bytes;
    const TcIsaStmt *dispatch = NULL;
    if (g.ahead && g.choices && g.loops && g.restarts && g.wanted && g.arms &&
        arms < UINT32_MAX && survey(&g) && find_loops(&g)) {
        find_restarts(&g);
        for (size_t o = 0u; o < v->match_op_len; o++)
            if (v->match_ops[o].kind == PPN_MATCH_EXPR)
                im->slack_words = g.longest + 1u;
        im->waiting_arms = waiting_arm(v, 0u);
        for (size_t c = 0u; c < v->code_len; c++)
            im->awaited[c] = v->code[c].dst;
        for (uint32_t h = 0u; h < v->head_len; h++)
            for (uint32_t i = 0u; i < v->heads[h].arity; i++)
                if (reads_argument(&g, h, i)) {
                    im->reads[h] |= 1u << i;
                    if (t->params[(size_t)h * PPN_MAX_ARITY + i] == PPN_TYPE_TERM)
                        im->terms[h] |= 1u << i;
                }
        dispatch = lower_arms(&g);
    }
    free(g.ahead);
    free(g.choices);
    free(g.loops);
    free(g.restarts);
    free(g.wanted);
    free(g.arms);
    const TcIsaStmt *root = !dispatch ? NULL :
        seq(&b, base(&b, R_FRAMES, PPN_REGION_FRAMES),
        seq(&b, base(&b, R_STATE, PPN_REGION_STATE),
        seq(&b, between_arms(&b, false),
               funded(&b, 1u, dispatch, seq(&b, between_arms(&b, true),
                                            leave(&b, PPN_CODE_YIELD))))));
    TcIsaProgram *p = &im->entry;
    memset(p, 0, sizeof *p);
    p->name = "prepared_pure_native";
    p->nregions = 3u;
    p->regions[0] = (TcIsaRegionDecl){.region_id = PPN_REGION_FRAMES, .mode = TISA_CAP_RW,
                                      .min_byte_len = g.frame_bytes, .align_bytes = 8u,
                                      .name = "frames"};
    p->regions[1] = (TcIsaRegionDecl){.region_id = PPN_REGION_STATE, .mode = TISA_CAP_RW,
                                      .min_byte_len = im->state_len,
                                      .align_bytes = 8u, .name = "state"};
    p->regions[2] = (TcIsaRegionDecl){.region_id = PPN_REGION_HEAP, .mode = TISA_CAP_RW,
                                      .min_byte_len = 8u * least_heap(im), .align_bytes = 8u,
                                      .name = "heap"};
    bool ok = false;
    if (b.failed || !root) {
        snprintf(why, why_size, "the program could not be lowered");
    } else {
        p->root = root;
        ok = tisa_x86_compile(p, &im->code, why, why_size);
        p->root = NULL;
    }
    tisa_arena_free(&b);
    return ok;
}

#ifdef CETTA_PREPARED_TERM_LOANS
/* A loan can move through native registers and scalar checks. Opening a
 * term, comparing its contents or building one needs the heap format. */
static bool transports_expressions(const PpnView *v) {
    for (size_t h = 0u; h < v->head_len; h++) {
        const PpnHead *head = &v->heads[h];
        if (head->range_from_parameter &&
            (head->range_parameter >= head->arity ||
             head->classes[head->range_parameter] == PPN_CLASS_ANY))
            return false;
    }
    for (size_t e = 0u; e < v->equation_len; e++) {
        const PpnEquation *eq = &v->equations[e];
        if (eq->guarded && !ppn_comparison(eq->guard.op, eq->guard.truth).order)
            return false;
    }
    for (size_t i = 0u; i < v->match_op_len; i++) {
        const PpnMatchOp *match = &v->match_ops[i];
        if (match->kind != PPN_MATCH_BIND && match->kind != PPN_MATCH_ATOM)
            return false;
        if (match->kind == PPN_MATCH_ATOM &&
            match->literal.literal_type == PPN_TYPE_TERM &&
            !ppn_word_is_symbol((uint64_t)match->literal.value))
            return false;
    }
    for (size_t i = 0u; i < v->code_len; i++) {
        const PpnCode *code = &v->code[i];
        switch ((PpnKind)code->kind) {
        case PPN_BINARY:
        case PPN_BRANCH_BINARY:
            if (code->op > PPN_GE || code->op == PPN_SAME || code->op == PPN_SAME_TYPED ||
                code->hosted)
                return false;
            break;
        case PPN_MOVE:
        case PPN_MATCH:
        case PPN_BRANCH:
        case PPN_JUMP:
        case PPN_CALL:
        case PPN_TAIL_CALL:
        case PPN_RETURN:
        case PPN_FAIL:
        case PPN_DECLINE:
        case PPN_PROTECT:
        case PPN_RELEASE:
        case PPN_OF_CLASS:
            break;
        default:
            return false;
        }
    }
    return true;
}
#endif

/* What only a collection reads. */
static void collector_free(PpnImage *im) {
    free(im->body_types);
    free(im->body_of);
    free(im->live);
    free(im->absent);
    free(im->reads);
    free(im->terms);
    free(im->awaited);
    free(im->head_of);
    im->body_types = NULL;
    im->live = NULL;
    im->body_of = im->absent = im->reads = im->terms = im->awaited = im->head_of = NULL;
}

/* What the code asks the host and where the answers go. */
static bool note_questions(PpnImage *im, const PpnView *v, const Types *t) {
    size_t places = v->match_op_len;
    bool some = false;
    for (size_t c = 0u; c < v->code_len; c++)
        some |= can_ask(&v->code[c]);
    if (!some)
        return true;
    im->ask = v->ask;
    im->asker = v->asker;
    im->questions = calloc(v->code_len, sizeof(*im->questions));
    im->places = calloc(places + v->code_len, sizeof(*im->places));
    if (!im->ask || !im->questions || !im->places || places + v->code_len > UINT32_MAX)
        return false;
    for (size_t c = 0u; c < v->code_len; c++) {
        const PpnCode *code = &v->code[c];
        const uint32_t body = t->body_of[c];
        if (!can_ask(code) || body == UINT32_MAX)
            continue;
        im->questions[c] = (Question){.number = code->callee,
                                      .target = can_jump(code) ? code->target : PPN_NO_TARGET};
        if (code->kind == PPN_BINARY) {
            im->questions[c].first = (uint32_t)places;
            im->questions[c].count = 1u;
            im->places[places++] = (AnswerPlace){
                .reg = code->dst, .type = operand_type(t, body, (PpnOperand){.reg = code->dst})};
        } else if (code->kind == PPN_ASK) {
            im->questions[c].first = code->first_op;
            im->questions[c].count = code->op_count;
            for (uint32_t k = code->first_op; k < code->first_op + code->op_count; k++) {
                const PpnMatchOp *op = &v->match_ops[k];
                if (op->kind != PPN_MATCH_BIND || op->source >= PPN_MATCH_REGISTERS)
                    return false;
                im->places[k] = (AnswerPlace){op->source, op->operand,
                    operand_type(t, body, (PpnOperand){.reg = op->operand})};
            }
        }
    }
    return true;
}

PpnImage *ppn_compile(const PpnView *v, char *why, size_t why_size) {
    if (!v || v->code_len == 0u || v->root_code >= v->code_len ||
        v->root_arguments > PPN_MAX_ARITY || v->piece_results > PPN_MAX_ARITY) {
        snprintf(why, why_size, "no code");
        return NULL;
    }
    uint32_t width = v->root_registers;
    for (size_t e = 0u; e < v->equation_len; e++) {
        const PpnEquation *eq = &v->equations[e];
        if (eq->registers > width)
            width = eq->registers;
        for (uint32_t i = 0u; v->open && i < eq->op_count; i++)
            if (eq->guarded || v->match_ops[eq->first_op + i].kind != PPN_MATCH_BIND) {
                snprintf(why, why_size, "a head that looks at a loan");
                return NULL;
            }
    }
    for (size_t h = 0u; h < v->head_len; h++)
        if (v->heads[h].arity > PPN_MAX_ARITY) {
            snprintf(why, why_size, "a head of more than %u arguments", PPN_MAX_ARITY);
            return NULL;
        }
    bool protects = false;
    for (size_t c = 0u; c < v->code_len && !protects && !v->none_declines; c++)
        protects = v->code[c].kind == PPN_PROTECT || v->code[c].kind == PPN_RELEASE;
    if (protects && v->open) {
        /* a block that looks at a loan begins again */
        snprintf(why, why_size, "a protected key beside loans");
        return NULL;
    }
    if (width > (uint32_t)(INT32_MAX / 8) - PPN_FRAME_HEADER - 2u) {
        snprintf(why, why_size, "frame size exceeds t-ISA displacement");
        return NULL;
    }
    if (width == 0u)
        width = 1u;
    size_t bodies = v->equation_len + 1u;
    Types t = {
        .view = v, .width = width,
        .params = calloc(v->head_len * PPN_MAX_ARITY + 1u, sizeof(PpnType)),
        .results = calloc(v->head_len + 1u, sizeof(PpnType)),
        .regs = calloc(bodies * width, sizeof(PpnType)),
        .body_of = calloc(v->code_len + 1u, sizeof(uint32_t)),
        .head_of = calloc(v->equation_len + 1u, sizeof(uint32_t)),
        .enters = calloc(v->head_len + 1u, sizeof(bool)),
    };
    uint32_t *own_body = malloc((v->code_len + 1u) * sizeof(*own_body));
    PpnImage *im = calloc(1u, sizeof(*im));
    bool *calls = protects ? calloc(v->code_len + 1u, sizeof(*calls)) : NULL;
    if (im) {
        im->live_words = (width + 63u) / 64u;
        im->live = calloc((v->code_len + 1u) * im->live_words, sizeof(*im->live));
        im->absent = protects ? calloc(v->code_len + 1u, sizeof(*im->absent)) : NULL;
        im->reads = calloc(v->head_len + 1u, sizeof(*im->reads));
        im->terms = calloc(v->head_len + 1u, sizeof(*im->terms));
        im->awaited = calloc(v->code_len + 1u, sizeof(*im->awaited));
        im->head_len = v->head_len;
    }
    bool ok = im && im->live && im->reads && im->terms && im->awaited && t.params && t.results && t.regs &&
        t.body_of && t.head_of && t.enters && own_body && (!protects || (im->absent && calls));
    if (!ok)
        snprintf(why, why_size, "out of memory");
    if (ok && !(ok = assign_bodies(v, t.body_of)))
        snprintf(why, why_size, "code shared by two bodies, or out of range");
    if (ok && protects && !(ok = find_absent(v, im->absent, calls)))
        snprintf(why, why_size, "protected keys that do not nest");
    if (ok)
        find_live(v, t.body_of, im->absent, width, im->live, im->live_words);
    if (ok) {
        assign_heads(v, t.head_of);
        memcpy(own_body, t.body_of, v->code_len * sizeof(*own_body));
        for (size_t c = 0u; c < v->code_len; c++)
            if (own_body[c] < v->equation_len && is_unmatched_equation(&t, own_body[c]))
                t.body_of[c] = UINT32_MAX;
    }
    if (ok && !(ok = infer(&t) && enter_unmatched(&t, own_body)))
        snprintf(why, why_size, "register types do not settle");
    ok = ok && check_types(&t, why, why_size);
    if (ok) {
        im->root_code = v->root_code;
        im->root_registers = v->root_registers;
        im->root_argument_base = v->root_argument_base;
        im->root_arguments = v->root_arguments;
        im->piece_results = v->piece_results;
        im->state_len = PPN_STATE_PREFIX + PPN_POSITION_BYTES * v->piece_results;
        im->root_type = t.results[v->head_len];
        for (uint32_t i = 0u; i < v->root_arguments; i++)
            im->argument_types[i] =
                t.regs[(size_t)v->equation_len * width + v->root_argument_base + i];
        im->width = width;
        im->code_len = v->code_len;
        if (v->constants.len && !heap_reserve(&im->heap, v->constants.len)) {
            snprintf(why, why_size, "out of memory");
            ok = false;
        }
        if (ok && v->constants.len)
            memcpy(im->heap.words, v->constants.words, 8u * v->constants.len);
        im->heap.len = im->constant_words = v->constants.len;
        im->open = v->open;
        if (ok && !(ok = note_questions(im, v, &t)))
            snprintf(why, why_size, "questions that nobody answers, or out of memory");
        if (v->piece_results == 1u && !v->piece_bytes)
            im->capture_prefix = v->capture_prefix;
        im->most_bytes = v->most_bytes;
        ok = ok && generate(im, v, &t, calls, width, why, why_size);
        if (ok) {
#ifdef CETTA_PREPARED_SCALAR_SLOTS
            im->tail_arities = v->head_len ? malloc(v->head_len * sizeof(*im->tail_arities)) : NULL;
            if (im->tail_arities) {
                for (size_t h = 0u; h < v->head_len; h++)
                    im->tail_arities[h] = (uint8_t)v->heads[h].arity;
                im->tail_entry_count = v->head_len;
                im->tail_parameters = t.params;
                im->tail_results = t.results;
                t.params = NULL;
                t.results = NULL;
            }
#endif
#ifdef CETTA_PREPARED_TERM_LOANS
            im->transports_expressions = transports_expressions(v);
#endif
            if (may_grow_heap(im)) {
                /* the collector reads the types the code was lowered by */
                im->body_types = t.regs;
                im->body_of = t.body_of;
                im->head_of = t.head_of;
                t.regs = NULL;
                t.body_of = NULL;
                t.head_of = NULL;
            } else {
                collector_free(im);
            }
        }
    }
    free(t.params);
    free(t.results);
    free(t.regs);
    free(t.body_of);
    free(t.head_of);
    free(t.enters);
    free(own_body);
    free(calls);
    if (!ok) {
        ppn_free(im);
        return NULL;
    }
    return im;
}

void ppn_free(PpnImage *im) {
    if (!im)
        return;
    tisa_x86_free(&im->code);
    free(im->frames);
    free(im->state);
    free(im->questions);
    free(im->places);
    ppn_heap_free(&im->heap);
    collector_free(im);
#ifdef CETTA_PREPARED_SCALAR_SLOTS
    free(im->tail_arities);
    free(im->tail_parameters);
    free(im->tail_results);
#endif
    free(im);
}

void ppn_rest(PpnImage *im) {
    enum { MOST = 1u << 18, LEAST_WORDS = 512u };
    if (im->frames_len > MOST) {
        free(im->frames);
        im->frames = NULL;
        im->frames_len = 0u;
    }
    if (8u * im->heap.cap > MOST && im->constant_words + LEAST_WORDS < im->heap.cap / 2u) {
        size_t cap = im->constant_words + LEAST_WORDS;
        uint64_t *words = realloc(im->heap.words, 8u * cap);
        if (words) {
            im->heap.words = words;
            im->heap.cap = cap;
        }
        im->heap.len = im->constant_words;
    }
}

uint64_t ppn_turns(const PpnImage *im) {
    return im ? im->turns : 0u;
}

bool ppn_marked(const PpnImage *im, unsigned position) {
    return im && im->state && position < PPN_MARK_SLOTS &&
           ((const uint64_t *)im->state)[PPN_STATE_MARK / 8u + position];
}

bool ppn_overflowed(const PpnImage *im) {
    return im && im->overflowed;
}

const char *ppn_declined(const PpnImage *im) {
    return im && im->declined ? im->declined : "";
}

PpnType ppn_argument_type(const PpnImage *im, uint32_t i) {
    return im && i < im->root_arguments ? im->argument_types[i] : PPN_TYPE_UNKNOWN;
}

#ifdef CETTA_PREPARED_SCALAR_SLOTS
PpnType ppn_head_argument_type(const PpnImage *im, uint32_t head, uint32_t i) {
    return im && head < im->tail_entry_count && i < im->tail_arities[head]
        ? im->tail_parameters[(size_t)head * PPN_MAX_ARITY + i] : PPN_TYPE_UNKNOWN;
}
#endif

#ifdef CETTA_PREPARED_TERM_LOANS
bool ppn_borrow_argument(const PpnImage *im, uint32_t head, uint32_t i, uint64_t *word_out) {
    PpnType type = head == PPN_ROOT_ENTRY ? ppn_argument_type(im, i)
#ifdef CETTA_PREPARED_SCALAR_SLOTS
        : ppn_head_argument_type(im, head, i);
#else
        : PPN_TYPE_UNKNOWN;
#endif
    if (!im || !im->transports_expressions || type != PPN_TYPE_TERM)
        return false;
    *word_out = (uint64_t)i << 3u | PPN_WORD_BORROWED_ARGUMENT;
    return true;
}

#endif

/* ---- the heap ------------------------------------------------------------ */

static bool heap_reserve(PpnHeap *heap, size_t words) {
    if (words <= heap->cap)
        return true;
    size_t cap = heap->cap ? heap->cap : PPN_LEAST_HEAP;
    while (cap < words) {
        if (cap > ((size_t)1u << 31))
            return false;
        cap *= 2u;
    }
    uint64_t *grown = realloc(heap->words, cap * sizeof(*grown));
    if (!grown)
        return false;
    heap->words = grown;
    heap->cap = cap;
    return true;
}

bool ppn_heap_expression(PpnHeap *heap, uint32_t len, const uint64_t *elements,
                         uint64_t *word_out) {
    if (!heap || !heap_reserve(heap, heap->len + len + 1u))
        return false;
    uint64_t *record = heap->words + heap->len;
    record[0] = len;
    if (len > 0u)
        memcpy(record + 1, elements, 8u * (size_t)len);
    *word_out = (uint64_t)(8u * heap->len) | PPN_WORD_EXPRESSION;
    heap->len += (size_t)len + 1u;
    return true;
}

bool ppn_heap_read(const PpnHeap *heap, uint64_t word, uint32_t *len_out,
                   const uint64_t **elements_out) {
    if (!heap || !ppn_word_is_expression(word))
        return false;
    size_t at = (size_t)((word - PPN_WORD_EXPRESSION) / 8u);
    if (at >= heap->len || at + 1u + heap->words[at] > heap->len)
        return false;
    *len_out = (uint32_t)heap->words[at];
    *elements_out = heap->words + at + 1u;
    return true;
}

bool ppn_heap_float(PpnHeap *heap, double value, uint64_t *word_out) {
    if (!heap || !heap_reserve(heap, heap->len + 2u))
        return false;
    uint64_t *record = heap->words + heap->len;
    record[0] = PPN_RECORD_FLOAT;
    memcpy(record + 1, &value, sizeof(value));
    *word_out = (uint64_t)(8u * heap->len) | PPN_WORD_EXPRESSION;
    heap->len += 2u;
    return true;
}

bool ppn_heap_floating(const PpnHeap *heap, uint64_t word, double *value_out) {
    const size_t at = (size_t)(word / 8u);
    if (!heap || !ppn_word_is_expression(word) || at + 2u > heap->len ||
        heap->words[at] != PPN_RECORD_FLOAT)
        return false;
    memcpy(value_out, &heap->words[at + 1u], sizeof(*value_out));
    return true;
}

bool ppn_heap_loan(PpnHeap *heap, uint64_t number, uint64_t *word_out) {
    const uint64_t record[2] = {0u, number << 1u};
    if (!ppn_heap_expression(heap, 2u, record, word_out))
        return false;
    *word_out |= PPN_WORD_LOAN;
    return true;
}

uint64_t ppn_heap_lent(const PpnHeap *heap, uint64_t word) {
    return heap->words[word / 8u + 2u] >> 1u;
}

void ppn_heap_open(PpnHeap *heap, uint64_t loan, uint64_t expression) {
    heap->words[loan / 8u + 1u] = expression;
}

void ppn_heap_free(PpnHeap *heap) {
    if (!heap)
        return;
    free(heap->words);
    memset(heap, 0, sizeof(*heap));
}

void ppn_limit(PpnImage *im, size_t heap, size_t frames) {
    im->most_heap = heap;
    im->most_frames = frames;
}

PpnHeap *ppn_begin(PpnImage *im) {
    if (!im)
        return NULL;
    ppn_limit(im, 0u, 0u);
    im->heap.len = im->constant_words;
    return &im->heap;
}

/* ---- collection ---------------------------------------------------------- */

#define PPN_FORWARDED (UINT64_C(1) << 63)

/* The words behind a record's header, and how many of them are terms. */
static size_t record_words(uint64_t header) {
    return header == PPN_RECORD_FLOAT ? 1u : (size_t)header;
}
static size_t record_terms(uint64_t header) {
    return header == PPN_RECORD_FLOAT ? 0u : (size_t)header;
}

/* *slot's record, moved from `from` to `to` once (its old header then
 * names where); constants stay. */
static void forward(uint64_t *slot, PpnHeap *from, PpnHeap *to, size_t constants, bool lends) {
    uint64_t word = *slot, tag = word & 7u;
    if (tag != PPN_WORD_EXPRESSION && !(lends && tag == PPN_WORD_LOAN))
        return;
    size_t at = (size_t)(word / 8u);
    if (at < constants)
        return;
    uint64_t header = from->words[at];
    if (header & PPN_FORWARDED) {
        *slot = 8u * (header & ~PPN_FORWARDED) | tag;
        return;
    }
    size_t moved = to->len;
    memcpy(to->words + moved, from->words + at, 8u * (record_words(header) + 1u));
    to->len += record_words(header) + 1u;
    from->words[at] = PPN_FORWARDED | moved;
    *slot = 8u * moved | tag;
}

enum { PPN_LEAST_ROOM = 8192 };
/* How often a run may collect for little: with what is kept near its limit. */
enum { PPN_TIGHT_COLLECTIONS = 64 };

/* Of `have` bytes of a region a run sees no more than the program allows, and
 * the call: so what an earlier run has left makes no difference
 * (CallCapacity.Policy.warm_cold). */
static size_t allowed(const PpnImage *im, size_t have, size_t call) {
    size_t most = im->most_bytes && im->most_bytes < have ? im->most_bytes : have;
    return (call && call < most ? call : most) & ~(size_t)7u;
}

/* A copying collection of the heap at an arm's start, where every value a
 * run still needs is in a frame's register or in the state: what the arm
 * begins with; then the frames from the current one back to the root, each
 * read as the body it runs (the current one from the arm's code, a caller from
 * the code behind its call) and those of its term registers forwarded that the
 * code from there on reads, but not the one that the callee's answer goes to,
 * unless what follows an absent answer reads its old value; then the copied
 * records' elements.  The heap then has room for twice what survived and one
 * path's records, and more the more frames there are, since the next collection
 * looks at all of them again; but no less than PPN_LEAST_ROOM words, so that a
 * run with little to keep hardly ever collects.
 * False if there is no memory, or if the run may not have what survived and
 * `next` bytes more, or if it has done nothing but collect for a while. */
static bool collect(PpnImage *im, void *context, uint64_t next) {
    uint64_t *state = (uint64_t *)im->state;
    /* EXTEND makes a fresh record whose open field is seen only by
     * the root result. No input, sibling or waiting frame can refer
     * to it. Detach both ends together before forwarding any root. */
    if (im->capture_prefix && state[PPN_STATE_PREFIX / 8u]) {
        size_t field = (state[PPN_STATE_LAST / 8u] + state[PPN_STATE_FIELD / 8u]) / 8u;
        if (field < im->heap.len &&
            im->capture_prefix(context, &im->heap, state[PPN_STATE_PREFIX / 8u], field)) {
            state[PPN_STATE_PREFIX / 8u] = 0u;
            state[PPN_STATE_LAST / 8u] = 0u;
        }
    }
    PpnHeap to = {0};
    if (!im->live || !heap_reserve(&to, im->heap.len))
        return false;
    memcpy(to.words, im->heap.words, 8u * im->constant_words);
    to.len = im->constant_words;
    for (uint32_t i = 0; i < im->piece_results; ++i) {
        uint64_t *place = state + i * (PPN_POSITION_BYTES / 8u);
        if (place[PPN_STATE_PREFIX / 8u]) {
            forward(&place[PPN_STATE_PREFIX / 8u], &im->heap, &to, im->constant_words, false);
            forward(&place[PPN_STATE_LAST / 8u], &im->heap, &to, im->constant_words, false);
        }
    }
    /* The current activation: an arm that begins with a call has its arguments
     * in the state, and nothing of its frame is read yet; one that has waited
     * for an answer has that in the state. */
    const bool lends = im->open != NULL;
    uint64_t arm = state[PPN_STATE_PC / 8u];
    uint64_t frame = state[PPN_STATE_FRAME / 8u];
    bool answered = false; /* what is read where the call has no answer is not */
    bool ok = frame + im->frame_bytes <= im->frames_len;
    if (arm >= im->waiting_arms) {
        size_t c = (size_t)(arm - im->waiting_arms);
        uint32_t reg = im->awaited[c];
        answered = true;
        if (im->live[(c + 1u) * im->live_words + reg / 64u] >> reg % 64u & 1u &&
            im->body_types[(size_t)im->body_of[c] * im->width + reg] == PPN_TYPE_TERM)
            forward(&state[PPN_STATE_VALUE / 8u], &im->heap, &to, im->constant_words, lends);
    } else if (arm >= im->code_len) {
        size_t head = (size_t)(arm - im->code_len);
        if (head >= im->head_len)
            head = im->head_of[(head - im->head_len) / CHOICES];
        for (uint32_t i = 0u; i < PPN_MAX_ARITY; i++)
            if (im->terms[head] >> i & 1u)
                forward(&state[PPN_STATE_ARGS / 8u + i], &im->heap, &to, im->constant_words, lends);
    }
    for (bool current = true; ok; current = false) {
        uint64_t *words = (uint64_t *)(im->frames + frame);
        if (!current)
            arm = words[PPN_FRAME_WAITS / 8u];
        const bool waits = arm >= im->waiting_arms;
        if (waits || arm < im->code_len) {
            const size_t c = (size_t)(waits ? arm - im->waiting_arms : arm);
            const uint32_t own = waits ? im->awaited[c] : UINT32_MAX;
            const uint64_t *live = im->live + (c + waits) * im->live_words;
            const uint64_t *lacking = waits && !(current && answered) && im->absent &&
                im->absent[c] != PPN_NO_TARGET
                ? im->live + (size_t)im->absent[c] * im->live_words : NULL;
            for (uint32_t w = 0u; w < im->live_words; w++) {
                uint64_t set = live[w] & ~(own / 64u == w ? UINT64_C(1) << own % 64u : 0u);
                for (set |= lacking ? lacking[w] : 0u; set; set &= set - 1u) {
                    uint32_t r = 64u * w + (uint32_t)__builtin_ctzll(set);
                    if (im->body_types[(size_t)im->body_of[c] * im->width + r] == PPN_TYPE_TERM)
                        forward(&words[PPN_FRAME_HEADER + r], &im->heap, &to, im->constant_words,
                                lends);
                }
            }
        } else {
            ok = current; /* a frame below has made a call */
        }
        if (frame == 0u)
            break;
        frame -= im->frame_bytes;
    }
    if (!ok) {
        free(to.words);
        return false;
    }
    for (size_t at = im->constant_words; at < to.len; at += record_words(to.words[at]) + 1u)
        for (uint64_t k = 0u; k < record_terms(to.words[at]); k++)
            forward(&to.words[at + 1u + k], &im->heap, &to, im->constant_words, im->open != NULL);
    const size_t most = allowed(im, SIZE_MAX, im->most_heap), kept = 8u * to.len;
    size_t room = 2u * to.len + im->block_words + im->slack_words + 512u +
        (size_t)state[PPN_STATE_FRAME / 8u] / 32u;
    room = room < PPN_LEAST_ROOM ? PPN_LEAST_ROOM : room;
    const bool tight = kept <= most && most - kept < kept / 8u;
    im->tight += tight;
    if (kept > most || next > most - kept || im->tight > PPN_TIGHT_COLLECTIONS ||
        !(heap_reserve(&to, room) || heap_reserve(&to, to.len + (size_t)next / 8u))) {
        free(to.words);
        return false;
    }
    ppn_heap_free(&im->heap);
    im->heap = to;
    state[PPN_STATE_HEAP_TOP / 8u] = 8u * to.len;
    return true;
}

/* ---- runs ---------------------------------------------------------------- */

const uint64_t *ppn_finish_piece(PpnImage *im, uint64_t *results, uint32_t count) {
    if (!im || !im->state || !results || !count || count != im->piece_results)
        return NULL;
    uint64_t *state = (uint64_t *)im->state;
    bool filled = false;
    for (uint32_t i = 0; i < count; ++i) {
        uint64_t *place = state + i * (PPN_POSITION_BYTES / 8u);
        if (!place[PPN_STATE_LAST / 8u])
            continue;
        size_t at = (place[PPN_STATE_LAST / 8u] + place[PPN_STATE_FIELD / 8u]) / 8u;
        if (at >= im->heap.len)
            return NULL;
        im->heap.words[at] = results[i];
        results[i] = place[PPN_STATE_PREFIX / 8u];
        place[PPN_STATE_LAST / 8u] = 0;
        filled = true;
    }
    return filled ? state + PPN_STATE_ARGS / 8u : NULL;
}

/* Preserve the callee's tuple. Its components may be shared terms. */
static bool finish_answer(PpnImage *im, PpnType type, uint64_t *value) {
    uint64_t *state = (uint64_t *)im->state;
    for (uint32_t i = 0; i < im->piece_results; ++i) {
        if (!state[(PPN_STATE_PREFIX + i * PPN_POSITION_BYTES) / 8u])
            continue;
        if (type != PPN_TYPE_TERM)
            return false;
        if (im->piece_results == 1)
            return ppn_finish_piece(im, value, 1) != NULL;
        const uint64_t *tuple;
        uint32_t n;
        if (!ppn_heap_read(&im->heap, *value, &n, &tuple) || n != im->piece_results)
            return false;
        if (8u * (im->heap.len + n + 1u) > allowed(im, SIZE_MAX, im->most_heap))
            return false;
        uint64_t results[PPN_MAX_ARITY];
        memcpy(results, tuple, n * sizeof(*tuple));
        return ppn_finish_piece(im, results, n) &&
               ppn_heap_expression(&im->heap, n, results, value);
    }
    return true;
}

/* The host answers the question that the code has stopped at; the run goes on at
 * the arm behind it, or where it goes on without an answer. */
static PpnAsked answer_question(PpnImage *im) {
    uint64_t *state = (uint64_t *)im->state;
    const size_t c = (size_t)state[PPN_STATE_SCRATCH / 8u];
    const Question *question = &im->questions[c];
    uint64_t results[PPN_MATCH_REGISTERS];
    const PpnAsked answer = im->ask(im->asker, &im->heap, question->number,
                                    state + PPN_STATE_ARGS / 8u, results);
    if (answer == PPN_ASKED_FOUND) {
        uint64_t *words = (uint64_t *)(im->frames + state[PPN_STATE_FRAME / 8u]);
        for (uint32_t k = 0u; k < question->count; k++) {
            const AnswerPlace *place = &im->places[question->first + k];
            uint64_t word = results[place->word];
            if (place->type != PPN_TYPE_TERM) {
                if (!(place->type == PPN_TYPE_INT ? ppn_word_is_int(word) : ppn_word_is_bool(word)))
                    return PPN_ASKED_DECLINED;
                word = place->type == PPN_TYPE_INT ? (uint64_t)ppn_word_int(word)
                                                   : ppn_word_bool(word);
            }
            words[PPN_FRAME_HEADER + place->reg] = word;
        }
        state[PPN_STATE_PC / 8u] = c + 1u;
    } else if (question->target == PPN_NO_TARGET) {
        return PPN_ASKED_DECLINED;
    } else {
        state[PPN_STATE_PC / 8u] = question->target;
    }
    return answer;
}

/* Whether the run can go on in the regions that it had: what the host has put into the
 * heap stands there, too, with room for what an arm builds, and no collection is due. */
static bool stays_in_regions(const PpnImage *im, const TcIsaRuntimeFrame *f) {
    return f->s2_ptr == (uint64_t)(uintptr_t)im->heap.words &&
        8u * (im->heap.len + im->slack_words) <= f->s2_len &&
        im->heap.len <= im->heap.cap - im->heap.cap / 8u;
}

/* The slice of turns pays for a question, too.  False when it is used up. */
static bool fund_question(PpnImage *im, TcIsaRuntimeFrame *f) {
    enum { TURNS = 1024u };
    if (f->fuel_budget <= f->fuel_used + TURNS)
        return false;
    im->turns += f->fuel_used;
    f->fuel_budget -= f->fuel_used + TURNS;
    f->fuel_used = 0u;
    return true;
}

#ifdef CETTA_PREPARED_SCALAR_SLOTS
static PpnRunResult ppn_run_entry(PpnImage *im, uint32_t head, const uint64_t *arguments,
#else
PpnRunResult ppn_run(PpnImage *im, const uint64_t *arguments,
#endif
                     uint32_t argument_count, bool (*poll)(void *),
                     void *poll_context, uint64_t *value_out,
                     PpnType *type_out) {
    if (!im)
        return PPN_RUN_DECLINED;
#ifdef CETTA_PREPARED_SCALAR_SLOTS
    bool tail = head != PPN_ROOT_ENTRY;
    if (tail ? (head >= im->tail_entry_count || argument_count != im->tail_arities[head])
             : argument_count != im->root_arguments)
        return PPN_RUN_DECLINED;
    uint32_t root_registers = tail ? im->width : im->root_registers;
#else
    if (argument_count != im->root_arguments)
        return PPN_RUN_DECLINED;
    uint32_t root_registers = im->root_registers;
#endif
    im->declined = NULL;
    im->overflowed = false;
    im->turns = 0u;
    im->tight = 0u;
    size_t root_bytes = (size_t)8u * (PPN_FRAME_HEADER + root_registers);
    size_t want = im->frame_bytes * 64u;
    if (want < root_bytes)
        want = root_bytes;
    if (im->frames_len < want) {
        uint8_t *frames = realloc(im->frames, want);
        if (!frames) {
            im->declined = "no memory for the frames";
            return PPN_RUN_DECLINED;
        }
        im->frames = frames;
        im->frames_len = want;
    }
    if (!im->state) {
        im->state = calloc(1u, im->state_len);
        if (!im->state)
            return PPN_RUN_DECLINED;
    }
    /* The root's frame: its registers clear, the entry arguments above its
     * locals. */
    memset(im->frames, 0, root_bytes);
    uint64_t *frame = (uint64_t *)im->frames;
    uint64_t *state = (uint64_t *)im->state;
#ifdef CETTA_PREPARED_SCALAR_SLOTS
    if (tail) {
        for (uint32_t i = 0u; i < argument_count; i++)
            state[PPN_STATE_ARGS / 8u + i] = arguments[i];
        state[PPN_STATE_PC / 8u] = im->code_len + head;
    } else
#endif
    {
        for (uint32_t i = 0u; i < argument_count; i++)
            frame[PPN_FRAME_HEADER + im->root_argument_base + i] = arguments[i];
        state[PPN_STATE_PC / 8u] = im->root_code;
    }
    state[PPN_STATE_FRAME / 8u] = 0u;
    state[PPN_STATE_NEAREST / 8u] = PPN_NONE;
    memset(state + PPN_STATE_MARK / 8u, 0, PPN_MARK_SLOTS * sizeof(*state));
    if (im->piece_results)
        memset(state + PPN_STATE_PREFIX / 8u, 0, im->piece_results * PPN_POSITION_BYTES);
    state[PPN_STATE_HEAP_TOP / 8u] = 8u * im->heap.len;
    /* A cancellation already pending wins, as before the register code's
     * first step. */
    if (poll && poll(poll_context))
        return PPN_RUN_INTERRUPTED;
    if (may_grow_heap(im) && !heap_reserve(&im->heap, im->heap.len + 512u))
        return PPN_RUN_DECLINED;
    TcIsaLayout known = {0};
    TcIsaRuntimeFrame f;
    memset(&f, 0, sizeof f);
    const uint64_t slice = ppn_slice() + UINT64_C(1); /* one turn that goes on, and a slice */
    for (bool asked = false;;) {
        /* Behind the last record there is room for the longest pattern. */
        const size_t slack = 8u * im->slack_words;
        if (8u * im->heap.len + slack > allowed(im, SIZE_MAX, im->most_heap) &&
            !collect(im, poll_context, slack)) {
            im->declined = "the heap may not grow that far";
            return PPN_RUN_DECLINED;
        }
        if (!heap_reserve(&im->heap, im->heap.len + im->slack_words))
            return PPN_RUN_DECLINED;
        uint64_t regs[TISA_NUM_VREGS] = {0};
        f.s0_ptr = (uint64_t)(uintptr_t)im->frames;
        f.s0_len = allowed(im, im->frames_len, im->most_frames);
        f.s1_ptr = (uint64_t)(uintptr_t)im->state;
        f.s1_len = im->state_len;
        f.s2_ptr = (uint64_t)(uintptr_t)im->heap.words;
        f.s2_len = allowed(im, 8u * im->heap.cap, im->most_heap);
        f.fuel_budget = slice;
        f.fuel_used = 0u;
        regs[0] = (uint64_t)(uintptr_t)&f;
        TcIsaOutcome outcome = tisa_x86_run_again(&im->entry, &im->code, &f, regs, &known);
        im->heap.len = (size_t)(state[PPN_STATE_HEAP_TOP / 8u] / 8u);
        PpnAsked answered = PPN_ASKED_NONE;
        /* After a question the run goes on in the same regions, unless these have to
         * change or the slice is used up. */
        while (outcome == TISA_OUTCOME_FIRED && f.ret_val == PPN_CODE_ASK &&
               (answered = answer_question(im)) != PPN_ASKED_DECLINED &&
               stays_in_regions(im, &f) && fund_question(im, &f)) {
            state[PPN_STATE_HEAP_TOP / 8u] = 8u * im->heap.len;
            outcome = tisa_x86_run_on(&im->code, &f, regs);
            im->heap.len = (size_t)(state[PPN_STATE_HEAP_TOP / 8u] / 8u);
        }
        im->turns += f.fuel_used;
        if (outcome == TISA_OUTCOME_OVERFLOW) {
            im->declined = "signed arithmetic overflowed 64-bit word";
            im->overflowed = true;
            return PPN_RUN_DECLINED;
        }
        if (outcome != TISA_OUTCOME_FIRED) {
            im->declined = "the native code stopped short (a region bound or fuel)";
            return PPN_RUN_DECLINED;
        }
        switch (f.ret_val) {
        case PPN_CODE_PIECE:
            *value_out = 0; /* prefixes become readable together in ppn_finish_piece */
            *type_out = PPN_TYPE_TERM;
            return PPN_RUN_PIECE;
        case PPN_CODE_ANSWER:
            *value_out = state[PPN_STATE_VALUE / 8u];
#ifdef CETTA_PREPARED_SCALAR_SLOTS
            *type_out = tail ? im->tail_results[head] : im->root_type;
#else
            *type_out = im->root_type;
#endif
            if (im->piece_results && !finish_answer(im, *type_out, value_out))
                return PPN_RUN_DECLINED;
            return PPN_RUN_ANSWER;
        case PPN_CODE_EMPTY:
            return PPN_RUN_EMPTY;
        case PPN_CODE_ROOM: {
            if (allowed(im, 2u * im->frames_len, im->most_frames) == f.s0_len ||
                im->frames_len > (size_t)1u << 30) {
                im->declined = "the frames may not grow that far";
                return PPN_RUN_DECLINED;
            }
            uint8_t *frames = realloc(im->frames, im->frames_len * 2u);
            if (!frames)
                return PPN_RUN_DECLINED;
            im->frames = frames;
            im->frames_len *= 2u;
            break;
        }
        case PPN_CODE_HEAP:
            if (!collect(im, poll_context, state[PPN_STATE_SCRATCH / 8u])) {
                im->declined = "the heap could not be collected";
                return PPN_RUN_DECLINED;
            }
            break;
        case PPN_CODE_YIELD:
            if (poll && poll(poll_context))
                return PPN_RUN_INTERRUPTED;
            break;
        case PPN_CODE_ASK:
            if (answered == PPN_ASKED_DECLINED) {
                im->declined = "the host answers a question in its own way";
                return PPN_RUN_DECLINED;
            }
            /* The records of the answer stand behind the others. */
            state[PPN_STATE_HEAP_TOP / 8u] = 8u * im->heap.len;
            if (im->heap.len > im->heap.cap - im->heap.cap / 8u &&
                !collect(im, poll_context, 8u * im->slack_words)) {
                im->declined = "the heap could not be collected";
                return PPN_RUN_DECLINED;
            }
            if (poll && poll(poll_context))
                return PPN_RUN_INTERRUPTED;
            break;
        case PPN_CODE_OPEN: {
            /* The host fills the heap.  When there is little room left, a
             * collection comes first, and the block asks once more. */
            asked = !asked && im->heap.len > im->heap.cap - im->heap.cap / 8u;
            if (asked) {
                if (collect(im, poll_context, 8u * im->slack_words))
                    break;
                im->declined = "the heap could not be collected";
                return PPN_RUN_DECLINED;
            }
            uint64_t loan = state[PPN_STATE_SCRATCH / 8u], word = 0u;
            if (!im->open(poll_context, &im->heap, ppn_heap_lent(&im->heap, loan), &word)) {
                im->declined = "the code looks at a term that the host keeps to itself";
                return PPN_RUN_DECLINED;
            }
            ppn_heap_open(&im->heap, loan, word);
            state[PPN_STATE_HEAP_TOP / 8u] = 8u * im->heap.len;
            break;
        }
        case PPN_CODE_DECLINE:
            im->declined = "the program declined (as the register code would, or a value left the fragment)";
            return PPN_RUN_DECLINED;
        default:
            im->declined = "the run returned an unknown code";
            return PPN_RUN_DECLINED;
        }
    }
}

#ifdef CETTA_PREPARED_SCALAR_SLOTS
PpnRunResult ppn_run(PpnImage *im, const uint64_t *arguments,
                     uint32_t argument_count, bool (*poll)(void *), void *context,
                     uint64_t *value_out, PpnType *type_out) {
    return ppn_run_entry(im, PPN_ROOT_ENTRY, arguments, argument_count,
                         poll, context, value_out, type_out);
}

PpnRunResult ppn_run_tail(PpnImage *im, uint32_t head, const uint64_t *arguments,
                          uint32_t argument_count, bool (*poll)(void *), void *context,
                          uint64_t *value_out, PpnType *type_out) {
    return ppn_run_entry(im, head, arguments, argument_count, poll, context, value_out, type_out);
}
#endif
