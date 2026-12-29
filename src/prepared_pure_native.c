/* A prepared pure program's register code lowered to t-ISA and emitted by
 * the in-house x86 emitter (prepared_pure_native.h).
 *
 * The native program keeps each activation's registers as words in the
 * `frames` region: a frame is its return code index, the register its
 * caller's value goes to, its caller's frame offset, the value class its
 * activation owes at return, then the registers.
 * The `state` region holds the code index to run, the current and next free
 * frame offsets, the answer, the heap's next free offset, the arguments a
 * call stages for its callee and the match registers.  Expressions live in
 * the `heap` region as records (prepared_pure_native.h).  A dispatch loop
 * runs one basic block of the register code per turn: a call pushes a frame
 * and enters its callee's head, a tail call enters it in the same frame, a
 * return pops back to the code after the call.  A head is entered by
 * selecting its equation as the register code does: the one equation whose
 * patterns and scalar guard admit the arguments, or none, where the register
 * code declines.  Integers are words; an operation whose exact result is not
 * a word declines, and the register code computes it.  t-ISA has no divide: a
 * remainder by a literal multiplies by the divisor's invariant reciprocal;
 * one by a computed divisor stays on the register code.  A register keeps
 * the representation of its type, an integer or truth value as such or a
 * term word, and a value converts where it meets another type; one outside
 * the type it converts to declines.
 * Every SLICE turns the run returns so the host can poll.  When the frames
 * region is full a call returns so the host can grow it, and a call is its
 * own block, so the run resumes at the call; a block that builds checks the
 * heap's room for all its records before it starts, and returns there
 * likewise. */
#include "prepared_pure_native.h"

#include "../native/tcalc/tisa/tisa_ref.h"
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
    /* return code, return register, caller, the class the activation owes
     * at return (PpnClass) */
    PPN_FRAME_HEADER = 4u,
    PPN_FRAME_OWED = 24,
    PPN_STATE_PC = 0, PPN_STATE_FRAME = 8, PPN_STATE_TOP = 16,
    PPN_STATE_VALUE = 24, PPN_STATE_SCRATCH = 32, PPN_STATE_HEAP_TOP = 40,
    PPN_STATE_COUNT = 48, PPN_STATE_CHOSEN = 56, PPN_STATE_MARK = 64,
    PPN_STATE_ARGS = PPN_STATE_MARK + 8 * PPN_MARK_SLOTS,
    PPN_STATE_MATCH = PPN_STATE_ARGS + 8 * PPN_MAX_ARITY,
    PPN_STATE_PREFIX = PPN_STATE_MATCH + 8 * PPN_MATCH_REGISTERS,
    PPN_STATE_LAST = PPN_STATE_PREFIX + 8,
    PPN_STATE_FIELD = PPN_STATE_LAST + 8,
    PPN_POSITION_BYTES = PPN_STATE_FIELD + 8 - PPN_STATE_PREFIX,
    PPN_SLICE = 1u << 20,
};
#define PPN_ROOT_RETURN UINT64_C(0xFFFFFFFF)

/* The run's codes, in ret_val. */
enum { PPN_CODE_ANSWER = 0, PPN_CODE_EMPTY, PPN_CODE_DECLINE, PPN_CODE_ROOM,
       PPN_CODE_YIELD, PPN_CODE_HEAP, PPN_CODE_OPEN, PPN_CODE_PIECE };

/* t-ISA registers. */
enum { R1 = 1, R2, R3, R4, R_PC, R_GO, R_I, R_N, R_FRAME, R_STATE, R_FRAMES };

struct PpnImage {
    TcIsaProgram program;
    TcIsaX86 code;
    TcIsaStmt **chunks;
    size_t chunk_len, chunk_used;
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
    PpnCapturePrefix *capture_prefix;
    size_t most_bytes, most_heap, most_frames; /* 0: no limit of its own */
    /* What the collector reads: each body's register types, the body of
     * each code index, the registers that are still read from there on, as
     * a set of live_words words, and the most heap words one block builds. */
    PpnType *body_types;
    uint32_t *body_of;
    uint64_t *live;
    uint32_t width, live_words;
#ifdef CETTA_PREPARED_TERM_LOANS
    bool transports_expressions;
#endif
    size_t code_len;
    size_t block_words;
    const char *declined;  /* why the last run declined */
    uint64_t turns;        /* of the last run */
};

static bool heap_reserve(PpnHeap *heap, size_t words);

/* ---- statements ---------------------------------------------------------- */

typedef struct {
    PpnImage *image;
    bool failed;
} Builder;

static TcIsaStmt *node(Builder *b) {
    PpnImage *im = b->image;
    enum { CHUNK = 1024 };
    if (b->failed)
        return NULL;
    if (im->chunk_len == 0u || im->chunk_used == CHUNK) {
        TcIsaStmt **chunks = realloc(im->chunks, sizeof(*chunks) * (im->chunk_len + 1u));
        TcIsaStmt *chunk = chunks ? calloc(CHUNK, sizeof(*chunk)) : NULL;
        if (!chunk) {
            if (chunks)
                im->chunks = chunks;
            b->failed = true;
            return NULL;
        }
        im->chunks = chunks;
        im->chunks[im->chunk_len++] = chunk;
        im->chunk_used = 0u;
    }
    return &im->chunks[im->chunk_len - 1u][im->chunk_used++];
}

static const TcIsaStmt *instr(Builder *b, TcIsaInstr ins) {
    TcIsaStmt *s = node(b);
    if (!s)
        return NULL;
    s->kind = TISA_CTRL_INSTR;
    s->u.instr = ins;
    return s;
}

static const TcIsaStmt *seq(Builder *b, const TcIsaStmt *x, const TcIsaStmt *y) {
    if (!x)
        return y;
    if (!y)
        return x;
    TcIsaStmt *s = node(b);
    if (!s)
        return NULL;
    s->kind = TISA_CTRL_SEQ;
    s->u.seq.first = x;
    s->u.seq.second = y;
    return s;
}

static const TcIsaStmt *when(Builder *b, uint8_t cond, const TcIsaStmt *then_b,
                             const TcIsaStmt *else_b) {
    TcIsaStmt *s = node(b);
    if (!s)
        return NULL;
    s->kind = TISA_CTRL_IF;
    s->u.if_cond.cond_reg = cond;
    s->u.if_cond.then_branch = then_b;
    s->u.if_cond.else_branch = else_b;
    return s;
}

static const TcIsaStmt *leave(Builder *b, uint64_t code) {
    TcIsaStmt *r = node(b);
    if (!r)
        return NULL;
    r->kind = TISA_CTRL_RETURN;
    r->u.ret.outcome = TISA_OUTCOME_FIRED;
    r->u.ret.ret_reg = R1;
    return seq(b, instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_U64,
                                        .dst = R1, .imm64 = code}), r);
}

static const TcIsaStmt *imm(Builder *b, uint8_t dst, uint64_t value) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_U64,
                                 .dst = dst, .imm64 = value});
}

static const TcIsaStmt *imm_bool(Builder *b, uint8_t dst, bool value) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_IMM, .ty = TISA_TYPE_BOOL,
                                 .dst = dst, .imm64 = value ? 1u : 0u});
}

static const TcIsaStmt *mov(Builder *b, uint8_t dst, uint8_t src) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_MOV, .ty = TISA_TYPE_U64,
                                 .dst = dst, .src1 = src});
}

static const TcIsaStmt *bin(Builder *b, TcIsaBinOp op, TcIsaValType ty,
                            uint8_t dst, uint8_t x, uint8_t y) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_BIN, .subop = (uint8_t)op,
                                 .ty = ty, .dst = dst, .src1 = x, .src2 = y});
}

static const TcIsaStmt *shift(Builder *b, TcIsaShiftOp op, uint8_t dst,
                              uint8_t src, uint8_t by) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_SHIFT, .subop = (uint8_t)op,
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
    return instr(b, (TcIsaInstr){.op = TISA_OP_SELECT, .ty = TISA_TYPE_U64,
                                 .dst = dst, .src3 = cond, .src1 = if_true,
                                 .src2 = if_false});
}

static const TcIsaStmt *cmp(Builder *b, TcIsaCmpCond cond, uint8_t dst,
                            uint8_t x, uint8_t y) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)cond,
                                 .ty = TISA_TYPE_U64, .dst = dst, .src1 = x,
                                 .src2 = y});
}

static const TcIsaStmt *cmp_imm(Builder *b, TcIsaCmpCond cond, uint8_t dst,
                                uint8_t x, uint64_t k) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_CMP, .subop = (uint8_t)cond,
                                 .ty = TISA_TYPE_U64, .dst = dst, .src1 = x,
                                 .bit_width = 1u, .imm64 = k});
}

static const TcIsaStmt *base(Builder *b, uint8_t dst, uint8_t region) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_PTR,
                                 .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                                 .dst = dst, .src1 = TISA_V0,
                                 .disp32 = (int32_t)(16u * region)});
}

static const TcIsaStmt *length(Builder *b, uint8_t dst, uint8_t region) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64,
                                 .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                                 .dst = dst, .src1 = TISA_V0,
                                 .disp32 = (int32_t)(16u * region + 8u)});
}

static const TcIsaStmt *fuel_used(Builder *b, uint8_t dst) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64,
                                 .subop = TISA_MEM_U64, .region_id = TISA_REGION_FRAME,
                                 .dst = dst, .src1 = TISA_V0,
                                 .disp32 = (int32_t)offsetof(TcIsaRuntimeFrame, fuel_used)});
}

static const TcIsaStmt *addr(Builder *b, uint8_t region, uint8_t dst,
                             uint8_t base_reg, uint8_t index, int32_t disp) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_ADDR, .ty = TISA_TYPE_PTR,
                                 .region_id = region, .dst = dst, .src1 = base_reg,
                                 .src2 = index, .scale_lg2 = 0u, .disp32 = disp});
}

static const TcIsaStmt *load(Builder *b, uint8_t region, uint8_t dst,
                             uint8_t ptr, int32_t disp) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_LOAD, .ty = TISA_TYPE_U64,
                                 .subop = TISA_MEM_U64, .region_id = region,
                                 .dst = dst, .src1 = ptr, .disp32 = disp});
}

static const TcIsaStmt *store(Builder *b, uint8_t region, uint8_t ptr,
                              int32_t disp, uint8_t value) {
    return instr(b, (TcIsaInstr){.op = TISA_OP_STORE, .ty = TISA_TYPE_U64,
                                 .subop = TISA_MEM_U64, .region_id = region,
                                 .src1 = ptr, .src2 = value, .disp32 = disp});
}

/* A Bool register's value as a word. */
static const TcIsaStmt *word_of_bool(Builder *b, uint8_t dst, uint8_t cond,
                                     uint8_t one, uint8_t zero) {
    return seq(b, seq(b, imm(b, one, 1u), imm(b, zero, 0u)),
               pick(b, dst, cond, one, zero));
}

/* flag := whether the low three bits of x are `tag`. */
static const TcIsaStmt *has_tag(Builder *b, uint8_t flag, uint8_t x, uint64_t tag) {
    return seq(b, shl(b, flag, x, 61u),
           seq(b, shru(b, flag, flag, 61u), cmp_imm(b, TISA_CMP_EQ, flag, flag, tag)));
}

/* x := |x| as an unsigned word (the magnitude of INT64_MIN is 2^63); uses
 * flag and scratch. */
static const TcIsaStmt *magnitude(Builder *b, uint8_t x, uint8_t flag,
                                  uint8_t scratch) {
    return seq(b, cmp_imm(b, TISA_CMP_SLT, flag, x, 0u),
           seq(b, imm(b, scratch, 0u),
           seq(b, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, scratch, scratch, x),
               pick(b, x, flag, scratch, x))));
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

static bool falls_through(const PpnCode *code) {
    return !code->returns && code->kind != PPN_JUMP && code->kind != PPN_TAIL_CALL &&
        code->kind != PPN_RETURN && code->kind != PPN_FAIL && code->kind != PPN_DECLINE;
}
static bool can_jump(const PpnCode *code) {
    return code->kind == PPN_BRANCH || code->kind == PPN_BRANCH_BINARY ||
        code->kind == PPN_JUMP || (code->kind == PPN_MATCH && code->target != PPN_NO_TARGET);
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
 * set is for the work. */
static void find_live(const PpnView *v, const uint32_t *body_of, uint32_t width,
                      uint64_t *live, uint32_t words) {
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
            uint32_t op_count = code->kind == PPN_MATCH ? code->op_count : 0u;
            if (code->kind == PPN_MOVE || code->kind == PPN_BINARY || code->kind == PPN_BUILD ||
                code->kind == PPN_CALL)
                dead_register(now, width, code->dst);
            for (uint32_t k = 0u; k < op_count; k++)
                if (ops[k].kind == PPN_MATCH_BIND)
                    dead_register(now, width, ops[k].operand);
            for (uint32_t w = 0u; can_jump(code) && w < words; w++)
                now[w] |= live[(size_t)code->target * words + w];
            for (uint32_t k = 0u; k < op_count; k++)
                if (ops[k].kind == PPN_MATCH_SAME)
                    live_operand(now, width, (PpnOperand){.reg = ops[k].operand});
            if (code->kind == PPN_BUILD || code->kind == PPN_EXTEND ||
                code->kind == PPN_CALL || code->kind == PPN_TAIL_CALL) {
                for (uint32_t i = 0u; i < code->argc; i++)
                    live_operand(now, width, v->args[code->first_arg + i]);
            } else if (code->kind != PPN_JUMP && code->kind != PPN_FAIL &&
                       code->kind != PPN_DECLINE && code->kind != PPN_MARK)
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
                value = op_is_comparison(code->op) ? PPN_TYPE_BOOL : PPN_TYPE_INT;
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
            ok = a != PPN_TYPE_UNKNOWN;
            break;
        case PPN_BINARY:
        case PPN_BRANCH_BINARY:
            ok = a != PPN_TYPE_UNKNOWN && b2 != PPN_TYPE_UNKNOWN;
            if (code->kind == PPN_BRANCH_BINARY)
                ok = ok && op_is_comparison(code->op);
            if (code->op == PPN_SAME_TYPED)
                ok = ok && a == b2 && a != PPN_TYPE_TERM;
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
            (operand_type(t, (uint32_t)e, eq->guard_a) == PPN_TYPE_UNKNOWN ||
             operand_type(t, (uint32_t)e, eq->guard_b) == PPN_TYPE_UNKNOWN)) {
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

typedef struct {
    Builder *b;
    const PpnView *v;
    const Types *t;
    bool *leader;
    uint32_t frame_bytes;
    uint32_t body;        /* the body being lowered */
    uint32_t restart;     /* where the block that is lowered begins */
    uint32_t width;       /* registers per frame */
    bool owes;            /* some typed head owes a class at return */
    bool in_self_tail;    /* lowering inside an admitted self-tail loop */
} Gen;

static int32_t reg_disp(uint32_t reg) {
    return (int32_t)(8u * (PPN_FRAME_HEADER + reg));
}

static const TcIsaStmt *frame_pointer(Gen *g) {
    /* Every live frame offset satisfies R_FRAME + frame_bytes <= s0_len:
     * ppn_run sizes frames >= max(64*frame_bytes, root_bytes) for frame 0,
     * PPN_CALL checks top + frame_bytes <= s0_len before advancing R_FRAME,
     * PPN_TAIL_CALL reuses R_FRAME, and answer() pops to a live caller frame.
     * Forming R4 at +S then stepping back -S establishes F_ROOM = S in tisa_x86. */
    Builder *b = g->b;
    int32_t s = (int32_t)g->frame_bytes;
    if (g->in_self_tail) {
        /* Inside an admitted self-tail loop R_FRAME holds the loop index;
         * the active frame offset is saved in PPN_STATE_FRAME. */
        return seq(b, load(b, PPN_REGION_STATE, R_PC, R_STATE, PPN_STATE_FRAME),
               seq(b, addr(b, PPN_REGION_FRAMES, R4, R_FRAMES, R_PC, s),
                   addr(b, PPN_REGION_FRAMES, R4, R4, 0xFFu, -s)));
    }
    return seq(b, addr(b, PPN_REGION_FRAMES, R4, R_FRAMES, R_FRAME, s),
               addr(b, PPN_REGION_FRAMES, R4, R4, 0xFFu, -s));
}

static const TcIsaStmt *decline(Gen *g) {
    return leave(g->b, PPN_CODE_DECLINE);
}

/* dst, a value of type `from`, := the same value as type `to`; a value
 * outside `to` declines.  Integers and truth values meet only in terms.
 * Uses scratch. */
static const TcIsaStmt *convert(Gen *g, uint8_t dst, PpnType from, PpnType to,
                                uint8_t scratch) {
    Builder *b = g->b;
    if (from == to)
        return NULL;
    if (to == PPN_TYPE_TERM && from == PPN_TYPE_INT)
        /* in [-2^62, 2^62) iff dst + 2^62 < 2^63 as unsigned words */
        return seq(b, imm(b, scratch, UINT64_C(1) << 62),
               seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, scratch, dst, scratch),
               seq(b, cmp_imm(b, TISA_CMP_ULT, scratch, scratch, UINT64_C(1) << 63),
               seq(b, when(b, scratch, NULL, decline(g)), shl(b, dst, dst, 1u)))));
    if (to == PPN_TYPE_TERM && from == PPN_TYPE_BOOL)
        return seq(b, shl(b, dst, dst, 3u),
               seq(b, imm(b, scratch, PPN_WORD_BOOL),
                   bin(b, TISA_BIN_OR, TISA_TYPE_U64, dst, dst, scratch)));
    if (to == PPN_TYPE_INT && from == PPN_TYPE_TERM)
        return seq(b, shl(b, scratch, dst, 63u),
               seq(b, cmp_imm(b, TISA_CMP_EQ, scratch, scratch, 0u),
               seq(b, when(b, scratch, NULL, decline(g)), shrs(b, dst, dst, 1u))));
    if (to == PPN_TYPE_BOOL && from == PPN_TYPE_TERM)
        return seq(b, has_tag(b, scratch, dst, PPN_WORD_BOOL),
               seq(b, when(b, scratch, NULL, decline(g)), shru(b, dst, dst, 3u)));
    b->failed = true;
    return NULL;
}

/* Decline unless x, a value of type `have`, is of class `cls`, as HE's
 * cast reads it: an integer is a Number, a truth value a Bool, and a term
 * word one of those by its tag.  Uses flag and scratch. */
static const TcIsaStmt *class_check(Gen *g, uint8_t x, PpnType have, uint8_t cls,
                                    uint8_t flag, uint8_t scratch) {
    Builder *b = g->b;
    if (cls == PPN_CLASS_ANY)
        return NULL;
    if (have == PPN_TYPE_INT)
        return cls == PPN_CLASS_BOOL ? decline(g) : NULL;
    if (have == PPN_TYPE_BOOL)
        return cls == PPN_CLASS_NUMBER ? decline(g) : NULL;
    if (have != PPN_TYPE_TERM) {
        b->failed = true;
        return NULL;
    }
    const TcIsaStmt *is_int = seq(b, shl(b, flag, x, 63u),
                                  cmp_imm(b, TISA_CMP_EQ, flag, flag, 0u));
    if (cls == PPN_CLASS_NUMBER)
        return seq(b, is_int, when(b, flag, NULL, decline(g)));
    const TcIsaStmt *is_bool = seq(b, has_tag(b, scratch, x, PPN_WORD_BOOL),
                                   when(b, scratch, NULL, decline(g)));
    if (cls == PPN_CLASS_BOOL)
        return is_bool;
    return seq(b, is_int, when(b, flag, NULL, is_bool));
}

/* dst := the class (NUMBER or BOOL) of x, a value of type `have` already
 * known to have one.  Uses flag and scratch. */
static const TcIsaStmt *class_of(Gen *g, uint8_t dst, uint8_t x, PpnType have,
                                 uint8_t flag, uint8_t scratch) {
    Builder *b = g->b;
    if (have != PPN_TYPE_TERM)
        return imm(b, dst, have == PPN_TYPE_BOOL ? PPN_CLASS_BOOL : PPN_CLASS_NUMBER);
    return seq(b, shl(b, flag, x, 63u),
           seq(b, cmp_imm(b, TISA_CMP_EQ, flag, flag, 0u),
           seq(b, imm(b, dst, PPN_CLASS_NUMBER),
           seq(b, imm(b, scratch, PPN_CLASS_BOOL),
               pick(b, dst, flag, dst, scratch)))));
}

/* dst := the operand as type `want`.  R4 holds the current frame. */
static const TcIsaStmt *value(Gen *g, uint8_t dst, PpnOperand o, PpnType want,
                              uint8_t scratch) {
    Builder *b = g->b;
    PpnType have = operand_type(g->t, g->body, o);
    if (o.literal) {
        uint64_t word = (uint64_t)o.value;
        if (have != want && want == PPN_TYPE_TERM) {
            if (have == PPN_TYPE_INT && !ppn_word_from_int(o.value, &word))
                return decline(g);
            if (have == PPN_TYPE_BOOL)
                word = ppn_word_from_bool(o.value != 0);
            return imm(b, dst, word);
        }
        if (have != want) {
            b->failed = true;
            return NULL;
        }
        return imm(b, dst, word);
    }
    return seq(b, load(b, PPN_REGION_FRAMES, dst, R4, reg_disp(o.reg)),
               convert(g, dst, have, want, scratch));
}

/* dst := the operand in its own type's representation. */
static const TcIsaStmt *operand(Gen *g, uint8_t dst, PpnOperand o) {
    return value(g, dst, o, operand_type(g->t, g->body, o), R_PC);
}

/* Register `reg` of the current frame := src, a value of type `have`. */
static const TcIsaStmt *set_register(Gen *g, uint32_t reg, uint8_t src,
                                     PpnType have, uint8_t scratch) {
    PpnType want = operand_type(g->t, g->body, (PpnOperand){.reg = reg});
    return seq(g->b, convert(g, src, have, want, scratch),
               store(g->b, PPN_REGION_FRAMES, R4, reg_disp(reg), src));
}

/* Uses R3. */
static const TcIsaStmt *set_mark(Gen *g, uint8_t position) {
    return seq(g->b, imm(g->b, R3, 1u),
               store(g->b, PPN_REGION_STATE, R_STATE, PPN_STATE_MARK + 8 * position, R3));
}

static const TcIsaStmt *set_pc(Gen *g, uint64_t pc) {
    return imm(g->b, R_PC, pc);
}

/* R3 := |a| mod d for d > 1 not a power of two, by Granlund and Montgomery's
 * division by an invariant: with l = ceil(log2 d) and
 * m = floor(2^64 (2^l - d) / d) + 1 (a word), t = mulhi(m, n) and
 * q = (t + ((n - t) >> 1)) >> (l - 1) is floor(n / d) for every word n.
 * mulhi is four 32-bit products.  R1 holds |a|, which the state's scratch
 * word keeps across the product; uses R1-R4 and R_PC. */
static const TcIsaStmt *remainder_by_magic(Gen *g, uint64_t d) {
    Builder *b = g->b;
    unsigned l = 64u - (unsigned)__builtin_clzll(d - 1u);
    unsigned __int128 wide = (((unsigned __int128)1 << l) - d) << 64;
    uint64_t m = (uint64_t)(wide / d) + 1u;
    uint64_t mh = m >> 32, ml = m & 0xFFFFFFFFu;
    const TcIsaStmt *s = store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_SCRATCH, R1);
    /* xl in R3, xh in R4; hh accumulates in R2, the middle sum in R_PC */
    s = seq(b, s, seq(b, shl(b, R3, R1, 32u), shru(b, R3, R3, 32u)));
    s = seq(b, s, shru(b, R4, R1, 32u));
    s = seq(b, s, seq(b, imm(b, R2, mh), bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R2, R4, R2)));
    s = seq(b, s, seq(b, imm(b, R_PC, ml),
                  seq(b, bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R_PC, R3, R_PC),
                      shru(b, R_PC, R_PC, 32u))));
    /* the two cross products, each split into the sums */
    s = seq(b, s, seq(b, imm(b, R1, ml), bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R1, R4, R1)));
    s = seq(b, s, seq(b, shl(b, R4, R1, 32u), seq(b, shru(b, R4, R4, 32u),
                  bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R_PC, R_PC, R4))));
    s = seq(b, s, seq(b, shru(b, R1, R1, 32u), bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R2, R2, R1)));
    s = seq(b, s, seq(b, imm(b, R1, mh), bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R1, R3, R1)));
    s = seq(b, s, seq(b, shl(b, R4, R1, 32u), seq(b, shru(b, R4, R4, 32u),
                  bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R_PC, R_PC, R4))));
    s = seq(b, s, seq(b, shru(b, R1, R1, 32u), bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R2, R2, R1)));
    s = seq(b, s, seq(b, shru(b, R_PC, R_PC, 32u), bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R2, R2, R_PC)));
    /* q, then n - q d */
    s = seq(b, s, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_SCRATCH));
    s = seq(b, s, seq(b, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, R3, R1, R2),
                  seq(b, shru(b, R3, R3, 1u),
                  seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R3, R3, R2),
                      shru(b, R3, R3, (uint8_t)(l - 1u))))));
    return seq(b, s, seq(b, imm(b, R4, d),
                     seq(b, bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R4, R3, R4),
                         bin(b, TISA_BIN_SUB, TISA_TYPE_U64, R3, R1, R4))));
}

/* R3 := a REM d or a FMOD d, a literal divisor: the remainder of the
 * magnitudes (a mask for a power of two), then the sign, the dividend's for
 * the remainder; for the floor modulo, a nonzero remainder of the other sign
 * than the divisor moves by the divisor.  A zero divisor declines. */
static const TcIsaStmt *modulo(Gen *g, uint8_t op, PpnOperand a, int64_t d) {
    Builder *b = g->b;
    if (d == 0)
        return decline(g);
    uint64_t magnitude_d = d < 0 ? 0u - (uint64_t)d : (uint64_t)d;
    const TcIsaStmt *s = seq(b, value(g, R1, a, PPN_TYPE_INT, R_PC),
                             magnitude(b, R1, R3, R_PC));
    if ((magnitude_d & (magnitude_d - 1u)) == 0u)
        s = seq(b, s, seq(b, imm(b, R3, magnitude_d - 1u),
                      bin(b, TISA_BIN_AND, TISA_TYPE_U64, R3, R1, R3)));
    else
        s = seq(b, s, remainder_by_magic(g, magnitude_d));
    s = seq(b, s, seq(b, frame_pointer(g), value(g, R1, a, PPN_TYPE_INT, R_PC)));
    s = seq(b, s, seq(b, cmp_imm(b, TISA_CMP_SLT, R1, R1, 0u),
                  seq(b, imm(b, R_PC, 0u),
                  seq(b, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, R_PC, R_PC, R3),
                      pick(b, R3, R1, R_PC, R3)))));
    if (op == PPN_REM)
        return s;
    /* the floor modulo: R3 nonzero and of the other sign than d */
    s = seq(b, s, seq(b, imm(b, R2, (uint64_t)d),
                  seq(b, cmp_imm(b, TISA_CMP_NE, R1, R3, 0u),
                  seq(b, bin(b, TISA_BIN_XOR, TISA_TYPE_U64, R_PC, R3, R2),
                  seq(b, cmp_imm(b, TISA_CMP_SLT, R_PC, R_PC, 0u),
                      bin(b, TISA_BIN_AND, TISA_TYPE_BOOL, R1, R1, R_PC))))));
    return seq(b, s, seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R_PC, R3, R2),
                     pick(b, R3, R1, R_PC, R3)));
}

/* If x holds a loan, x := the expression that it stands for.  Unless it is
 * open already, the host opens it, and the block begins again.  Uses flag
 * and at. */
static const TcIsaStmt *reveal(Gen *g, uint8_t x, uint8_t flag, uint8_t at) {
    Builder *b = g->b;
    if (!g->v->open)
        return NULL;
    /* in a self-tail loop the state has the frame already */
    const TcIsaStmt *ask =
        seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_SCRATCH, x),
        seq(b, imm(b, flag, g->restart),
        seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PC, flag),
        seq(b, g->in_self_tail ? NULL : store(b, PPN_REGION_STATE, R_STATE,
                                              PPN_STATE_FRAME, R_FRAME),
            leave(b, PPN_CODE_OPEN)))));
    const TcIsaStmt *read =
        seq(b, imm(b, flag, PPN_WORD_LOAN),
        seq(b, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, flag, x, flag),
        seq(b, base(b, at, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, at, at, flag, 0),
        seq(b, load(b, PPN_REGION_HEAP, flag, at, 8),
        seq(b, cmp_imm(b, TISA_CMP_EQ, at, flag, 0u),
            when(b, at, ask, mov(b, x, flag))))))));
    return seq(b, has_tag(b, flag, x, PPN_WORD_LOAN), when(b, flag, read, NULL));
}

/* R3 := whether the words in R1 and R2 are the same term; two distinct
 * expressions decline (their structures are not compared here).  Uses R_PC. */
static const TcIsaStmt *same_term(Gen *g) {
    Builder *b = g->b;
    const TcIsaStmt *both = seq(b, has_tag(b, R_PC, R1, PPN_WORD_EXPRESSION),
        when(b, R_PC, seq(b, has_tag(b, R_PC, R2, PPN_WORD_EXPRESSION),
                          when(b, R_PC, decline(g), NULL)), NULL));
    if (g->v->open)
        both = seq(b, seq(b, reveal(g, R1, R3, R_PC), reveal(g, R2, R3, R_PC)),
                   seq(b, imm_bool(b, R3, false), both));
    return seq(b, cmp(b, TISA_CMP_EQ, R3, R1, R2), when(b, R3, NULL, both));
}

/* R3 := a op b as a word (comparisons give 0/1) or Bool (as_bool);
 * arithmetic that leaves the words declines.  Uses R1, R2, R_PC. */
static const TcIsaStmt *binary(Gen *g, uint8_t op, PpnOperand a, PpnOperand b2,
                               bool as_bool) {
    Builder *b = g->b;
    if (op == PPN_SAME || op == PPN_SAME_TYPED) {
        PpnType ta = operand_type(g->t, g->body, a);
        PpnType tb = operand_type(g->t, g->body, b2);
        PpnType as = ta == tb ? ta : PPN_TYPE_TERM;
        const TcIsaStmt *s = seq(b, value(g, R1, a, as, R_PC), value(g, R2, b2, as, R_PC));
        s = seq(b, s, as == PPN_TYPE_TERM ? same_term(g)
                                          : cmp(b, TISA_CMP_EQ, R3, R1, R2));
        return as_bool ? s : seq(b, s, word_of_bool(b, R3, R3, R1, R2));
    }
    if (op == PPN_KIND_IN) {
        PpnType type = operand_type(g->t, g->body, a);
        const uint64_t kinds = (uint64_t)b2.value;
        if (!b2.literal || b2.literal_type != PPN_TYPE_INT) {
            b->failed = true;
            return NULL;
        }
        const TcIsaStmt *s;
        if (type != PPN_TYPE_TERM)
            s = imm_bool(b, R3, kinds & (type == PPN_TYPE_INT ? PPN_KIND_INT : PPN_KIND_BOOL));
        else {
            static const struct { uint8_t kind, tag; } marked[] = {
                {PPN_KIND_SYMBOL, PPN_WORD_SYMBOL}, {PPN_KIND_EXPRESSION, PPN_WORD_EXPRESSION},
                {PPN_KIND_BOOL, PPN_WORD_BOOL}};
            s = seq(b, seq(b, value(g, R1, a, PPN_TYPE_TERM, R_PC), reveal(g, R1, R2, R3)),
                    kinds & PPN_KIND_INT ? seq(b, shl(b, R3, R1, 63u),
                                               cmp_imm(b, TISA_CMP_EQ, R3, R3, 0u))
                                         : imm_bool(b, R3, false));
            for (size_t i = 0u; i < sizeof(marked) / sizeof(*marked); i++)
                if (kinds & marked[i].kind)
                    s = seq(b, s, seq(b, has_tag(b, R2, R1, marked[i].tag),
                                      bin(b, TISA_BIN_OR, TISA_TYPE_BOOL, R3, R3, R2)));
        }
        return as_bool ? s : seq(b, s, word_of_bool(b, R3, R3, R1, R2));
    }
    if (op == PPN_REM || op == PPN_FMOD) {
        if (!b2.literal || b2.literal_type != PPN_TYPE_INT) {
            /* t-ISA has no divide: a computed divisor stays on the register
             * code. */
            b->failed = true;
            return NULL;
        }
        return modulo(g, op, a, b2.value);
    }
    if (op == PPN_ADD || op == PPN_SUB) {
        const TcIsaStmt *s = seq(b, value(g, R3, a, PPN_TYPE_INT, R_PC),
                                 value(g, R2, b2, PPN_TYPE_INT, R_PC));
        return seq(b, s, bin(b, op == PPN_ADD ? TISA_BIN_SADD_CHK : TISA_BIN_SSUB_CHK,
                             TISA_TYPE_U64, R3, R3, R2));
    }
    const TcIsaStmt *s = seq(b, value(g, R1, a, PPN_TYPE_INT, R_PC),
                             value(g, R2, b2, PPN_TYPE_INT, R_PC));
    switch (op) {
    case PPN_MUL: {
        /* both factors in [-2^31, 2^31): the product is a word */
        const TcIsaStmt *range = seq(b, imm(b, R_PC, UINT64_C(1) << 31),
            seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R3, R1, R_PC),
            seq(b, cmp_imm(b, TISA_CMP_ULT, R3, R3, UINT64_C(1) << 32),
            seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R_PC, R2, R_PC),
            seq(b, cmp_imm(b, TISA_CMP_ULT, R_PC, R_PC, UINT64_C(1) << 32),
                bin(b, TISA_BIN_AND, TISA_TYPE_BOOL, R3, R3, R_PC))))));
        s = seq(b, s, range);
        s = seq(b, s, when(b, R3, NULL, decline(g)));
        return seq(b, s, bin(b, TISA_BIN_MULLO, TISA_TYPE_U64, R3, R1, R2));
    }
    default:
        break;
    }
    TcIsaCmpCond cond = TISA_CMP_EQ;
    bool swap = false;
    switch (op) {
    case PPN_EQ: cond = TISA_CMP_EQ; break;
    case PPN_LT: cond = TISA_CMP_SLT; break;
    case PPN_LE: cond = TISA_CMP_SLE; break;
    case PPN_GT: cond = TISA_CMP_SLT; swap = true; break;
    case PPN_GE: cond = TISA_CMP_SLE; swap = true; break;
    default: g->b->failed = true; return NULL;
    }
    s = seq(b, s, cmp(b, cond, R3, swap ? R2 : R1, swap ? R1 : R2));
    if (!as_bool)
        s = seq(b, s, word_of_bool(b, R3, R3, R1, R2));
    return s;
}

/* The type of a code's value (MOVE, BINARY, BUILD, CALL). */
static PpnType code_value_type(const Gen *g, const PpnCode *code) {
    switch (code->kind) {
    case PPN_MOVE:
        return operand_type(g->t, g->body, code->a);
    case PPN_BINARY:
        return op_is_comparison(code->op) ? PPN_TYPE_BOOL : PPN_TYPE_INT;
    case PPN_BUILD:
        return PPN_TYPE_TERM;
    default:
        return PPN_TYPE_UNKNOWN;
    }
}

/* The type a body answers in: its head's result, or the root's. */
static PpnType body_result_type(const Gen *g) {
    if (g->body >= g->v->equation_len)
        return g->t->results[g->v->head_len];
    uint32_t head = g->t->head_of[g->body];
    return head == UINT32_MAX ? PPN_TYPE_UNKNOWN : g->t->results[head];
}

/* Answer R1, a value of type `have`: to the host at the root, else into the
 * caller's register (in the caller's type for it), popping the frame.  Inside
 * an admitted self-tail loop, a callee instead stores R1 in PPN_STATE_VALUE
 * and clears R_GO so the pop runs after the inner loop exits (keeping R4 and
 * R_FRAME invariant inside the loop). */
/* Pop the active frame (R4 = &frames[R_FRAME], R2 = return PC, R1 = value)
 * and write the result into the caller's target register. */
static const TcIsaStmt *pop_frame(Builder *b) {
    return seq(b, load(b, PPN_REGION_FRAMES, R3, R4, 8),
           seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_TOP, R_FRAME),
           seq(b, load(b, PPN_REGION_FRAMES, R_FRAME, R4, 16),
           seq(b, shl(b, R3, R3, 3u),
           seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R3, R3, R_FRAME),
           seq(b, addr(b, PPN_REGION_FRAMES, R4, R_FRAMES, R3, reg_disp(0)),
           seq(b, store(b, PPN_REGION_FRAMES, R4, 0, R1),
               mov(b, R_PC, R2))))))));
}

static const TcIsaStmt *answer_mode(Gen *g, PpnType have, bool in_self_tail) {
    Builder *b = g->b;
    /* The class the activation owes, if any, which the answer must have:
     * R2 the class, R1 the answer in its own type. */
    const TcIsaStmt *owed = NULL;
    if (g->owes) {
        const TcIsaStmt *met = have == PPN_TYPE_TERM
            ? seq(b, cmp_imm(b, TISA_CMP_EQ, R3, R2, PPN_CLASS_NUMBER),
                  when(b, R3, class_check(g, R1, have, PPN_CLASS_NUMBER, R3, R_PC),
                       class_check(g, R1, have, PPN_CLASS_BOOL, R3, R_PC)))
            : seq(b, cmp_imm(b, TISA_CMP_NE, R3, R2,
                             have == PPN_TYPE_BOOL ? PPN_CLASS_BOOL : PPN_CLASS_NUMBER),
                  when(b, R3, decline(g), NULL));
        owed = seq(b, load(b, PPN_REGION_FRAMES, R2, R4, PPN_FRAME_OWED),
               seq(b, cmp_imm(b, TISA_CMP_EQ, R3, R2, PPN_CLASS_ANY),
                   when(b, R3, NULL, met)));
    }
    const TcIsaStmt *to_result = seq(b, owed,
        convert(g, R1, have, body_result_type(g), R_PC));
    const TcIsaStmt *check_root =
        seq(b, load(b, PPN_REGION_FRAMES, R2, R4, 0),
            cmp_imm(b, TISA_CMP_EQ, R3, R2, PPN_ROOT_RETURN));
    if (in_self_tail) {
        return seq(b, to_result,
               seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_VALUE, R1),
               seq(b, check_root,
                   when(b, R3, leave(b, PPN_CODE_ANSWER), imm_bool(b, R_GO, false)))));
    }
    const TcIsaStmt *root = seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_VALUE, R1),
                                leave(b, PPN_CODE_ANSWER));
    /* The caller converts on its own side: a value goes back in the
     * callee's result type, which every caller register taking it joins. */
    return seq(b, to_result, seq(b, check_root, when(b, R3, root, pop_frame(b))));
}

static const TcIsaStmt *answer(Gen *g, PpnType have) {
    return answer_mode(g, have, false);
}

/* The callee's arguments, each in its parameter's type, into the state's
 * staging words. */
static const TcIsaStmt *stage(Gen *g, const PpnCode *code) {
    const TcIsaStmt *s = NULL;
    for (uint32_t i = 0u; i < code->argc; i++) {
        PpnType want = g->t->params[(size_t)code->callee * PPN_MAX_ARITY + i];
        s = seq(g->b, s, seq(g->b, value(g, R3, g->v->args[code->first_arg + i], want, R_PC),
                             store(g->b, PPN_REGION_STATE, R_STATE,
                                   (int32_t)(PPN_STATE_ARGS + 8u * i), R3)));
    }
    return s;
}

static uint64_t entry_id(const Gen *g, uint32_t head) {
    return g->v->code_len + head;
}

/* ---- patterns ------------------------------------------------------------ */

static int32_t match_disp(uint32_t reg) {
    return (int32_t)(PPN_STATE_MATCH + 8u * reg);
}

/* A match program from op i on: its checks nest, so a register is loaded
 * only once the checks before it passed; binds write the current frame (R4).
 * `regs` types the match registers; `matched` runs where every check
 * passed, `mismatched` (may be NULL) where one failed.  Uses R1-R3, R_PC. */
static const TcIsaStmt *match_from(Gen *g, const PpnMatchOp *ops, uint32_t i,
                                   uint32_t count, PpnType *regs,
                                   const TcIsaStmt *matched,
                                   const TcIsaStmt *mismatched) {
    Builder *b = g->b;
    if (i == count)
        return matched;
    const PpnMatchOp *op = &ops[i];
    PpnType have = regs[op->source];
    const TcIsaStmt *source = load(b, PPN_REGION_STATE, R1, R_STATE, match_disp(op->source));
    if (have == PPN_TYPE_TERM && (op->kind == PPN_MATCH_ATOM || op->kind == PPN_MATCH_EXPR))
        source = seq(b, source, reveal(g, R1, R2, R3));
    switch (op->kind) {
    case PPN_MATCH_BIND: {
        PpnType want = operand_type(g->t, g->body, (PpnOperand){.reg = op->operand});
        return seq(b, seq(b, source, seq(b, convert(g, R1, have, want, R_PC),
                        store(b, PPN_REGION_FRAMES, R4, reg_disp(op->operand), R1))),
                   match_from(g, ops, i + 1u, count, regs, matched, mismatched));
    }
    case PPN_MATCH_ATOM: {
        /* the literal in the register's representation; one that the
         * register cannot hold never matches, but a loan can stand for it,
         * and the look at that loan declines */
        PpnOperand lit = op->literal;
        uint64_t word = (uint64_t)lit.value;
        bool possible = true;
        if (have == PPN_TYPE_TERM) {
            if (lit.literal_type == PPN_TYPE_INT)
                possible = ppn_word_from_int(lit.value, &word);
            else if (lit.literal_type == PPN_TYPE_BOOL)
                word = ppn_word_from_bool(lit.value != 0);
        } else {
            possible = lit.literal_type == have;
        }
        if (!possible)
            return g->v->open && have == PPN_TYPE_TERM ? seq(b, source, mismatched) : mismatched;
        return seq(b, seq(b, source, seq(b, imm(b, R2, word), cmp(b, TISA_CMP_EQ, R3, R1, R2))),
                   when(b, R3, match_from(g, ops, i + 1u, count, regs, matched, mismatched),
                        mismatched));
    }
    case PPN_MATCH_EXPR: {
        if (have != PPN_TYPE_TERM)
            return mismatched;
        /* an expression word, and a record of `length` elements */
        const TcIsaStmt *is_expr = seq(b, source, has_tag(b, R3, R1, PPN_WORD_EXPRESSION));
        const TcIsaStmt *record =
            seq(b, imm(b, R2, PPN_WORD_EXPRESSION),
            seq(b, bin(b, TISA_BIN_SUB, TISA_TYPE_U64, R1, R1, R2),
            seq(b, base(b, R2, PPN_REGION_HEAP),
            seq(b, addr(b, PPN_REGION_HEAP, R2, R2, R1, 0),
            seq(b, load(b, PPN_REGION_HEAP, R3, R2, 0),
                cmp_imm(b, TISA_CMP_EQ, R3, R3, op->length))))));
        const TcIsaStmt *elements = NULL;
        for (uint32_t k = 0u; k < op->length; k++)
            elements = seq(b, elements,
                seq(b, load(b, PPN_REGION_HEAP, R3, R2, (int32_t)(8u * (k + 1u))),
                    store(b, PPN_REGION_STATE, R_STATE, match_disp(op->operand + k), R3)));
        for (uint32_t k = 0u; k < op->length; k++)
            regs[op->operand + k] = PPN_TYPE_TERM;
        const TcIsaStmt *rest = match_from(g, ops, i + 1u, count, regs, matched, mismatched);
        return seq(b, is_expr, when(b, R3, seq(b, record,
                   when(b, R3, seq(b, elements, rest), mismatched)), mismatched));
    }
    case PPN_MATCH_SAME: {
        PpnType local = operand_type(g->t, g->body, (PpnOperand){.reg = op->operand});
        PpnType as = local == have ? have : PPN_TYPE_TERM;
        const TcIsaStmt *s = seq(b, source, convert(g, R1, have, as, R_PC));
        s = seq(b, s, seq(b, load(b, PPN_REGION_FRAMES, R2, R4, reg_disp(op->operand)),
                      convert(g, R2, local, as, R_PC)));
        s = seq(b, s, as == PPN_TYPE_TERM ? same_term(g) : cmp(b, TISA_CMP_EQ, R3, R1, R2));
        return seq(b, s, when(b, R3, match_from(g, ops, i + 1u, count, regs, matched,
                                                mismatched), mismatched));
    }
    default:
        b->failed = true;
        return NULL;
    }
}

static const TcIsaStmt *match_program(Gen *g, const PpnMatchOp *ops, uint32_t count,
                                      const PpnType *first, uint32_t first_count,
                                      const TcIsaStmt *matched,
                                      const TcIsaStmt *mismatched) {
    PpnType regs[PPN_MATCH_REGISTERS];
    for (uint32_t r = 0u; r < PPN_MATCH_REGISTERS; r++)
        regs[r] = r < first_count ? first[r] : PPN_TYPE_UNKNOWN;
    return match_from(g, ops, 0u, count, regs, matched, mismatched);
}

/* ---- blocks -------------------------------------------------------------- */

/* The heap bytes the block from leader c builds. */
static uint64_t block_heap_bytes(const Gen *g, uint32_t c) {
    uint64_t bytes = 0u;
    for (; c < g->v->code_len; c++) {
        const PpnCode *code = &g->v->code[c];
        if (code->kind == PPN_BUILD || code->kind == PPN_EXTEND)
            bytes += 8u * (code->argc + 1u);
        bool ends = code->returns || code->kind == PPN_BRANCH ||
            code->kind == PPN_BRANCH_BINARY || code->kind == PPN_JUMP ||
            code->kind == PPN_CALL || code->kind == PPN_TAIL_CALL ||
            code->kind == PPN_RETURN || code->kind == PPN_FAIL ||
            code->kind == PPN_DECLINE ||
            (code->kind == PPN_MATCH && code->target != PPN_NO_TARGET);
        if (ends || (c + 1u < g->v->code_len && g->leader[c + 1u]))
            break;
    }
    return bytes;
}

/* R3 := the expression of the code's operands, at the heap's top, whose room
 * the block checked. */
static const TcIsaStmt *build(Gen *g, const PpnCode *code) {
    Builder *b = g->b;
    const TcIsaStmt *s =
        seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_HEAP_TOP),
        seq(b, base(b, R2, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, R2, R2, R1, 0),
        seq(b, imm(b, R3, code->argc), store(b, PPN_REGION_HEAP, R2, 0, R3)))));
    for (uint32_t k = 0u; k < code->argc; k++)
        s = seq(b, s, seq(b, value(g, R3, g->v->args[code->first_arg + k], PPN_TYPE_TERM, R_PC),
                          store(b, PPN_REGION_HEAP, R2, (int32_t)(8u * (k + 1u)), R3)));
    return seq(b, s,
           seq(b, imm(b, R_PC, 8u * (code->argc + 1u)),
           seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R_PC, R1, R_PC),
           seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_HEAP_TOP, R_PC),
           seq(b, imm(b, R_PC, PPN_WORD_EXPRESSION),
               bin(b, TISA_BIN_OR, TISA_TYPE_U64, R3, R1, R_PC))))));
}

/* The output under construction never appears in an input register. Only
 * this instruction can extend it, immediately before a tail jump. Keep the
 * two ends as ordinary term words so collection can move either record. */
static const TcIsaStmt *extend(Gen *g, const PpnCode *code) {
    Builder *b = g->b;
    const PpnCode *next = code + 1;
    int32_t offset = PPN_POSITION_BYTES * code->position;
    /* A nested call owes its result to a waiting frame. It cannot publish
     * a prefix of the root's answer. */
    const TcIsaStmt *s = seq(b, cmp_imm(b, TISA_CMP_NE, R3, R_FRAME, 0),
                              when(b, R3, decline(g), NULL));
    s = seq(b, s, build(g, code)); /* R3 is the fresh constructor */
    const TcIsaStmt *link =
        seq(b, load(b, PPN_REGION_STATE, R2, R_STATE, PPN_STATE_FIELD + offset),
        seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R1, R1, R2),
        seq(b, base(b, R2, PPN_REGION_HEAP),
        seq(b, addr(b, PPN_REGION_HEAP, R2, R2, R1, 0),
               store(b, PPN_REGION_HEAP, R2, 0, R3)))));
    s = seq(b, s, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_LAST + offset));
    s = seq(b, s, cmp_imm(b, TISA_CMP_EQ, R2, R1, 0u));
    s = seq(b, s, when(b, R2, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PREFIX + offset, R3), link));
    s = seq(b, s, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_LAST + offset, R3));
    s = seq(b, s, imm(b, R1, 8u * (code->dst + 1u) - PPN_WORD_EXPRESSION));
    s = seq(b, s, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FIELD + offset, R1));
    if (next->kind == PPN_EXTEND || !g->v->piece_bytes)
        return s;

    /* A piece ends between calls, never in the middle of an equation.
     * Export the new arguments in a uniform representation for the host. */
    const TcIsaStmt *give = NULL;
    for (uint32_t i = 0; i < next->argc; ++i) {
        give = seq(b, give, value(g, R3, g->v->args[next->first_arg + i], PPN_TYPE_TERM, R_PC));
        give = seq(b, give, store(b, PPN_REGION_STATE, R_STATE,
                                  (int32_t)(PPN_STATE_ARGS + 8u * i), R3));
    }
    s = seq(b, s, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_HEAP_TOP));
    s = seq(b, s, cmp_imm(b, TISA_CMP_ULT, R2, R1, g->v->piece_bytes));
    return seq(b, s, when(b, R2, NULL, seq(b, give, leave(b, PPN_CODE_PIECE))));
}

/* Back to the host at code c, whose block has not begun, with `code`. */
static const TcIsaStmt *resume_at(Gen *g, uint32_t c, uint64_t code) {
    Builder *b = g->b;
    return seq(b, imm(b, R3, c),
           seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PC, R3),
           seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME),
               leave(b, code))));
}

/* One block, from leader c to its terminator. */
static const TcIsaStmt *block(Gen *g, uint32_t c) {
    Builder *b = g->b;
    const PpnView *v = g->v;
    g->body = g->t->body_of[c];
    g->restart = c;
    const TcIsaStmt *s = NULL;
    uint64_t heap_bytes = block_heap_bytes(g, c);
    if (heap_bytes > 0u)
        s = seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_HEAP_TOP),
            seq(b, imm(b, R2, heap_bytes),
            seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R2, R1, R2),
            seq(b, length(b, R3, PPN_REGION_HEAP),
            seq(b, cmp(b, TISA_CMP_ULT, R3, R3, R2),
                when(b, R3, resume_at(g, c, PPN_CODE_HEAP), NULL))))));
    for (;; c++) {
        if (c >= v->code_len) {
            b->failed = true;
            return NULL;
        }
        const PpnCode *code = &v->code[c];
        switch (code->kind) {
        case PPN_MOVE:
        case PPN_BINARY:
        case PPN_BUILD: {
            const TcIsaStmt *computed = code->kind == PPN_MOVE
                ? operand(g, R3, code->a)
                : code->kind == PPN_BINARY
                    ? binary(g, code->op, code->a, code->b, false)
                    : build(g, code);
            s = seq(b, s, computed);
            if (code->returns)
                return seq(b, s, seq(b, mov(b, R1, R3), answer(g, code_value_type(g, code))));
            s = seq(b, s, set_register(g, code->dst, R3, code_value_type(g, code), R_PC));
            break;
        }
        case PPN_MATCH: {
            PpnType matched_type = operand_type(g->t, g->body, code->a);
            const TcIsaStmt *otherwise = code->target == PPN_NO_TARGET
                ? leave(b, PPN_CODE_EMPTY) : set_pc(g, code->target);
            const TcIsaStmt *on_match = code->target == PPN_NO_TARGET
                ? NULL : set_pc(g, c + 1u);
            s = seq(b, s, seq(b, operand(g, R1, code->a),
                              store(b, PPN_REGION_STATE, R_STATE, match_disp(0), R1)));
            const TcIsaStmt *m = match_program(g, &v->match_ops[code->first_op],
                                               code->op_count, &matched_type, 1u,
                                               on_match, otherwise);
            if (code->target != PPN_NO_TARGET)
                return seq(b, s, m);
            /* a mismatch leaves; a match falls through to the next code */
            s = seq(b, s, m);
            break;
        }
        case PPN_BRANCH: {
            const TcIsaStmt *cond = seq(b, value(g, R1, code->a, PPN_TYPE_BOOL, R_PC),
                                        cmp_imm(b, TISA_CMP_NE, R2, R1, 0u));
            return seq(b, s, seq(b, cond, when(b, R2, set_pc(g, c + 1u),
                                               set_pc(g, code->target))));
        }
        case PPN_BRANCH_BINARY:
            return seq(b, s, seq(b, binary(g, code->op, code->a, code->b, true),
                                 when(b, R3, set_pc(g, c + 1u),
                                      set_pc(g, code->target))));
        case PPN_JUMP:
            return seq(b, s, set_pc(g, code->target));
        case PPN_CALL: {
            /* Its own block: room for the callee's frame, else back to the
             * host at this code; then the arguments and the frame. */
            const TcIsaStmt *room =
                seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_TOP),
                seq(b, imm(b, R2, g->frame_bytes),
                seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R2, R1, R2),
                seq(b, length(b, R3, PPN_REGION_FRAMES),
                    cmp(b, TISA_CMP_ULT, R3, R3, R2)))));
            const TcIsaStmt *push =
                seq(b, addr(b, PPN_REGION_FRAMES, R4, R_FRAMES, R1, (int32_t)g->frame_bytes),
                seq(b, addr(b, PPN_REGION_FRAMES, R4, R4, 0xFFu, -(int32_t)g->frame_bytes),
                seq(b, imm(b, R3, c + 1u),
                seq(b, store(b, PPN_REGION_FRAMES, R4, 0, R3),
                seq(b, imm(b, R3, code->dst),
                seq(b, store(b, PPN_REGION_FRAMES, R4, 8, R3),
                seq(b, store(b, PPN_REGION_FRAMES, R4, 16, R_FRAME),
                seq(b, imm(b, R3, PPN_CLASS_ANY),
                seq(b, store(b, PPN_REGION_FRAMES, R4, PPN_FRAME_OWED, R3),
                seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_TOP, R2),
                seq(b, mov(b, R_FRAME, R1),
                    set_pc(g, entry_id(g, code->callee)))))))))))));
            /* stage reads the caller's registers: before the push moves R4 */
            return seq(b, s, seq(b, room, when(b, R3, resume_at(g, c, PPN_CODE_ROOM),
                                               seq(b, stage(g, code), push))));
        }
        case PPN_EXTEND:
            s = seq(b, s, extend(g, code));
            break;
        case PPN_TAIL_CALL:
            return seq(b, s, seq(b, stage(g, code),
                                 set_pc(g, entry_id(g, code->callee))));
        case PPN_RETURN:
            return seq(b, s, seq(b, operand(g, R1, code->a),
                                 answer(g, operand_type(g->t, g->body, code->a))));
        case PPN_FAIL:
            return seq(b, s, leave(b, PPN_CODE_EMPTY));
        case PPN_DECLINE:
            return seq(b, s, decline(g));
        case PPN_MARK:
            s = seq(b, s, set_mark(g, code->position));
            break;
        default:
            b->failed = true;
            return NULL;
        }
        if (c + 1u < v->code_len && g->leader[c + 1u])
            return seq(b, s, set_pc(g, c + 1u));
    }
}

/* ---- entries ------------------------------------------------------------- */

/* Equation eq's guard over its bound locals (R4: the frame): R3 := whether
 * a op b is guard_truth.  A local that is not an integer declines. */
static const TcIsaStmt *guard(Gen *g, const PpnEquation *eq) {
    Builder *b = g->b;
    bool swap = false;
    TcIsaCmpCond cond = TISA_CMP_EQ;
    bool truth = eq->guard_truth;
    switch (eq->guard_op) {
    case PPN_EQ: cond = truth ? TISA_CMP_EQ : TISA_CMP_NE; break;
    case PPN_LT: cond = truth ? TISA_CMP_SLT : TISA_CMP_SLE; swap = !truth; break;
    case PPN_LE: cond = truth ? TISA_CMP_SLE : TISA_CMP_SLT; swap = !truth; break;
    case PPN_GT: cond = truth ? TISA_CMP_SLT : TISA_CMP_SLE; swap = truth; break;
    case PPN_GE: cond = truth ? TISA_CMP_SLE : TISA_CMP_SLT; swap = truth; break;
    default: b->failed = true; return NULL;
    }
    return seq(b, value(g, R1, eq->guard_a, PPN_TYPE_INT, R_PC),
           seq(b, value(g, R2, eq->guard_b, PPN_TYPE_INT, R_PC),
               cmp(b, cond, R3, swap ? R2 : R1, swap ? R1 : R2)));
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

/* The chosen equation's term registers its patterns do not bind, cleared:
 * the collector reads a frame's term registers, never a word another body
 * left there.  Uses R1. */
static const TcIsaStmt *clear_unbound(Gen *g, uint32_t e) {
    Builder *b = g->b;
    const PpnEquation *eq = &g->v->equations[e];
    const PpnMatchOp *ops = &g->v->match_ops[eq->first_op];
    const TcIsaStmt *s = NULL;
    for (uint32_t r = 0u; r < eq->registers && r < g->width; r++) {
        if (operand_type(g->t, e, (PpnOperand){.reg = r}) != PPN_TYPE_TERM)
            continue;
        bool bound = false;
        for (uint32_t k = 0u; k < eq->op_count && !bound; k++)
            bound = ops[k].kind == PPN_MATCH_BIND && ops[k].operand == r;
        if (!bound)
            s = seq(b, s, store(b, PPN_REGION_FRAMES, R4, reg_disp(r), R1));
    }
    return s ? seq(b, imm(b, R1, 0u), s) : NULL;
}

#define PPN_NONE UINT64_MAX

/* A head's entry (R4: the callee's frame), over the staged arguments.  The
 * register code enters the one equation whose patterns and guard admit
 * them, and declines where none or several do.  Where the equations'
 * patterns are pairwise disjoint and unguarded, the first that matches is
 * the one: it binds as it matches and is entered.  Otherwise every
 * equation is tried, and exactly one admitting is matched again to bind. */
static const TcIsaStmt *entry(Gen *g, uint32_t h) {
    Builder *b = g->b;
    const PpnView *v = g->v;
    const PpnHead *head = &v->heads[h];
    const PpnType *params = &g->t->params[(size_t)h * PPN_MAX_ARITY];
    const TcIsaStmt *s = NULL;
    /* A typed head: each argument of its parameter's class, as HE casts
     * it, and the class the activation owes at return taken on, or met
     * with the one a tail call's caller owes already. */
    for (uint32_t i = 0u; i < head->arity; i++)
        if (head->classes[i] != PPN_CLASS_ANY)
            s = seq(b, s, seq(b, load(b, PPN_REGION_STATE, R1, R_STATE,
                                      (int32_t)(PPN_STATE_ARGS + 8u * i)),
                              class_check(g, R1, params[i], head->classes[i], R2, R3)));
    if (head->range != PPN_CLASS_ANY || head->range_from_parameter) {
        const TcIsaStmt *owed = head->range_from_parameter
            ? seq(b, load(b, PPN_REGION_STATE, R1, R_STATE,
                          (int32_t)(PPN_STATE_ARGS + 8u * head->range_parameter)),
                  class_of(g, R1, R1, params[head->range_parameter], R2, R3))
            : imm(b, R1, head->range);
        s = seq(b, s, seq(b, owed,
                      seq(b, load(b, PPN_REGION_FRAMES, R2, R4, PPN_FRAME_OWED),
                      seq(b, cmp_imm(b, TISA_CMP_EQ, R3, R2, PPN_CLASS_ANY),
                          when(b, R3, store(b, PPN_REGION_FRAMES, R4, PPN_FRAME_OWED, R1),
                               seq(b, cmp(b, TISA_CMP_NE, R3, R2, R1),
                                   when(b, R3, decline(g), NULL)))))));
    }
    for (uint32_t i = 0u; i < head->arity; i++)
        s = seq(b, s, seq(b, load(b, PPN_REGION_STATE, R1, R_STATE,
                                  (int32_t)(PPN_STATE_ARGS + 8u * i)),
                          store(b, PPN_REGION_STATE, R_STATE, match_disp(i), R1)));
    bool first_match = true;
    for (uint32_t k = 0u; k < head->equation_count && first_match; k++) {
        const PpnEquation *x = &v->equations[head->first_equation + k];
        first_match = !x->guarded;
        for (uint32_t j = k + 1u; j < head->equation_count && first_match; j++)
            first_match = disjoint(v, x, &v->equations[head->first_equation + j]);
    }
    if (first_match) {
        s = seq(b, s, seq(b, imm(b, R1, PPN_NONE),
                          store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_CHOSEN, R1)));
        for (uint32_t k = 0u; k < head->equation_count; k++) {
            uint32_t e = head->first_equation + k;
            const PpnEquation *eq = &v->equations[e];
            g->body = e;
            const TcIsaStmt *entered = seq(b, clear_unbound(g, e),
                seq(b, imm(b, R1, eq->first_code),
                    store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_CHOSEN, R1)));
            const TcIsaStmt *attempt = match_program(g, &v->match_ops[eq->first_op],
                                                     eq->op_count, params, eq->arity,
                                                     entered, NULL);
            s = seq(b, s, k == 0u ? attempt
                : seq(b, seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_CHOSEN),
                             cmp_imm(b, TISA_CMP_EQ, R2, R1, PPN_NONE)),
                      when(b, R2, attempt, NULL)));
        }
        return seq(b, s, seq(b, load(b, PPN_REGION_STATE, R_PC, R_STATE, PPN_STATE_CHOSEN),
                         seq(b, cmp_imm(b, TISA_CMP_EQ, R1, R_PC, PPN_NONE),
                             when(b, R1, decline(g), NULL))));
    }
    s = seq(b, s, seq(b, imm(b, R1, 0u),
                  seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_COUNT, R1),
                      store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_CHOSEN, R1))));
    for (uint32_t k = 0u; k < head->equation_count; k++) {
        uint32_t e = head->first_equation + k;
        const PpnEquation *eq = &v->equations[e];
        g->body = e;
        const TcIsaStmt *admitted =
            seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_COUNT),
            seq(b, imm(b, R2, 1u),
            seq(b, bin(b, TISA_BIN_ADD, TISA_TYPE_U64, R1, R1, R2),
            seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_COUNT, R1),
            seq(b, imm(b, R1, k),
                store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_CHOSEN, R1))))));
        if (eq->guarded)
            admitted = seq(b, guard(g, eq), when(b, R3, admitted, NULL));
        s = seq(b, s, match_program(g, &v->match_ops[eq->first_op], eq->op_count,
                                    params, eq->arity, admitted, NULL));
    }
    /* exactly one: bind its locals again and run its body */
    const TcIsaStmt *chosen = decline(g);
    for (uint32_t k = head->equation_count; k-- > 0u;) {
        uint32_t e = head->first_equation + k;
        const PpnEquation *eq = &v->equations[e];
        g->body = e;
        const TcIsaStmt *enter = match_program(g, &v->match_ops[eq->first_op], eq->op_count,
                                               params, eq->arity,
                                               seq(b, clear_unbound(g, e),
                                                   set_pc(g, eq->first_code)),
                                               decline(g));
        chosen = seq(b, seq(b, load(b, PPN_REGION_STATE, R2, R_STATE, PPN_STATE_CHOSEN),
                            cmp_imm(b, TISA_CMP_EQ, R3, R2, k)),
                     when(b, R3, enter, chosen));
    }
    return seq(b, s, seq(b, seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_COUNT),
                                cmp_imm(b, TISA_CMP_EQ, R3, R1, 1u)),
                         when(b, R3, chosen, decline(g))));
}

/* The arms of the dispatch, ids ascending, as a balanced tree of compares
 * on R_PC; an id no arm has declines. */
static const TcIsaStmt *dispatch_tree(Gen *g, const uint64_t *ids,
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

/* ---- self-tail back edge ------------------------------------------------- */

enum {
    PPN_SELF_TAIL_MAX_REGS = 256u,
    PPN_SELF_TAIL_MAX_STEPS = 128u,
};

typedef struct {
    bool admitted;
    bool clobbers_r4;
    uint32_t head;
    uint32_t bind_count;
    uint32_t bind_source[PPN_MAX_ARITY];
    uint32_t bind_local[PPN_MAX_ARITY];
} SelfTailInfo;

static bool self_tail_class_static(PpnType have, uint8_t cls) {
    if (cls == PPN_CLASS_ANY)
        return true;
    if (have == PPN_TYPE_INT)
        return cls == PPN_CLASS_NUMBER || cls == PPN_CLASS_KNOWN;
    if (have == PPN_TYPE_BOOL)
        return cls == PPN_CLASS_BOOL || cls == PPN_CLASS_KNOWN;
    return false;
}

static bool self_tail_operand_defined(const bool *defined, uint32_t reg_limit,
                                      PpnOperand o) {
    return o.literal || (o.reg < reg_limit && defined[o.reg]);
}

/* Walks every path from code c in equation e, checking the scalar self-tail
 * subset, forward acyclicity, bounded tree expansion, and deadness of all
 * non-parameter locals at entry (no read before write). */
static bool self_tail_walk(const PpnView *v, const Types *t, uint32_t e,
                           uint32_t h, uint32_t c, bool *defined,
                           uint32_t reg_limit, uint32_t *steps,
                           bool *has_self_tail, bool *clobbers_r4) {
    const PpnEquation *eq = &v->equations[e];
    const PpnHead *head = &v->heads[h];
    for (;; c++) {
        if (c < eq->first_code || c >= eq->end_code || t->body_of[c] != e)
            return false;
        if (++(*steps) > PPN_SELF_TAIL_MAX_STEPS)
            return false;
        const PpnCode *code = &v->code[c];
        switch (code->kind) {
        case PPN_MOVE:
            if (!self_tail_operand_defined(defined, reg_limit, code->a))
                return false;
            if (code->returns)
                return true;
            if (code->dst >= reg_limit)
                return false;
            defined[code->dst] = true;
            break;
        case PPN_BINARY:
            if (!self_tail_operand_defined(defined, reg_limit, code->a) ||
                !self_tail_operand_defined(defined, reg_limit, code->b))
                return false;
            if (code->op == PPN_REM || code->op == PPN_FMOD) {
                if (!code->b.literal || code->b.literal_type != PPN_TYPE_INT)
                    return false;
                if (code->b.value != 0)
                    *clobbers_r4 = true;
            }
            if (code->returns)
                return true;
            if (code->dst >= reg_limit)
                return false;
            defined[code->dst] = true;
            break;
        case PPN_MATCH: {
            if (!self_tail_operand_defined(defined, reg_limit, code->a))
                return false;
            bool after[PPN_SELF_TAIL_MAX_REGS];
            memcpy(after, defined, reg_limit * sizeof(bool));
            const PpnMatchOp *ops = &v->match_ops[code->first_op];
            for (uint32_t k = 0u; k < code->op_count; k++) {
                if (ops[k].kind == PPN_MATCH_EXPR)
                    return false;
                if (ops[k].kind == PPN_MATCH_SAME) {
                    if (ops[k].operand >= reg_limit || !after[ops[k].operand])
                        return false;
                } else if (ops[k].kind == PPN_MATCH_BIND) {
                    if (ops[k].operand >= reg_limit)
                        return false;
                    after[ops[k].operand] = true;
                }
            }
            if (code->target != PPN_NO_TARGET) {
                if (code->target <= c || code->target >= eq->end_code)
                    return false;
                bool miss[PPN_SELF_TAIL_MAX_REGS];
                memcpy(miss, defined, reg_limit * sizeof(bool));
                if (!self_tail_walk(v, t, e, h, code->target, miss, reg_limit,
                                    steps, has_self_tail, clobbers_r4))
                    return false;
                return self_tail_walk(v, t, e, h, c + 1u, after, reg_limit,
                                      steps, has_self_tail, clobbers_r4);
            }
            memcpy(defined, after, reg_limit * sizeof(bool));
            break;
        }
        case PPN_BRANCH:
        case PPN_BRANCH_BINARY: {
            if (!self_tail_operand_defined(defined, reg_limit, code->a))
                return false;
            if (code->kind == PPN_BRANCH_BINARY &&
                !self_tail_operand_defined(defined, reg_limit, code->b))
                return false;
            if (code->target <= c || code->target >= eq->end_code)
                return false;
            bool alt[PPN_SELF_TAIL_MAX_REGS];
            memcpy(alt, defined, reg_limit * sizeof(bool));
            if (!self_tail_walk(v, t, e, h, c + 1u, defined, reg_limit,
                                steps, has_self_tail, clobbers_r4))
                return false;
            return self_tail_walk(v, t, e, h, code->target, alt, reg_limit,
                                  steps, has_self_tail, clobbers_r4);
        }
        case PPN_JUMP:
            if (code->target <= c || code->target >= eq->end_code)
                return false;
            c = code->target - 1u;
            break;
        case PPN_TAIL_CALL:
            if (code->callee != h || code->argc != head->arity)
                return false;
            for (uint32_t i = 0u; i < code->argc; i++)
                if (!self_tail_operand_defined(defined, reg_limit,
                                               v->args[code->first_arg + i]))
                    return false;
            *has_self_tail = true;
            return true;
        case PPN_RETURN:
            return self_tail_operand_defined(defined, reg_limit, code->a);
        case PPN_FAIL:
        case PPN_DECLINE:
            return true;
        case PPN_MARK:
            break;
        case PPN_BUILD:
        case PPN_CALL:
        default:
            return false;
        }
    }
}

/* Admits a single-equation, unguarded self-tail head for direct back-edge
 * lowering when all pattern ops are BIND to distinct locals, typed head checks
 * hold statically, and every body path stays in the scalar self-tail subset. */
static bool self_tail_admit(const PpnView *v, const Types *t, uint32_t e,
                            SelfTailInfo *info) {
    memset(info, 0, sizeof *info);
    uint32_t h = t->head_of[e];
    if (h == UINT32_MAX)
        return false;
    const PpnHead *head = &v->heads[h];
    const PpnEquation *eq = &v->equations[e];
    if (head->equation_count != 1u || head->first_equation != e || eq->guarded)
        return false;
    if (eq->arity != head->arity || head->arity > PPN_MAX_ARITY ||
        eq->op_count > PPN_MAX_ARITY || eq->registers > PPN_SELF_TAIL_MAX_REGS ||
        eq->registers > t->width)
        return false;
    const PpnType *params = &t->params[(size_t)h * PPN_MAX_ARITY];
    for (uint32_t i = 0u; i < head->arity; i++)
        if (!self_tail_class_static(params[i], head->classes[i]))
            return false;
    if (head->range_from_parameter) {
        if (head->range_parameter >= head->arity ||
            (params[head->range_parameter] != PPN_TYPE_INT &&
             params[head->range_parameter] != PPN_TYPE_BOOL))
            return false;
    }
    bool defined[PPN_SELF_TAIL_MAX_REGS] = {0};
    const PpnMatchOp *ops = &v->match_ops[eq->first_op];
    for (uint32_t k = 0u; k < eq->op_count; k++) {
        if (ops[k].kind != PPN_MATCH_BIND || ops[k].source >= head->arity ||
            ops[k].operand >= eq->registers || defined[ops[k].operand])
            return false;
        defined[ops[k].operand] = true;
        info->bind_source[k] = ops[k].source;
        info->bind_local[k] = ops[k].operand;
    }
    info->head = h;
    info->bind_count = eq->op_count;
    uint32_t steps = 0u;
    bool has_self_tail = false;
    bool clobbers_r4 = false;
    if (!self_tail_walk(v, t, e, h, eq->first_code, defined, eq->registers,
                        &steps, &has_self_tail, &clobbers_r4) || !has_self_tail)
        return false;
    info->admitted = true;
    info->clobbers_r4 = clobbers_r4;
    return true;
}

/* Parallel move of the self-tail call's arguments into the equation's bound
 * parameter slots: every source is read into a disjoint temporary (R1..R3 when
 * bind_count <= 3, else PPN_STATE_ARGS) before any parameter slot is written. */
static const TcIsaStmt *self_tail_back_edge(Gen *g, const SelfTailInfo *info,
                                            const PpnCode *code) {
    Builder *b = g->b;
    const PpnType *params = &g->t->params[(size_t)info->head * PPN_MAX_ARITY];
    const TcIsaStmt *s = NULL;
    /* Preserve conversion declines for any argument not bound by a pattern. */
    bool bound_arg[PPN_MAX_ARITY] = {0};
    for (uint32_t k = 0u; k < info->bind_count; k++)
        bound_arg[info->bind_source[k]] = true;
    for (uint32_t i = 0u; i < code->argc; i++) {
        if (bound_arg[i])
            continue;
        PpnOperand arg = g->v->args[code->first_arg + i];
        if (operand_type(g->t, g->body, arg) != params[i])
            s = seq(b, s, value(g, R3, arg, params[i], R_PC));
    }
    if (info->bind_count <= 3u) {
        static const uint8_t tmps[3] = {R1, R2, R3};
        bool copy[3] = {0};
        for (uint32_t k = 0u; k < info->bind_count; k++) {
            uint32_t src_i = info->bind_source[k];
            uint32_t dst_l = info->bind_local[k];
            PpnOperand arg = g->v->args[code->first_arg + src_i];
            PpnType have = operand_type(g->t, g->body, arg);
            PpnType pty = params[src_i];
            PpnType want = operand_type(g->t, g->body, (PpnOperand){.reg = dst_l});
            if (!arg.literal && arg.reg == dst_l && have == pty && pty == want)
                continue;
            copy[k] = true;
            s = seq(b, s, seq(b, value(g, tmps[k], arg, pty, R_PC),
                              convert(g, tmps[k], pty, want, R_PC)));
        }
        for (uint32_t k = 0u; k < info->bind_count; k++)
            if (copy[k])
                s = seq(b, s, store(b, PPN_REGION_FRAMES, R4,
                                    reg_disp(info->bind_local[k]), tmps[k]));
        return s;
    }
    for (uint32_t k = 0u; k < info->bind_count; k++) {
        uint32_t src_i = info->bind_source[k];
        uint32_t dst_l = info->bind_local[k];
        PpnOperand arg = g->v->args[code->first_arg + src_i];
        PpnType pty = params[src_i];
        PpnType want = operand_type(g->t, g->body, (PpnOperand){.reg = dst_l});
        s = seq(b, s, seq(b, value(g, R3, arg, pty, R_PC),
                      seq(b, convert(g, R3, pty, want, R_PC),
                          store(b, PPN_REGION_STATE, R_STATE,
                                (int32_t)(PPN_STATE_ARGS + 8u * k), R3))));
    }
    for (uint32_t k = 0u; k < info->bind_count; k++)
        s = seq(b, s, seq(b, load(b, PPN_REGION_STATE, R3, R_STATE,
                                  (int32_t)(PPN_STATE_ARGS + 8u * k)),
                          store(b, PPN_REGION_FRAMES, R4,
                                reg_disp(info->bind_local[k]), R3)));
    return s;
}

static const TcIsaStmt *self_tail_lower(Gen *g, const SelfTailInfo *info,
                                        uint32_t c) {
    Builder *b = g->b;
    const PpnView *v = g->v;
    const TcIsaStmt *s = NULL;
    for (;; c++) {
        const PpnCode *code = &v->code[c];
        switch (code->kind) {
        case PPN_MOVE:
        case PPN_BINARY: {
            const TcIsaStmt *computed = code->kind == PPN_MOVE
                ? operand(g, R3, code->a)
                : binary(g, code->op, code->a, code->b, false);
            s = seq(b, s, computed);
            if (code->returns)
                return seq(b, s, seq(b, mov(b, R1, R3),
                                     answer_mode(g, code_value_type(g, code), true)));
            s = seq(b, s, set_register(g, code->dst, R3, code_value_type(g, code), R_PC));
            break;
        }
        case PPN_MATCH: {
            PpnType matched_type = operand_type(g->t, g->body, code->a);
            s = seq(b, s, seq(b, operand(g, R1, code->a),
                              store(b, PPN_REGION_STATE, R_STATE, match_disp(0), R1)));
            if (code->target != PPN_NO_TARGET) {
                const TcIsaStmt *yes = self_tail_lower(g, info, c + 1u);
                const TcIsaStmt *no = self_tail_lower(g, info, code->target);
                return seq(b, s, match_program(g, &v->match_ops[code->first_op],
                                               code->op_count, &matched_type, 1u,
                                               yes, no));
            }
            s = seq(b, s, match_program(g, &v->match_ops[code->first_op],
                                        code->op_count, &matched_type, 1u,
                                        NULL, leave(b, PPN_CODE_EMPTY)));
            break;
        }
        case PPN_BRANCH: {
            const TcIsaStmt *cond = seq(b, value(g, R1, code->a, PPN_TYPE_BOOL, R_PC),
                                        cmp_imm(b, TISA_CMP_NE, R2, R1, 0u));
            return seq(b, s, seq(b, cond, when(b, R2, self_tail_lower(g, info, c + 1u),
                                               self_tail_lower(g, info, code->target))));
        }
        case PPN_BRANCH_BINARY:
            return seq(b, s, seq(b, binary(g, code->op, code->a, code->b, true),
                                 when(b, R3, self_tail_lower(g, info, c + 1u),
                                      self_tail_lower(g, info, code->target))));
        case PPN_JUMP:
            c = code->target - 1u;
            break;
        case PPN_TAIL_CALL:
            return seq(b, s, self_tail_back_edge(g, info, code));
        case PPN_RETURN:
            return seq(b, s, seq(b, operand(g, R1, code->a),
                                 answer_mode(g, operand_type(g->t, g->body, code->a), true)));
        case PPN_FAIL:
            return seq(b, s, leave(b, PPN_CODE_EMPTY));
        case PPN_DECLINE:
            return seq(b, s, decline(g));
        case PPN_MARK:
            s = seq(b, s, set_mark(g, code->position));
            break;
        default:
            b->failed = true;
            return NULL;
        }
    }
}

static const TcIsaStmt *self_tail_arm(Gen *g, uint32_t e,
                                      const SelfTailInfo *info) {
    Builder *b = g->b;
    const PpnEquation *eq = &g->v->equations[e];
    g->body = e;
    g->restart = eq->first_code;
    g->in_self_tail = true;
    const TcIsaStmt *body = self_tail_lower(g, info, eq->first_code);
    if (info->clobbers_r4)
        body = seq(b, frame_pointer(g), body);
    g->in_self_tail = false;
    TcIsaStmt *fund = node(b);
    TcIsaStmt *inner = node(b);
    if (fund && inner) {
        fund->kind = TISA_CTRL_FUND;
        fund->u.fund.units = 1u;
        inner->kind = TISA_CTRL_EARLY_EXIT_LOOP;
        inner->u.early_exit_loop.idx_reg = R_FRAME;
        inner->u.early_exit_loop.bound_reg = R_N;
        inner->u.early_exit_loop.cont_reg = R_GO;
        inner->u.early_exit_loop.max_iters = PPN_SLICE;
        inner->u.early_exit_loop.body = seq(b, fund, body);
    }
    const TcIsaStmt *pop =
        seq(b, info->clobbers_r4 ? frame_pointer(g) : NULL,
        seq(b, load(b, PPN_REGION_STATE, R1, R_STATE, PPN_STATE_VALUE),
        seq(b, load(b, PPN_REGION_FRAMES, R2, R4, 0),
            pop_frame(b))));
    const TcIsaStmt *after =
        seq(b, load(b, PPN_REGION_STATE, R_FRAME, R_STATE, PPN_STATE_FRAME),
            when(b, R_GO, resume_at(g, eq->first_code, PPN_CODE_YIELD), pop));
    return seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME),
           seq(b, imm_bool(b, R_GO, true),
           seq(b, inner, after)));
}

static const TcIsaStmt *yield_at_pc(Builder *b) {
    return seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_PC, R_PC),
           seq(b, store(b, PPN_REGION_STATE, R_STATE, PPN_STATE_FRAME, R_FRAME),
               leave(b, PPN_CODE_YIELD)));
}

static bool generate(PpnImage *im, const PpnView *v, const Types *t,
                     uint32_t width, char *why, size_t why_size) {
    Builder b = {.image = im};
    bool *leader = calloc(v->code_len + 1u, sizeof(*leader));
    SelfTailInfo *self_tail = calloc(v->equation_len + 1u, sizeof(*self_tail));
    if (!leader || !self_tail) {
        free(leader);
        free(self_tail);
        snprintf(why, why_size, "out of memory");
        return false;
    }
    bool any_self_tail = false;
    for (size_t e = 0u; e < v->equation_len; e++)
        if (self_tail_admit(v, t, (uint32_t)e, &self_tail[e]))
            any_self_tail = true;
    leader[v->root_code] = true;
    for (size_t e = 0u; e < v->equation_len; e++)
        leader[v->equations[e].first_code] = true;
    for (size_t c = 0u; c < v->code_len; c++) {
        const PpnCode *code = &v->code[c];
        if (t->body_of[c] == UINT32_MAX)
            continue;
        bool branches = code->kind == PPN_BRANCH || code->kind == PPN_BRANCH_BINARY ||
            code->kind == PPN_JUMP ||
            (code->kind == PPN_MATCH && code->target != PPN_NO_TARGET);
        if (branches)
            leader[code->target] = true;
        if (branches || code->kind == PPN_CALL)
            leader[c + 1u] = true;
        if (code->kind == PPN_CALL)
            leader[c] = true;
    }
    Gen g = {.b = &b, .v = v, .t = t, .leader = leader,
             .frame_bytes = 8u * (PPN_FRAME_HEADER + width), .width = width};
    for (size_t h = 0u; h < v->head_len; h++)
        g.owes = g.owes || v->heads[h].range != PPN_CLASS_ANY ||
            v->heads[h].range_from_parameter;
    im->frame_bytes = g.frame_bytes;
    for (size_t c = 0u; c < v->code_len; c++)
        if (leader[c] && t->body_of[c] != UINT32_MAX) {
            uint64_t bytes = block_heap_bytes(&g, (uint32_t)c);
            if (bytes / 8u > im->block_words)
                im->block_words = (size_t)(bytes / 8u);
        }
    /* The dispatch: the code's blocks, then the heads' entries, by id. */
    size_t arm_len = 0u;
    uint64_t *ids = calloc(v->code_len + v->head_len + 1u, sizeof(*ids));
    const TcIsaStmt **arms = calloc(v->code_len + v->head_len + 1u, sizeof(*arms));
    if (!ids || !arms)
        b.failed = true;
    for (size_t c = 0u; !b.failed && c < v->code_len; c++) {
        uint32_t body = t->body_of[c];
        if (!leader[c] || body == UINT32_MAX)
            continue;
        if (body < v->equation_len && self_tail[body].admitted) {
            if (c != v->equations[body].first_code)
                continue;
            ids[arm_len] = c;
            arms[arm_len++] = self_tail_arm(&g, body, &self_tail[body]);
            continue;
        }
        ids[arm_len] = c;
        arms[arm_len++] = block(&g, (uint32_t)c);
    }
    for (size_t h = 0u; !b.failed && h < v->head_len; h++) {
        ids[arm_len] = entry_id(&g, (uint32_t)h);
        arms[arm_len++] = entry(&g, (uint32_t)h);
    }
    const TcIsaStmt *dispatch = b.failed ? NULL : dispatch_tree(&g, ids, arms, arm_len);
    free(ids);
    free(arms);
    free(self_tail);
    TcIsaStmt *fund = node(&b);
    TcIsaStmt *loop = node(&b);
    if (fund && loop) {
        fund->kind = TISA_CTRL_FUND;
        fund->u.fund.units = 1u;
        const TcIsaStmt *turn = seq(&b, fund, seq(&b, frame_pointer(&g), dispatch));
        if (any_self_tail) {
            /* Share the poll allowance across outer turns and early-exiting
             * inner loops via t-ISA's fuel_used (FUND(1) per outer turn and
             * inner iteration): yielding once fuel_used reaches PPN_SLICE
             * bounds total steps between two polls to <= 2 * PPN_SLICE. */
            const TcIsaStmt *slice_check =
                seq(&b, fuel_used(&b, R1),
                seq(&b, cmp_imm(&b, TISA_CMP_ULT, R3, R1, PPN_SLICE),
                    when(&b, R3, NULL, yield_at_pc(&b))));
            loop->kind = TISA_CTRL_COUNT_LOOP;
            loop->u.count_loop.idx_reg = R_I;
            loop->u.count_loop.bound_reg = R_N;
            loop->u.count_loop.max_iters = PPN_SLICE;
            loop->u.count_loop.body = seq(&b, slice_check, turn);
        } else {
            loop->kind = TISA_CTRL_EARLY_EXIT_LOOP;
            loop->u.early_exit_loop.idx_reg = R_I;
            loop->u.early_exit_loop.bound_reg = R_N;
            loop->u.early_exit_loop.cont_reg = R_GO;
            loop->u.early_exit_loop.max_iters = PPN_SLICE;
            loop->u.early_exit_loop.body = turn;
        }
    }
    const TcIsaStmt *root =
        seq(&b, base(&b, R_FRAMES, PPN_REGION_FRAMES),
        seq(&b, base(&b, R_STATE, PPN_REGION_STATE),
        seq(&b, load(&b, PPN_REGION_STATE, R_PC, R_STATE, PPN_STATE_PC),
        seq(&b, load(&b, PPN_REGION_STATE, R_FRAME, R_STATE, PPN_STATE_FRAME),
        seq(&b, imm(&b, R_N, PPN_SLICE),
        seq(&b, any_self_tail ? NULL : imm_bool(&b, R_GO, true),
        seq(&b, loop, yield_at_pc(&b))))))));
    free(leader);
    if (b.failed || !root) {
        snprintf(why, why_size, "the program could not be lowered");
        return false;
    }
    TcIsaProgram *p = &im->program;
    memset(p, 0, sizeof *p);
    p->name = "prepared_pure_native";
    p->nregions = 3u;
    p->regions[0] = (TcIsaRegionDecl){.region_id = PPN_REGION_FRAMES, .mode = TISA_CAP_RW,
                                      .min_byte_len = 8u, .align_bytes = 8u, .name = "frames"};
    p->regions[1] = (TcIsaRegionDecl){.region_id = PPN_REGION_STATE, .mode = TISA_CAP_RW,
                                      .min_byte_len = im->state_len,
                                      .align_bytes = 8u, .name = "state"};
    p->regions[2] = (TcIsaRegionDecl){.region_id = PPN_REGION_HEAP, .mode = TISA_CAP_RW,
                                      .min_byte_len = 8u, .align_bytes = 8u, .name = "heap"};
    p->root = root;
    TcIsaAdmission admission;
    if (!tisa_admit(p, &admission, why, why_size))
        return false;
    if (!tisa_x86_emit(p, &im->code, why, why_size))
        return false;
    return tisa_x86_load(&im->code, why, why_size);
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
        if (eq->guarded && (eq->guard_op < PPN_EQ || eq->guard_op > PPN_GE ||
                            eq->guard_op == PPN_SAME || eq->guard_op == PPN_SAME_TYPED))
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
            if (code->op > PPN_GE || code->op == PPN_SAME || code->op == PPN_SAME_TYPED)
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
            break;
        default:
            return false;
        }
    }
    return true;
}
#endif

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
    if (width > (uint32_t)(INT32_MAX / 8) - PPN_FRAME_HEADER) {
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
    };
    PpnImage *im = calloc(1u, sizeof(*im));
    if (im) {
        im->live_words = (width + 63u) / 64u;
        im->live = calloc((v->code_len + 1u) * im->live_words, sizeof(*im->live));
    }
    bool ok = im && im->live && t.params && t.results && t.regs && t.body_of && t.head_of;
    if (!ok)
        snprintf(why, why_size, "out of memory");
    if (ok && !(ok = assign_bodies(v, t.body_of)))
        snprintf(why, why_size, "code shared by two bodies, or out of range");
    if (ok)
        find_live(v, t.body_of, width, im->live, im->live_words);
    if (ok)
        assign_heads(v, t.head_of);
    if (ok && !(ok = infer(&t)))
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
        ok = heap_reserve(&im->heap, v->constants.len + 512u);
        if (ok && v->constants.len > 0u)
            memcpy(im->heap.words, v->constants.words, 8u * v->constants.len);
        im->heap.len = im->constant_words = v->constants.len;
        im->open = v->open;
        if (v->piece_results == 1u && !v->piece_bytes)
            im->capture_prefix = v->capture_prefix;
        im->most_bytes = v->most_bytes;
        ok = ok && generate(im, v, &t, width, why, why_size);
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
            /* the collector reads the types the code was lowered by */
            im->body_types = t.regs;
            im->body_of = t.body_of;
            t.regs = NULL;
            t.body_of = NULL;
        }
    }
    free(t.params);
    free(t.results);
    free(t.regs);
    free(t.body_of);
    free(t.head_of);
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
    for (size_t i = 0u; i < im->chunk_len; i++)
        free(im->chunks[i]);
    free(im->chunks);
    free(im->frames);
    free(im->state);
    ppn_heap_free(&im->heap);
    free(im->body_types);
    free(im->body_of);
    free(im->live);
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
    size_t cap = heap->cap ? heap->cap : 512u;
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
    memcpy(to->words + moved, from->words + at, 8u * (size_t)(header + 1u));
    to->len += (size_t)header + 1u;
    from->words[at] = PPN_FORWARDED | moved;
    *slot = 8u * moved | tag;
}

/* A copying collection of the heap at a block's start, where every value a
 * run still needs is in a frame's register: the frames from the current
 * one back to the root, each read as the body it runs (the current one
 * from the code index, a caller from the code its callee returns to) and
 * those of its term registers forwarded that the code from there on reads,
 * but not the one that the callee's answer goes to; then the copied
 * records' elements.  The heap then has room for twice what survived and
 * one block's records, and more the more frames there are, since the next
 * collection looks at all of them again. */
static bool collect(PpnImage *im, void *context) {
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
    if (!heap_reserve(&to, im->heap.len))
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
    uint64_t pc = state[PPN_STATE_PC / 8u];
    uint64_t frame = state[PPN_STATE_FRAME / 8u];
    if (pc >= im->code_len) {
        free(to.words);
        return false;
    }
    uint64_t answered = UINT64_MAX;
    for (;;) {
        uint32_t body = im->body_of[pc];
        uint64_t *registers = (uint64_t *)(im->frames + frame);
        if (body == UINT32_MAX || frame + im->frame_bytes > im->frames_len) {
            free(to.words);
            return false;
        }
        for (uint32_t w = 0u; w < im->live_words; w++)
            for (uint64_t live = im->live[pc * im->live_words + w]; live; live &= live - 1u) {
                uint32_t r = 64u * w + (uint32_t)__builtin_ctzll(live);
                if (r != answered && im->body_types[(size_t)body * im->width + r] == PPN_TYPE_TERM)
                    forward(&registers[PPN_FRAME_HEADER + r], &im->heap, &to,
                            im->constant_words, im->open != NULL);
            }
        pc = registers[0];
        if (pc == PPN_ROOT_RETURN)
            break;
        if (pc >= im->code_len) {
            free(to.words);
            return false;
        }
        answered = registers[1];
        frame = registers[2];
    }
    for (size_t at = im->constant_words; at < to.len; at += (size_t)to.words[at] + 1u)
        for (uint64_t k = 0u; k < to.words[at]; k++)
            forward(&to.words[at + 1u + k], &im->heap, &to, im->constant_words, im->open != NULL);
    size_t room = 2u * to.len + im->block_words + 512u;
    if ((im->most_bytes && 8u * room > im->most_bytes) ||
        (im->most_heap && 8u * room > im->most_heap) ||
        !heap_reserve(&to, room + (size_t)state[PPN_STATE_TOP / 8u] / 32u)) {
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
        size_t words = im->heap.len + n + 1u;
        if ((im->most_bytes && words > im->most_bytes / 8u) ||
            (im->most_heap && words > im->most_heap / 8u))
            return false;
        uint64_t results[PPN_MAX_ARITY];
        memcpy(results, tuple, n * sizeof(*tuple));
        return ppn_finish_piece(im, results, n) &&
               ppn_heap_expression(&im->heap, n, results, value);
    }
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
    im->turns = 0u;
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
    if (!heap_reserve(&im->heap, im->heap.len + 512u))
        return PPN_RUN_DECLINED;
    /* The root's frame: its registers clear, the entry arguments above its
     * locals. */
    memset(im->frames, 0, root_bytes);
    uint64_t *frame = (uint64_t *)im->frames;
    frame[0] = PPN_ROOT_RETURN;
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
    memset(state + PPN_STATE_MARK / 8u, 0, PPN_MARK_SLOTS * sizeof(*state));
    if (im->piece_results)
        memset(state + PPN_STATE_PREFIX / 8u, 0, im->piece_results * PPN_POSITION_BYTES);
    state[PPN_STATE_TOP / 8u] = im->frame_bytes > root_bytes ? im->frame_bytes : root_bytes;
    state[PPN_STATE_HEAP_TOP / 8u] = 8u * im->heap.len;
    /* A cancellation already pending wins, as before the register code's
     * first step. */
    if (poll && poll(poll_context))
        return PPN_RUN_INTERRUPTED;
    for (bool asked = false;;) {
        TcIsaRuntimeFrame f;
        uint64_t regs[TISA_NUM_VREGS] = {0};
        memset(&f, 0, sizeof f);
        f.s0_ptr = (uint64_t)(uintptr_t)im->frames;
        f.s0_len = im->frames_len;
        f.s1_ptr = (uint64_t)(uintptr_t)im->state;
        f.s1_len = im->state_len;
        f.s2_ptr = (uint64_t)(uintptr_t)im->heap.words;
        f.s2_len = 8u * im->heap.cap;
        f.fuel_budget = UINT64_MAX;
        regs[0] = (uint64_t)(uintptr_t)&f;
        TcIsaOutcome outcome = tisa_x86_run(&im->program, &im->code, &f, regs);
        im->heap.len = (size_t)(state[PPN_STATE_HEAP_TOP / 8u] / 8u);
        im->turns += f.fuel_used;
        if (outcome == TISA_OUTCOME_OVERFLOW) {
            im->declined = "signed arithmetic overflowed 64-bit word";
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
            if ((im->most_bytes ? 2u * im->frames_len > im->most_bytes
                                : im->frames_len > ((size_t)1u << 30)) ||
                (im->most_frames && 2u * im->frames_len > im->most_frames))
                return PPN_RUN_DECLINED;
            uint8_t *frames = realloc(im->frames, im->frames_len * 2u);
            if (!frames)
                return PPN_RUN_DECLINED;
            im->frames = frames;
            im->frames_len *= 2u;
            break;
        }
        case PPN_CODE_HEAP:
            if (!collect(im, poll_context)) {
                im->declined = "the heap could not be collected";
                return PPN_RUN_DECLINED;
            }
            break;
        case PPN_CODE_YIELD:
            if (poll && poll(poll_context))
                return PPN_RUN_INTERRUPTED;
            break;
        case PPN_CODE_OPEN: {
            /* The host fills the heap.  When there is little room left, a
             * collection comes first, and the block asks once more. */
            asked = !asked && im->heap.len > im->heap.cap - im->heap.cap / 8u;
            if (asked) {
                if (collect(im, poll_context))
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
