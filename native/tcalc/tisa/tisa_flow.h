/* Register demand for admitted t-ISA programs. Each occurrence has its own
 * continuation, even when the author shares a statement between branches.
 * A block is a range in execution order. Skip a nested body with step->next.
 * The same range can be emitted twice for a loop with an entry test. */
#pragma once

#include "tisa.h"

_Static_assert(TISA_NUM_VREGS <= 16, "t-ISA register sets must fit in a mask");

static inline uint16_t tisa_reg_bit(uint8_t r) {
    return r < TISA_NUM_VREGS ? (uint16_t)(1u << r) : 0;
}

static inline uint16_t tisa_reg_inputs(const TcIsaInstr *i) {
    uint16_t x = tisa_reg_bit(i->src1), y = tisa_reg_bit(i->src2);
    switch (i->op) {
    case TISA_OP_IMM: return 0;
    case TISA_OP_MOV: case TISA_OP_SHIFT: case TISA_OP_EXTRACT: return x;
    case TISA_OP_BIN: case TISA_OP_ADDR: case TISA_OP_STORE: return x | y;
    case TISA_OP_CMP: return i->bit_width ? x : x | y;
    case TISA_OP_SELECT: return x | y | tisa_reg_bit(i->src3);
    case TISA_OP_LOAD: return i->region_id == TISA_REGION_FRAME ? 0 : x;
    }
    return UINT16_MAX;
}

/* Given the live set L at a block's exit, its entry needs
 * read | (pass & L). A read before a write contributes to read. A path
 * to the exit without a write contributes to pass. */
typedef struct { uint16_t read, pass; } TcIsaDemand;

static inline uint16_t tisa_live(TcIsaDemand d, uint16_t out) {
    return d.read | (d.pass & out);
}

typedef struct TcIsaStep TcIsaStep;
struct TcIsaStep {
    const TcIsaStmt *stmt;
    const TcIsaStep *next;
    union {
        const TcIsaStep *otherwise;  /* IF: first step after the true arm */
        uint16_t written;           /* loop: any register written by the body */
    } body;
    TcIsaDemand after;              /* remaining steps of this block */
    TcIsaDemand inside;             /* both arms before testing, or loop head */
};

static inline size_t tisa_step_count(const TcIsaStmt *s) {
    if (!s) return 0;
    switch (s->kind) {
    case TISA_CTRL_SEQ: return tisa_step_count(s->u.seq.first) + tisa_step_count(s->u.seq.second);
    case TISA_CTRL_IF: return 1 + tisa_step_count(s->u.if_cond.then_branch) + tisa_step_count(s->u.if_cond.else_branch);
    case TISA_CTRL_COUNT_LOOP: return 1 + tisa_step_count(s->u.count_loop.body);
    case TISA_CTRL_EARLY_EXIT_LOOP: return 1 + tisa_step_count(s->u.early_exit_loop.body);
    default: return 1;
    }
}

/* Fill backwards from the end of a tisa_step_count-sized array. This also
 * flattens SEQ, leaving branches and loops as contiguous subranges. */
static inline TcIsaDemand tisa_plan_steps(TcIsaStep **end, const TcIsaStmt *s,
                                         TcIsaDemand after, uint16_t *written) {
    if (!s) return after;
    if (s->kind == TISA_CTRL_SEQ) {
        after = tisa_plan_steps(end, s->u.seq.second, after, written);
        return tisa_plan_steps(end, s->u.seq.first, after, written);
    }
    const TcIsaDemand identity = {0, UINT16_MAX};
    TcIsaStep step = {.stmt = s, .next = *end, .after = after};
    TcIsaDemand before = after;
    switch (s->kind) {
    case TISA_CTRL_INSTR: {
        const TcIsaInstr *i = &s->u.instr;
        uint16_t dst = i->op == TISA_OP_STORE ? 0 : tisa_reg_bit(i->dst);
        *written |= dst;
        before.read = tisa_reg_inputs(i) | (after.read & ~dst);
        before.pass &= ~dst;
        break;
    }
    case TISA_CTRL_IF: {
        TcIsaDemand no = tisa_plan_steps(end, s->u.if_cond.else_branch, identity, written);
        step.body.otherwise = *end;
        TcIsaDemand yes = tisa_plan_steps(end, s->u.if_cond.then_branch, identity, written);
        step.inside = (TcIsaDemand){yes.read | no.read, yes.pass | no.pass};
        before.read = tisa_reg_bit(s->u.if_cond.cond_reg) | tisa_live(step.inside, after.read);
        before.pass &= step.inside.pass;
        break;
    }
    case TISA_CTRL_COUNT_LOOP:
    case TISA_CTRL_EARLY_EXIT_LOOP: {
        bool early = s->kind == TISA_CTRL_EARLY_EXIT_LOOP;
        uint16_t index = tisa_reg_bit(early ? s->u.early_exit_loop.idx_reg : s->u.count_loop.idx_reg);
        uint16_t bound = tisa_reg_bit(early ? s->u.early_exit_loop.bound_reg : s->u.count_loop.bound_reg);
        uint16_t guard = early ? tisa_reg_bit(s->u.early_exit_loop.cont_reg) : 0;
        const TcIsaStmt *body = early ? s->u.early_exit_loop.body : s->u.count_loop.body;
        uint16_t changes = 0;
        TcIsaDemand inner = tisa_plan_steps(end, body, identity, &changes);
        step.body.written = changes;
        *written |= changes | index;
        /* For exit and controller reads E, the least solution of
         * H = E | inner.read | (inner.pass & H) is E | inner.read.
         * The index is initialized before the first iteration. */
        step.inside = (TcIsaDemand){inner.read | index | bound | guard, UINT16_MAX};
        before.read = (step.inside.read | after.read) & ~index;
        before.pass &= ~index;
        break;
    }
    case TISA_CTRL_RETURN:
        before = (TcIsaDemand){tisa_reg_bit(s->u.ret.ret_reg), 0};
        break;
    case TISA_CTRL_FUND: break;
    case TISA_CTRL_SEQ: break;  /* handled above */
    }
    --(*end);
    **end = step;
    return before;
}
