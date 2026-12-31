/* Register demand for admitted t-ISA programs. Each occurrence has its own
 * continuation, even when the author shares a statement between branches.
 * A block is a range in execution order. Skip a nested body with step->next.
 * The same range can be emitted twice for a loop with an entry test. */
#pragma once

#include "tisa_shapes.h"

_Static_assert(TISA_NUM_VREGS <= 16, "t-ISA register sets must fit in a mask");

static inline uint16_t tisa_reg_bit(uint8_t r) {
    return r < TISA_NUM_VREGS ? (uint16_t)(1u << r) : 0;
}

/* A value can be demanded by a read in the block, by falling through
 * to its continuation, or by LEAVE going straight to the loop exit.
 * A funded loop binds the latter continuation within its paid body. */
typedef struct { uint16_t read, pass, escape; } TcIsaLiveness;

static inline uint16_t tisa_live(TcIsaLiveness d, uint16_t out, uint16_t leave) {
    return d.read | (d.pass & out) | (d.escape & leave);
}

static inline TcIsaLiveness tisa_before(TcIsaLiveness d, TcIsaLiveness after) {
    return (TcIsaLiveness){d.read | (d.pass & after.read), d.pass & after.pass,
                           d.escape | (d.pass & after.escape)};
}

typedef struct TcIsaStep TcIsaStep;
struct TcIsaStep {
    const TcIsaStmt *stmt;
    const TcIsaStep *next;
    union {
        const TcIsaStep *otherwise;  /* IF: first step after the true arm */
        uint16_t written;           /* loop: any register written by the body */
        struct { const TcIsaStep *pause; uint16_t written; } funded;
    } body;
    TcIsaLiveness after;              /* remaining steps of this block */
    TcIsaLiveness inside;             /* both arms before testing, or loop head */
};

static inline size_t tisa_step_count(const TcIsaStmt *s) {
    if (!s) return 0;
    if ((unsigned)s->kind >= TISA_LEN(tisa_controls)) return SIZE_MAX;
    size_t count = s->kind == TISA_CTRL_SEQ ? 0 : 1;
    const TcIsaControl *ctrl = &tisa_controls[s->kind];
    for (size_t i = 0; i < TISA_LEN(ctrl->parts); ++i) {
        const TcIsaPartInfo *part = &tisa_parts[ctrl->parts[i]];
        if (part->format != TISA_FORMAT_CHILD) continue;
        const void *slot = (const unsigned char *)s + part->offset;
        size_t n = tisa_step_count(*(const TcIsaStmt *const *)slot);
        if (n > SIZE_MAX - count) return SIZE_MAX;
        count += n;
    }
    return count;
}

/* Fill backwards from the end of a tisa_step_count-sized array. This also
 * flattens SEQ, leaving branches and loops as contiguous subranges. */
static inline TcIsaLiveness tisa_plan_steps(TcIsaStep **end, const TcIsaStmt *s,
                                         TcIsaLiveness after, uint16_t *written) {
    if (!s) return after;
    if (s->kind == TISA_CTRL_SEQ) {
        after = tisa_plan_steps(end, s->u.seq.second, after, written);
        return tisa_plan_steps(end, s->u.seq.first, after, written);
    }
    const TcIsaLiveness identity = {.pass = UINT16_MAX};
    TcIsaStep step = {.stmt = s, .next = *end, .after = after};
    TcIsaLiveness before = after;
    switch (s->kind) {
    case TISA_CTRL_INSTR: {
        const TcIsaInstr *i = &s->u.instr;
        uint16_t dst = tisa_ops[i->op].result == TISA_RESULT_NONE ? 0 : tisa_reg_bit(i->dst);
        *written |= dst;
        before.read = tisa_register_reads(i) | (after.read & ~dst);
        before.pass &= ~dst;
        before.escape &= ~dst;
        break;
    }
    case TISA_CTRL_IF: {
        TcIsaLiveness no = tisa_plan_steps(end, s->u.if_cond.else_branch, identity, written);
        step.body.otherwise = *end;
        TcIsaLiveness yes = tisa_plan_steps(end, s->u.if_cond.then_branch, identity, written);
        step.inside = (TcIsaLiveness){yes.read | no.read, yes.pass | no.pass, yes.escape | no.escape};
        before = tisa_before(step.inside, after);
        before.read |= tisa_reg_bit(s->u.if_cond.cond_reg);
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
        TcIsaLiveness inner = tisa_plan_steps(end, body, identity, &changes);
        step.body.written = changes;
        *written |= changes | index;
        /* For exit and controller reads E, the least solution of
         * H = E | inner.read | (inner.pass & H) is E | inner.read.
         * The index is initialized before the first iteration. */
        step.inside = (TcIsaLiveness){inner.read | index | bound | guard, UINT16_MAX, 0};
        before.read = (step.inside.read | after.read) & ~index;
        before.pass &= ~index;
        before.escape &= ~index;
        break;
    }
    case TISA_CTRL_FUNDED_LOOP: {
        uint16_t changes = 0;
        TcIsaLiveness pause = tisa_plan_steps(end, s->u.funded_loop.pause, identity, &changes);
        step.body.funded.pause = *end;
        TcIsaLiveness paid = tisa_plan_steps(end, s->u.funded_loop.body, identity, &changes);
        step.body.funded.written = changes;
        *written |= changes;
        /* The back edge contributes paid.pass & head. Its least fixed
         * point is already generated by the reads and the two exits. */
        step.inside = (TcIsaLiveness){paid.read | pause.read, pause.pass | paid.escape, 0};
        before = tisa_before(step.inside, after);
        break;
    }
    case TISA_CTRL_LEAVE:
        before = (TcIsaLiveness){.escape = UINT16_MAX};
        break;
    case TISA_CTRL_RETURN:
        before = (TcIsaLiveness){.read = tisa_reg_bit(s->u.ret.ret_reg)};
        break;
    case TISA_CTRL_FUND: break;
    case TISA_CTRL_SEQ: break;  /* handled above */
    }
    --(*end);
    **end = step;
    return before;
}
