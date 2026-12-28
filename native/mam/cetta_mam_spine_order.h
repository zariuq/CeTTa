#ifndef CETTA_MAM_SPINE_ORDER_H
#define CETTA_MAM_SPINE_ORDER_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>

/* A private index for one sort over immutable, acyclic terms. A view
 * returns zero to keep the original comparison, or a child and a frame.
 * Equal nonzero frames must satisfy cmp(a,b) = cmp(child(a),child(b)).
 * A frame is an exact identity, never just a hash. Neither frame nor
 * term numbers determine the order. The caller compares the residuals.
 *
 * A chain of n identical frames admits jumps of length 1, 3, 7, ...
 * formed by joining two consecutive jumps of equal length under one
 * more frame. Even a partially indexed run can cancel a common prefix.
 * All handles, including the children, expire together after the sort. */
typedef uint64_t (*CettaMamFrame)(const void *, uint32_t, uint32_t *);

typedef struct {
    uint32_t term, child, depth, jump, span;
} CettaMamRun;

typedef struct {
    CettaMamRun *slots;
    size_t capacity, used, count;
} CettaMamSpines;

static inline size_t cetta_mam_run_slot(const CettaMamSpines *m, uint32_t term) {
    size_t i = ((term ^ (term >> 16)) * UINT32_C(0x9e3779b9)) & (m->capacity - 1);
    while (m->slots[i].term && m->slots[i].term != term) i = (i + 1) & (m->capacity - 1);
    return i;
}

/* Build from the inside out. Before the reverse walk, jump is a link
 * back towards the root. The table stays in place during both walks. */
static inline CettaMamRun cetta_mam_run(CettaMamSpines *m, const void *context,
                                        CettaMamFrame view, uint64_t frame, uint32_t term) {
    CettaMamRun next = {0};
    uint32_t stack = 0, child = 0;
    while (term && view(context, term, &child) == frame) {
        size_t at = cetta_mam_run_slot(m, term);
        if (m->slots[at].term) {
            next = m->slots[at];
            term = 0;
        } else if (m->used >= m->capacity - m->capacity / 4) {
            term = 0;
        } else {
            ++m->used;
            m->slots[at] = (CettaMamRun){.term = term, .child = child, .jump = stack};
            stack = term;
            term = child;
        }
    }
    while (stack) {
        size_t at = cetta_mam_run_slot(m, stack);
        CettaMamRun here = m->slots[at];
        stack = here.jump;
        here.depth = next.depth + 1;
        here.span = 1;
        here.jump = here.child;
        if (next.span < next.depth) {
            CettaMamRun middle = m->slots[cetta_mam_run_slot(m, next.jump)];
            if (middle.span == next.span) {
                here.span += 2 * middle.span;
                here.jump = middle.jump;
            }
        }
        m->slots[at] = here;
        next = here;
    }
    return next;
}

static inline uint32_t cetta_mam_descend(const CettaMamSpines *m, CettaMamRun run, uint32_t steps) {
    while (steps) {
        uint32_t n = run.span <= steps ? run.span : 1;
        uint32_t next = n == 1 ? run.child : run.jump;
        if (n == steps) return next;
        steps -= n;
        run = m->slots[cetta_mam_run_slot(m, next)];
    }
    return run.term;
}

static inline void cetta_mam_spine_reserve(CettaMamSpines *m) {
    size_t size = 64;
    while (size / 2 < m->count && size <= UINT32_MAX / 2) size *= 2;
    free(m->slots);
    m->slots = calloc(size, sizeof *m->slots);
    m->capacity = m->slots ? size : 0;
    m->used = 0;
    m->count = 0;
}

/* No index for short lists or isolated wrappers. Limit space in
 * proportion to the batch. On saturation or allocation failure keep
 * stripping equal frames one at a time, without recursion. */
static inline void cetta_mam_cancel_spines(CettaMamSpines *m, const void *context,
                                           CettaMamFrame view, uint32_t *a, uint32_t *b) {
    while (*a && *b && *a != *b) {
        uint32_t x = 0, y = 0;
        uint64_t frame = view(context, *a, &x);
        if (!frame || view(context, *b, &y) != frame) return;
        /* A common outer wrapper around many different runs can take
         * a slot for every key without letting us skip a single edge.
         * Admit a run only when both sides can cancel at least twice. */
        uint32_t unused = 0;
        if (m && (m->slots || m->count >= 32) && x && y &&
            view(context, x, &unused) == frame && view(context, y, &unused) == frame) {
            if (!m->slots) cetta_mam_spine_reserve(m);
            if (m->slots) {
                CettaMamRun left = cetta_mam_run(m, context, view, frame, *a);
                CettaMamRun right = cetta_mam_run(m, context, view, frame, *b);
                if (left.depth && right.depth) {
                    uint32_t n = left.depth < right.depth ? left.depth : right.depth;
                    x = cetta_mam_descend(m, left, n);
                    y = cetta_mam_descend(m, right, n);
                }
            }
        }
        *a = x;
        *b = y;
    }
}

#endif
