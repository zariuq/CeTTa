#ifndef CETTA_MAM_PLACE_HEAD_H
#define CETTA_MAM_PLACE_HEAD_H

#include "cetta_mam_place.h"
#include <string.h>

/* A borrowed application spine. The next argument is at the top.
 * The part below base belongs to a suspended strict operation. A
 * host interprets the head and supplies its own reduction permissions.
 * The scratch arrays belong to one walk and never move during it.
 * The head and all outputs are non-null, including arg and moved.
 * A nonzero room requires a writable array of that many places. */
typedef struct {
    CettaMamPlace term;
    CettaMamPlace *args;
    unsigned count, base, room;
    uint32_t label;
} CettaMamPlaceHead;

typedef struct {
    CettaMamPlace op;
    unsigned base, count;
    uint32_t label;
} CettaMamPlaceDemand;

typedef enum {
    CETTA_MAM_HEAD_READY,
    CETTA_MAM_HEAD_NEXT,
    CETTA_MAM_HEAD_DEMAND,
    CETTA_MAM_HEAD_DEFER
} CettaMamHeadAction;

typedef CettaMamHeadAction (*CettaMamHeadStep)(void *, CettaMamPlaceHead *, bool,
                                              CettaMamPlace *, bool *);
typedef bool (*CettaMamHeadResume)(void *, CettaMamPlaceHead *, CettaMamPlaceDemand);

static inline bool cetta_mam_place_head_push(CettaMamPlaceHead *h, CettaMamPlace fn,
                                             CettaMamPlace arg) {
    if (h->count >= h->room) return false;
    h->args[h->count++] = arg;
    h->term = fn;
    return true;
}

static inline bool cetta_mam_place_head_arg(const CettaMamPlaceHead *h, unsigned i,
                                            CettaMamPlace *arg) {
    if (h->base > h->count || i >= h->count - h->base) return false;
    *arg = h->args[h->count-1-i];
    return true;
}

/* Compare calls in one fixed context. Node keys are borrowed from one
 * view. Peel outer applications first, stopping at a shared function,
 * a non-application or the requested depth. A client can retain the
 * edges for proof construction, or just read the size of the suffix
 * starting at the first differing argument in application order.
 * This only records the shape of the question. The host still needs
 * a reason to compare the heads and to admit each argument. */
typedef struct { uint64_t function, argument; } CettaMamApplication;
typedef struct {
    uint64_t left, right;
    unsigned count, different, suffix;
} CettaMamCallSpan;
typedef bool (*CettaMamReadApplication)(void *, uint64_t, CettaMamApplication *);
typedef bool (*CettaMamSameArgument)(uint64_t, uint64_t);
typedef void (*CettaMamSaveEdge)(void *, unsigned, uint64_t, uint64_t, bool);

static inline CettaMamCallSpan cetta_mam_align_calls(void *view, uint64_t left, uint64_t right,
        unsigned limit, CettaMamReadApplication read, CettaMamSameArgument same,
        void *edges, CettaMamSaveEdge save) {
    CettaMamCallSpan span = {.left = left, .right = right};
    while (span.left != span.right && span.count < limit) {
        CettaMamApplication a, b;
        if (!read(view, span.left, &a) || !read(view, span.right, &b)) break;
        bool differs = a.argument != b.argument && (!same || !same(a.argument, b.argument));
        if (save) save(edges, span.count, span.left, span.right, differs);
        ++span.count;
        if (differs) {
            ++span.different;
            span.suffix = span.count;
        }
        span.left = a.function;
        span.right = b.function;
    }
    return span;
}

/* A host may recognize a body that immediately calls another function.
 * The body supplies each operand from a fixed node, the current lexical
 * scope, or one of the arguments it just received. Slot zero is the
 * innermost binder. A borrowed argument keeps its own scope. */
typedef enum {
    CETTA_MAM_OPERAND_GLOBAL,
    CETTA_MAM_OPERAND_LOCAL,
    CETTA_MAM_OPERAND_INPUT
} CettaMamOperandKind;

typedef struct {
    uint64_t syntax;
    uint32_t slot;
    CettaMamOperandKind kind;
} CettaMamPlaceOperand;

enum { CETTA_MAM_FORWARD_ARGS = 8 };

/* operands[0] is the head. The remaining entries are in stack order,
 * last argument first. Read the entire prefix before moving anything.
 * A declined operation leaves both the spine and its head unchanged. */
static inline bool cetta_mam_place_head_forward(CettaMamPlaceHead *h, unsigned take,
        const CettaMamPlaceOperand *operands, unsigned count, uint64_t local) {
    if (!operands || count > CETTA_MAM_FORWARD_ARGS || h->base > h->count ||
        h->count > h->room || take > h->count - h->base ||
        count > h->room - (h->count - take) || (h->room && !h->args)) return false;
    unsigned start = h->count - take;
    CettaMamPlace values[1 + CETTA_MAM_FORWARD_ARGS];
    for (unsigned i = 0; i <= count; ++i) {
        const CettaMamPlaceOperand *p = operands + i;
        switch (p->kind) {
        case CETTA_MAM_OPERAND_GLOBAL:
            values[i] = (CettaMamPlace){p->syntax, 0};
            break;
        case CETTA_MAM_OPERAND_LOCAL:
            values[i] = (CettaMamPlace){p->syntax, local};
            break;
        case CETTA_MAM_OPERAND_INPUT:
            if (p->slot >= take) return false;
            values[i] = h->args[start + p->slot];
            break;
        default: return false;
        }
    }
    h->term = values[0];
    if (count) memcpy(h->args + start, values + 1, count * sizeof(*values));
    h->count = start + count;
    return true;
}

/* Select a constructor argument, restoring any arguments of the
 * projected value. */
static inline bool cetta_mam_place_head_select(CettaMamPlaceHead *h, CettaMamPlaceDemand parent,
                                               unsigned i) {
    CettaMamPlace field;
    if (parent.count != h->base || parent.base > parent.count ||
        !cetta_mam_place_head_arg(h,i,&field)) return false;
    h->term = field;
    h->count = parent.count;
    h->base = parent.base;
    return true;
}

static inline void cetta_mam_place_reverse(CettaMamPlace *items, unsigned count) {
    for (unsigned i = 0; i < count/2; ++i) {
        CettaMamPlace saved = items[i];
        items[i] = items[count-1-i];
        items[count-1-i] = saved;
    }
}

/* Replace a saturated operator with its chosen right side applied
 * to the first keep supplied arguments and the last fields arguments
 * of the exposed constructor. Any trailing applications remain below
 * both groups. The rotation keeps each group's application order. */
static inline bool cetta_mam_place_head_replace(CettaMamPlaceHead *h, CettaMamPlaceDemand parent,
                                                unsigned arity, unsigned keep, unsigned fields,
                                                CettaMamPlace rhs) {
    if (parent.count != h->base || parent.base > parent.count || h->base > h->count ||
        arity > parent.count - parent.base || keep > arity || fields > h->count - h->base)
        return false;
    unsigned start = parent.count - arity;
    if (fields <= arity - keep || !keep) {
        /* When the new spine fits below the saved fields, copy each
         * range directly to its final position. */
        if (keep && fields != arity - keep)
            memmove(h->args+start+fields, h->args+parent.count-keep, keep * sizeof(*h->args));
        if (fields) memmove(h->args+start, h->args+parent.count, fields * sizeof(*h->args));
    } else {
        memmove(h->args+start, h->args+parent.count-keep, keep * sizeof(*h->args));
        memmove(h->args+start+keep, h->args+parent.count, fields * sizeof(*h->args));
        cetta_mam_place_reverse(h->args+start, keep);
        cetta_mam_place_reverse(h->args+start+keep, fields);
        cetta_mam_place_reverse(h->args+start, keep+fields);
    }
    h->term = rhs;
    h->base = parent.base;
    h->count = start + keep + fields;
    return true;
}

/* A step can demand a strict operand while retaining the operator and
 * its complete spine. A successful resumption contracts that operator.
 * Resource exhaustion and an unsupported shape leave the trial open.
 * A failed attempt's private scratch must not be used as evidence.
 * The caller initializes moved. It is set when a contraction occurs.
 * next is required. A demand additionally requires resume and a
 * writable frame array of the specified room. The host owns view. */
static inline bool cetta_mam_place_head_run(void *view, CettaMamPlaceHead *h, bool *moved,
                                           CettaMamPlaceDemand *frames, unsigned room, unsigned turns,
                                           CettaMamHeadStep next, CettaMamHeadResume resume) {
    unsigned depth = 0;
    if (!h || !moved || !next || h->base > h->count || h->count > h->room ||
        (h->room && !h->args)) return false;
    while (turns--) {
        CettaMamPlace focus = {0};
        CettaMamHeadAction action = next(view,h,depth != 0,&focus,moved);
        if (h->base > h->count || h->count > h->room) return false;
        switch (action) {
        case CETTA_MAM_HEAD_NEXT:
            break;
        case CETTA_MAM_HEAD_DEMAND:
            if (depth == room || !frames || !resume) return false;
            frames[depth++] = (CettaMamPlaceDemand){h->term,h->base,h->count,h->label};
            h->term = focus;
            h->base = h->count;
            break;
        case CETTA_MAM_HEAD_READY:
            if (!depth) return true;
            if (!resume(view,h,frames[--depth])) return false;
            *moved = true;
            break;
        case CETTA_MAM_HEAD_DEFER:
        default: return false;
        }
    }
    return false;
}

#endif
