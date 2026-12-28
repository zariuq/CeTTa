#ifndef CETTA_CONDITION_GRAPH_H
#define CETTA_CONDITION_GRAPH_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Finite Boolean combinations of open questions. A question has a
 * positive number in one graph. The client decides which observations
 * denote the same question. Larger numbers are tested first. */
typedef uint32_t CettaCondition;
#define CETTA_CONDITION_FAILED UINT32_MAX
enum { CETTA_NEVER = 0, CETTA_ALWAYS = 1 };

typedef struct {
    uint32_t question;
    CettaCondition no, yes;
} CettaDecision;

/* The allocator supplies aligned, disjoint storage that stays live
 * through the last observation of this graph. Start with zeroed fields
 * apart from allocate and context. Failure publishes no new root. */
typedef struct {
    void *(*allocate)(void *context, size_t bytes);
    void *context;
    CettaDecision *nodes;
    struct CettaConditionEntry *entries;
    struct CettaConditionFrame *stack;
    size_t count, capacity, used, slots, depth;
} CettaConditionGraph;

static inline CettaCondition cetta_condition_not(CettaCondition x) {
    return x == CETTA_CONDITION_FAILED ? x : x ^ 1u;
}

CettaCondition cetta_condition_question(CettaConditionGraph *, uint32_t question);
CettaCondition cetta_condition_and(CettaConditionGraph *, CettaCondition, CettaCondition);
static inline CettaCondition cetta_condition_or(CettaConditionGraph *g,
                                                CettaCondition a, CettaCondition b) {
    return cetta_condition_not(cetta_condition_and(g, cetta_condition_not(a),
                                                    cetta_condition_not(b)));
}

/* Given a nonconstant edge, return its two cofactors. Children precede
 * their parent in the node array. The low bit complements an edge. */
static inline CettaDecision cetta_condition_read(const CettaConditionGraph *g, CettaCondition x) {
    CettaDecision node = g->nodes[(x >> 1) - 1];
    node.no ^= x & 1u;
    node.yes ^= x & 1u;
    return node;
}

#endif
