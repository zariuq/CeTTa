#include "condition_graph.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct Block {
    struct Block *older;
    max_align_t data[];
} Block;

typedef struct {
    Block *top;
    size_t requests, refuse;
} Store;

static void *allocate(void *ctx, size_t bytes) {
    Store *store = ctx;
    if (++store->requests == store->refuse)
        return NULL;
    Block *b = malloc(sizeof(*b) + bytes);
    assert(b);
    b->older = store->top;
    store->top = b;
    return b->data;
}

static void drop(Store *s) {
    while (s->top) {
        Block *b = s->top;
        s->top = b->older;
        free(b);
    }
}

static bool observe(CettaConditionGraph *g, CettaCondition root, unsigned bits) {
    uint64_t before = UINT64_MAX;
    while (root > 1) {
        assert(root != CETTA_CONDITION_FAILED && (root >> 1) <= g->count);
        CettaDecision d = cetta_condition_read(g, root);
        assert(d.question && d.question < before && d.no != d.yes);
        assert((d.no >> 1) < (root >> 1) && (d.yes >> 1) < (root >> 1));
        before = d.question;
        root = (bits >> ((d.question - 1) % 32)) & 1u ? d.yes : d.no;
    }
    return root == CETTA_ALWAYS;
}

/* Construct every three-variable function from its truth table.
 * The table is an independent oracle for every pair of functions. */
static void truth_tables(void) {
    Store s = {0};
    CettaConditionGraph g = {.context = &s, .allocate = allocate};
    CettaCondition terms[8], f[256];
    for (unsigned i = 0; i < 8; ++i) {
        terms[i] = CETTA_ALWAYS;
        for (unsigned j = 0; j < 3; ++j) {
            CettaCondition q = cetta_condition_question(&g, j + 1);
            terms[i] = cetta_condition_and(&g, terms[i],
                                          i & (1u << j) ? q : cetta_condition_not(q));
        }
    }
    for (unsigned i = 0; i < 256; ++i) {
        f[i] = CETTA_NEVER;
        for (unsigned j = 0; j < 8; ++j)
            if (i & (1u << j))
                f[i] = cetta_condition_or(&g, f[i], terms[j]);
        for (unsigned j = 0; j < 8; ++j)
            assert(observe(&g, f[i], j) == ((i >> j) & 1u));
    }
    for (unsigned i = 0; i < 256; ++i) {
        assert(cetta_condition_not(f[i]) == f[255 - i]);
        for (unsigned j = 0; j < 256; ++j) {
            assert(cetta_condition_and(&g, f[i], f[j]) == f[i & j]);
            assert(cetta_condition_or(&g, f[i], f[j]) == f[i | j]);
        }
    }
    assert(f[255] == CETTA_ALWAYS && f[0] == CETTA_NEVER);
    drop(&s);
}

/* For each position of the existence query the possible answers are
 * exactly the valuations satisfying every instance => existence. */
static void families(void) {
    Store s = {0};
    CettaConditionGraph g = {.context = &s, .allocate = allocate};
    for (unsigned first = 0; first <= 4; ++first) {
        CettaConditionFamily family = {0};
        CettaCondition values[4], present = CETTA_NEVER;
        for (unsigned i = 0; i <= 4; ++i) {
            if (i == first)
                present = cetta_condition_family(&g, &family, cetta_condition_question(&g, 5));
            if (i < 4)
                values[i] = cetta_condition_instance(&g, &family, cetta_condition_question(&g, i+1));
        }
        assert(cetta_condition_family(&g, &family, present) == present);
        for (unsigned bits = 0; bits < 32; ++bits) {
            unsigned result = observe(&g, present, bits) << 4;
            for (unsigned i = 0; i < 4; ++i)
                result |= observe(&g, values[i], bits) << i;
            assert((result & 16) || !result);
            if ((bits & 16) || !bits)
                assert(result == bits);
        }
    }
    drop(&s);
}

static size_t chain(unsigned depth, size_t refusal) {
    Store s = {.refuse = refusal};
    CettaConditionGraph g = {.context = &s, .allocate = allocate};
    CettaCondition x = cetta_condition_question(&g, 1);
    if (x == CETTA_CONDITION_FAILED)
        x = cetta_condition_question(&g, 1);
    CettaCondition all = CETTA_ALWAYS;
    for (unsigned i = 2; i <= depth; ++i) {
        CettaCondition q = cetta_condition_question(&g, i);
        if (q == CETTA_CONDITION_FAILED)
            q = cetta_condition_question(&g, i);
        CettaCondition next = cetta_condition_and(&g, all, q);
        if (next == CETTA_CONDITION_FAILED)
            next = cetta_condition_and(&g, all, q);
        assert(next != CETTA_CONDITION_FAILED);
        all = next;
    }
    CettaCondition full = cetta_condition_and(&g, all, x);
    if (full == CETTA_CONDITION_FAILED)
        full = cetta_condition_and(&g, all, x);
    assert(observe(&g, full, UINT32_MAX) && !observe(&g, full, UINT32_MAX - 1));
    assert(cetta_condition_and(&g, full, cetta_condition_not(full)) == CETTA_NEVER);
    assert(cetta_condition_or(&g, full, cetta_condition_not(full)) == CETTA_ALWAYS);
    assert(g.count <= 3u * depth);
    drop(&s);
    return s.requests;
}

int main(void) {
    truth_tables();
    families();
    chain(40000, 0);
    size_t n = chain(512, 0);
    for (size_t i = 1; i <= n; ++i)
        assert(chain(512, i) == n + 1);
    printf("PASS: all 65536 pairs of three-variable truth tables, deep conditions and %zu refusals\n", n);
}
