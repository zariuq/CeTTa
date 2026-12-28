#include "condition_graph.h"

#include <string.h>

/* Nonzero questions index reduced decisions. Question zero memoizes
 * conjunctions of two nonconstant edges. Neither kind uses (0,0,_). */
typedef struct CettaConditionEntry {
    CettaDecision key;
    CettaCondition value;
} Entry;

typedef struct CettaConditionFrame {
    CettaDecision key;
    CettaCondition low;
} Frame;

static Entry *find(Entry *entries, size_t slots, CettaDecision key) {
    uint64_t h = key.question * UINT64_C(0x9e3779b97f4a7c15) +
                 key.no * UINT64_C(0xbf58476d1ce4e5b9) + key.yes * UINT64_C(0x94d049bb133111eb);
    size_t i = (h ^ (h >> 32)) & (slots - 1);
    for (;;) {
        CettaDecision k = entries[i].key;
        if ((!k.question && !k.no) ||
            (k.question == key.question && k.no == key.no && k.yes == key.yes))
            return &entries[i];
        i = (i + 1) & (slots - 1);
    }
}

static bool reserve(CettaConditionGraph *g) {
    if (g->used < g->slots / 2)
        return true;
    size_t n = g->slots ? 2 * g->slots : 16;
    if (n <= g->slots || n > SIZE_MAX / sizeof(Entry))
        return false;
    Entry *next = g->allocate(g->context, n * sizeof(*next));
    if (!next)
        return false;
    memset(next, 0, n * sizeof(*next));
    for (size_t i = 0; i < g->slots; ++i) {
        Entry e = g->entries[i];
        if (e.key.question || e.key.no)
            *find(next, n, e.key) = e;
    }
    g->entries = next;
    g->slots = n;
    return true;
}

static void *extend(CettaConditionGraph *g, const void *old, size_t *capacity, size_t width) {
    size_t n = *capacity ? *capacity * 2 : 8;
    if (n <= *capacity || n > SIZE_MAX / width)
        return NULL;
    void *fresh = g->allocate(g->context, n * width);
    if (fresh) {
        if (*capacity)
            memcpy(fresh, old, *capacity * width);
        *capacity = n;
    }
    return fresh;
}

/* Complement both children to make the low edge positive. A function
 * and its complement then share the entire diagram, including the root. */
static CettaCondition decision(CettaConditionGraph *g, uint32_t question,
                               CettaCondition no, CettaCondition yes) {
    if (no == yes)
        return no;
    if (!reserve(g))
        return CETTA_CONDITION_FAILED;
    uint32_t neg = no & 1u;
    CettaDecision key = {question, no ^ neg, yes ^ neg};
    Entry *slot = find(g->entries, g->slots, key);
    if (!slot->key.question) {
        if (g->count >= (UINT32_MAX >> 1) - 1u)
            return CETTA_CONDITION_FAILED;
        if (g->count == g->capacity) {
            CettaDecision *next = extend(g, g->nodes, &g->capacity, sizeof(*next));
            if (!next)
                return CETTA_CONDITION_FAILED;
            g->nodes = next;
        }
        g->nodes[g->count++] = key;
        *slot = (Entry){key, (CettaCondition)g->count << 1};
        ++g->used;
    }
    return slot->value ^ neg;
}

CettaCondition cetta_condition_question(CettaConditionGraph *g, uint32_t question) {
    return question ? decision(g, question, CETTA_NEVER, CETTA_ALWAYS) : CETTA_CONDITION_FAILED;
}

/* Split on the outermost question of either operand. A suffix that
 * does not depend on it participates unchanged in both computations. */
static uint32_t split(const CettaConditionGraph *g, CettaDecision pair, bool high,
                      CettaCondition *a, CettaCondition *b) {
    CettaDecision left = cetta_condition_read(g, pair.no);
    CettaDecision right = cetta_condition_read(g, pair.yes);
    uint32_t top = left.question > right.question ? left.question : right.question;
    *a = left.question == top ? (high ? left.yes : left.no) : pair.no;
    *b = right.question == top ? (high ? right.yes : right.no) : pair.yes;
    return top;
}

CettaCondition cetta_condition_and(CettaConditionGraph *g, CettaCondition a, CettaCondition b) {
    if (a == CETTA_CONDITION_FAILED || b == CETTA_CONDITION_FAILED)
        return CETTA_CONDITION_FAILED;
    size_t n = 0;
    for (;;) {
        if (a > b) {
            CettaCondition t = a;
            a = b;
            b = t;
        }
        CettaCondition result;
        if (!a || a == (b ^ 1u))
            result = CETTA_NEVER;
        else if (a == CETTA_ALWAYS || a == b)
            result = b;
        else {
            CettaDecision key = {0, a, b};
            Entry *slot = find(g->entries, g->slots, key);
            if (!slot->key.no) {
                if (n == g->depth) {
                    Frame *next = extend(g, g->stack, &g->depth, sizeof(*next));
                    if (!next)
                        return CETTA_CONDITION_FAILED;
                    g->stack = next;
                }
                g->stack[n++] = (Frame){key, CETTA_CONDITION_FAILED};
                split(g, key, false, &a, &b);
                continue;
            }
            result = slot->value;
        }
        for (;;) {
            if (!n)
                return result;
            Frame *f = &g->stack[n - 1];
            uint32_t top = split(g, f->key, true, &a, &b);
            if (f->low == CETTA_CONDITION_FAILED) {
                f->low = result;
                break;
            }
            result = decision(g, top, f->low, result);
            if (result == CETTA_CONDITION_FAILED || !reserve(g))
                return CETTA_CONDITION_FAILED;
            *find(g->entries, g->slots, f->key) = (Entry){f->key, result};
            ++g->used;
            --n;
        }
    }
}
