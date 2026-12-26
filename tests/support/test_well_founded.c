/* Independent alternating reduct and a signed chain with no fixed depth bound. */
#include "support_v1.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    unsigned head, positive, negative;
} Rule;

/* Least positive closure after discarding rules defeated by the assumption. */
static unsigned reduct(const Rule *rules, unsigned nrules, unsigned assumed) {
    unsigned set = 0, old;
    do {
        old = set;
        for (unsigned i = 0; i < nrules; ++i) {
            Rule r = rules[i];
            if (!(r.negative & assumed) && !(r.positive & ~set))
                set |= 1u << r.head;
        }
    } while (old != set);
    return set;
}

static void check(unsigned n, const Rule *rs, unsigned count) {
    SupportGraph *g = support_new(n);
    assert(g);
    SupportGuard guards[256];
    uint32_t ng = 0;
    for (unsigned i = 0; i < count; ++i) {
        uint32_t body[16], k = 0;
        for (uint32_t a = 0; a < n; ++a) {
            if (rs[i].positive & (1u << a))
                body[k++] = a;
            if (rs[i].negative & (1u << a))
                guards[ng++] = (SupportGuard){i, a};
        }
        if (k && i % 2)
            body[k++] = body[0];
        if (ng && guards[ng - 1].justification == i && i % 3) {
            guards[ng] = guards[ng - 1];
            ++ng;
        }
        assert(support_add(g, rs[i].head, body, k) == i);
    }
    unsigned certain = 0, possible = (1u << n) - 1;
    for (;;) {
        unsigned lo = reduct(rs, count, possible), hi = reduct(rs, count, certain);
        if (lo == certain && hi == possible)
            break;
        certain = lo;
        possible = hi;
    }
    /* Reading a guarded interpretation preserves an existing positive one. */
    uint32_t *missing, len;
    assert(support_recheck(g, NULL, NULL, NULL, &missing, &len));
    free(missing);
    unsigned positive = 0;
    for (unsigned a = 0; a < n; ++a)
        if (support_has_source(g, a))
            positive |= 1u << a;
    SupportTruth truth[6];
    assert(support_well_founded(g, guards, ng, truth));
    for (unsigned a = 0; a < n; ++a) {
        unsigned bit = 1u << a;
        SupportTruth wanted = (certain & bit) ? SUPPORT_TRUE :
                              (possible & bit) ? SUPPORT_UNDECIDED : SUPPORT_FALSE;
        assert(truth[a] == wanted);
        assert(support_has_source(g, a) == !!(positive & bit));
    }
    support_free(g);
}

static void chain(uint32_t n) {
    SupportGraph *g = support_new(n);
    SupportGuard *guards = calloc(n, sizeof(*guards));
    SupportTruth *truth = calloc(n, sizeof(*truth));
    assert(g && guards && truth);
    /* A positive self-loop has no proof. Every subsequent value negates
     * the previous one. There are no independent facts. */
    uint32_t zero = 0;
    assert(support_add(g, 0, &zero, 1) == 0);
    for (uint32_t a = 1; a < n; ++a) {
        assert(support_add(g, a, NULL, 0) == a);
        guards[a-1] = (SupportGuard){a, a-1};
    }
    assert(support_well_founded(g, guards, n - 1, truth));
    for (uint32_t a = 0; a < n; ++a)
        assert(truth[a] == (a % 2 ? SUPPORT_TRUE : SUPPORT_FALSE));
    guards[n-1] = (SupportGuard){n, 0};
    assert(!support_well_founded(g, guards, n, truth));
    guards[n-1] = (SupportGuard){0, n};
    assert(!support_well_founded(g, guards, n, truth));
    assert(truth[0] == SUPPORT_FALSE && truth[1] == SUPPORT_TRUE);
    support_free(g);
    free(guards);
    free(truth);
}

/* Independent threshold oracle. A free input has an odd loop. The
 * minimum and maximum possible sums bound all its uses, including
 * repeated wires. Subtract from the target so sums cannot overflow. */
static void threshold(const SupportTerm *terms, uint32_t n,
                      uint64_t bound, unsigned known, unsigned open) {
    SupportGraph *g = support_new(7);
    SupportGuard guards[6];
    uint32_t ng = 0;
    assert(g);
    for (unsigned i = 0; i < 6; ++i) {
        if ((known | open) & (1u << i)) {
            uint32_t j = support_add(g, i, NULL, 0);
            assert(j != UINT32_MAX);
            if (!(known & (1u << i)))
                guards[ng++] = (SupportGuard){j, i};
        }
    }
    uint64_t lo = bound, hi = bound;
    for (uint32_t i = 0; i < n; ++i) {
        uint64_t w = terms[i].weight;
        if (known & (1u << terms[i].atom))
            lo -= w < lo ? w : lo;
        if ((known | open) & (1u << terms[i].atom))
            hi -= w < hi ? w : hi;
    }
    assert(support_threshold(g, 6, terms, n, bound));
    SupportTruth *out = calloc(support_atoms(g), sizeof(*out));
    assert(out && support_well_founded(g, guards, ng, out));
    assert(out[6] == (!lo ? SUPPORT_TRUE : hi ? SUPPORT_FALSE : SUPPORT_UNDECIDED));
    free(out);
    support_free(g);
}

static void thresholds(void) {
    threshold(NULL, 0, 0, 0, 0);
    threshold(NULL, 0, 1, 0, 0);
    SupportTerm wide[] = {{0, UINT64_MAX - 1}, {1, 1}, {1, 1}, {2, 0}};
    for (unsigned mask = 0; mask < 4; ++mask)
        threshold(wide, 4, UINT64_MAX, mask, 2);
    uint32_t seed = 41;
    for (unsigned k = 0; k < 4096; ++k) {
        SupportTerm terms[13];
        unsigned n = 1u + k % 13u;
        for (unsigned i = 0; i < n; ++i) {
            seed = seed * 1664525u + 1013904223u;
            terms[i] = (SupportTerm){(seed >> 17) % 6u, (seed >> 5) % 33u};
        }
        threshold(terms, n, (seed >> 11) % (20u * n), seed & 63u, (seed >> 6) & 63u);
    }

    /* A threshold requiring its own conclusion is not a source for it. */
    SupportGraph *g = support_new(2);
    assert(g && support_add(g, 0, NULL, 0) != UINT32_MAX);
    assert(support_threshold(g, 1, (SupportTerm[]){{0, 8}, {1, 5}}, 2, 9));
    SupportTruth *out = calloc(support_atoms(g), sizeof(*out));
    assert(out && support_well_founded(g, NULL, 0, out));
    assert(out[0] == SUPPORT_TRUE && out[1] == SUPPORT_FALSE);
    free(out);
    support_free(g);
}

int main(void) {
    thresholds();
    check(0, NULL, 0);
    /* Every subset of the 18 rules on two atoms whose two body
     * positions are independently positive, negative or absent. */
    Rule choices[18], rules[18];
    for (unsigned i = 0; i < 18; ++i) {
        unsigned x = i % 3, y = (i / 3) % 3;
        choices[i] = (Rule){i / 9, (x == 1) + 2 * (y == 1), (x == 2) + 2 * (y == 2)};
    }
    for (unsigned program = 0; program < (1u << 18); ++program) {
        unsigned n = 0;
        for (unsigned i = 0; i < 18; ++i)
            if (program & (1u << i))
                rules[n++] = choices[i];
        check(2, rules, n);
    }
    /* Several components, contradictory guards and alternative supports. */
    uint32_t x = 531;
    for (unsigned i = 0; i < 6000; ++i) {
        for (unsigned j = 0; j < 18; ++j) {
            x = x * 1664525u + 1013904223u;
            rules[j] = (Rule){(x >> 24) % 6, (x & x >> 6) & 63, (x >> 12 & x >> 18) & 63};
        }
        check(6, rules, i % 18 + 1);
    }
    chain(65536);
    puts("PASS: well-founded bounds agree with alternating reducts and preserve other observations");
    return 0;
}
