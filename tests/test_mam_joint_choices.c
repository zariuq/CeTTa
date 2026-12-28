/* Enumerate the powerset independently and check the returned choices
 * in order. A conflict names two physical offers, even if they would
 * print the same answer. */
#include "../native/mam/cetta_mam_joint_choices.h"

#include <stdio.h>
#include <stdlib.h>

static bool check(unsigned n, uint64_t graph) {
    CettaMamChoices plan;
    uint64_t set = cetta_mam_choices_begin(&plan, n);
    uint64_t edges[64] = {0};
    for (unsigned i = 0; i < n; ++i)
        for (unsigned j = 0; j < i; ++j) {
            if (graph & 1) {
                edges[i] |= UINT64_C(1) << j;
                edges[j] |= UINT64_C(1) << i;
                cetta_mam_choices_exclude(&plan, i, j);
            }
            graph >>= 1;
        }
    CettaMamChoiceSearch cursor;
    cetta_mam_choices_start(&cursor, set);
    uint64_t w = 0, actual;
    for (uint64_t reverse = 0; reverse <= set; ++reverse) {
        uint64_t chosen = 0, blocked = 0;
        for (unsigned j = 0; j < n; ++j)
            if (!((reverse >> (n - j - 1)) & 1)) {
                chosen |= UINT64_C(1) << j;
                blocked |= edges[j];
            }
        if (chosen & blocked) continue;
        w += chosen != 0;
        if ((chosen | blocked) == set &&
            (!cetta_mam_choices_next(&plan, &cursor, &actual) || actual != chosen)) return false;
    }
    if (cetta_mam_choices_next(&plan, &cursor, &actual)) return false;
    for (uint64_t limit = 0; limit <= w + 1; ++limit) {
        CettaMamChoiceCharge charge = cetta_mam_choices_charge(&plan, set, limit);
        if (charge.cut != (limit < w) || (!charge.cut && charge.cost != w)) return false;
    }
    return true;
}

int main(void) {
    uint64_t tested = 0;
    for (unsigned n = 0; n <= 6; ++n) {
        uint64_t graphs = UINT64_C(1) << (n * (n + 1) / 2 - n);
        for (uint64_t graph = 0; graph < graphs; ++graph) {
            if (!check(n, graph)) {
                fprintf(stderr, "FAIL: %u offers, conflict graph %llu\n", n, (unsigned long long)graph);
                return EXIT_FAILURE;
            }
            ++tested;
        }
    }
    CettaMamChoices plan;
    uint64_t all = cetta_mam_choices_begin(&plan, 64);
    CettaMamChoiceSearch search;
    uint64_t actual;
    cetta_mam_choices_start(&search, all);
    if (all != UINT64_MAX || cetta_mam_choices_charge(&plan, all, UINT64_MAX).cost != UINT64_MAX ||
        !cetta_mam_choices_next(&plan, &search, &actual) || actual != all ||
        cetta_mam_choices_next(&plan, &search, &actual)) return EXIT_FAILURE;
    uint64_t including_empty = 1;
    for (unsigned k = 0; k < 64; k += 2) {
        cetta_mam_choices_exclude(&plan, k, k + 1);
        including_empty *= 3;
    }
    if (cetta_mam_choices_charge(&plan, all, UINT64_MAX).cost != including_empty - 1) return EXIT_FAILURE;
    cetta_mam_choices_start(&search, all);
    if (!cetta_mam_choices_next(&plan, &search, &actual) ||
        actual != UINT64_C(0x5555555555555555)) return EXIT_FAILURE;
    for (unsigned i = 0; i < 64; ++i)
        for (unsigned j = 0; j < i; ++j) cetta_mam_choices_exclude(&plan, i, j);
    cetta_mam_choices_start(&search, all);
    if (cetta_mam_choices_charge(&plan, all, UINT64_MAX).cost != 64) return EXIT_FAILURE;
    for (unsigned i = 0; i < 64; ++i)
        if (!cetta_mam_choices_next(&plan, &search, &actual) ||
            actual != (UINT64_C(1) << i)) return EXIT_FAILURE;
    if (cetta_mam_choices_next(&plan, &search, &actual)) return EXIT_FAILURE;
    /* Consecutive pairs of overlapping takes form a path. A small cut
     * need not count the whole family. With room, independent sets on
     * the path (including empty) obey the Fibonacci recurrence. */
    all = cetta_mam_choices_begin(&plan, 64);
    uint64_t previous = 1, count = 2;
    for (unsigned i = 1; i < 64; ++i) {
        cetta_mam_choices_exclude(&plan, i - 1, i);
        uint64_t before = count;
        count += previous;
        previous = before;
    }
    if (!cetta_mam_choices_charge(&plan, all, 100).cut ||
        !cetta_mam_choices_charge(&plan, all, count - 2).cut ||
        cetta_mam_choices_charge(&plan, all, count - 1).cost != count - 1)
        return EXIT_FAILURE;
    printf("PASS: %llu conflict graphs and four full-width families preserve maximal choices, order and work\n",
           (unsigned long long)tested);
    return EXIT_SUCCESS;
}
