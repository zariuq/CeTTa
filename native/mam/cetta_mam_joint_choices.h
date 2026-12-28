#ifndef CETTA_MAM_JOINT_CHOICES_H
#define CETTA_MAM_JOINT_CHOICES_H

#include <stdbool.h>
#include <stdint.h>

/* A finite family of distinct offers with symmetric pairwise exclusions.
 * The numbered slots are the caller's, in the caller's order. No comparison
 * of the answers themselves is implied. Only use this representation where
 * joint admissibility is equivalent to the absence of a conflicting pair.
 *
 * One word holds a frontier. The caller retains its general search for
 * larger families or for conditions on more than one offer at a time.
 * See Machines.Cursor.JointChoices for the two different recurrences. */
typedef struct {
    uint64_t fits[64];
} CettaMamChoices;

typedef struct {
    uint64_t remaining, skipped, selected;
} CettaMamChoiceBranch;

typedef struct {
    CettaMamChoiceBranch pending[65];
    uint32_t length;
} CettaMamChoiceSearch;

/* Index of the first set bit of a nonzero word. */
static inline uint32_t cetta_mam_choice_first(uint64_t set) {
    uint32_t i = 0;
    while (!(set & 1u)) { set >>= 1; ++i; }
    return i;
}

static inline uint64_t cetta_mam_choices_begin(CettaMamChoices *plan, uint32_t size) {
    if (size > 64) return 0;
    uint64_t all = size == 64 ? UINT64_MAX : (UINT64_C(1) << size) - 1;
    for (uint32_t i = 0; i < size; ++i) plan->fits[i] = all ^ (UINT64_C(1) << i);
    return all;
}

static inline void cetta_mam_choices_exclude(CettaMamChoices *plan, uint32_t i, uint32_t j) {
    plan->fits[i] &= ~(UINT64_C(1) << j);
    plan->fits[j] &= ~(UINT64_C(1) << i);
}

/* Count *nonempty* feasible subsets. The universe fits in one word:
 * even the full powerset minus the empty subset fits in uint64_t.
 * A cut carries no cost. Propagate the remaining allowance to each
 * child, including when a component count is multiplied. The local
 * memo records only exact counts, checked by the full frontier key. */
typedef struct {
    uint64_t keys[64], counts[64];
} CettaMamChoiceCounts;

typedef struct {
    uint64_t cost;
    bool cut;
} CettaMamChoiceCharge;

static inline CettaMamChoiceCharge cetta_mam_choices_count(
        const CettaMamChoices *plan, uint64_t set, uint64_t limit,
        CettaMamChoiceCounts *memo) {
    CettaMamChoiceCharge cut = {0, true};
    if (!set) return (CettaMamChoiceCharge){0, false};
    if (!limit) return cut;
    uint32_t first = cetta_mam_choice_first(set);
    if (memo->keys[first] == set)
        return memo->counts[first] > limit ? cut :
            (CettaMamChoiceCharge){memo->counts[first], false};

    /* The connected component of the first vertex in the conflict graph. */
    uint64_t seed = UINT64_C(1) << first;
    uint64_t seen = 0, frontier = seed;
    while (frontier) {
        uint32_t i = cetta_mam_choice_first(frontier);
        seen |= UINT64_C(1) << i;
        frontier = (frontier | (set & ~plan->fits[i])) & ~seen;
    }
    uint64_t rest = set ^ seed, cost = 0;
    if (seen == seed) {
        CettaMamChoiceCharge part = cetta_mam_choices_count(plan, rest, (limit - 1) / 2, memo);
        if (part.cut) return cut;
        cost = 2 * part.cost + 1;
    } else if (seen != set) {
        /* Both components are nonempty. The other contributes at
         * least one offer, so 2 * left + 1 must already fit. */
        CettaMamChoiceCharge left = cetta_mam_choices_count(plan, seen, (limit - 1) / 2, memo);
        if (left.cut) return cut;
        uint64_t remaining = (limit - left.cost) / (left.cost + 1);
        CettaMamChoiceCharge right = cetta_mam_choices_count(plan, set ^ seen, remaining, memo);
        if (right.cut) return cut;
        cost = left.cost + (left.cost + 1) * right.cost;
    } else {
        CettaMamChoiceCharge skip = cetta_mam_choices_count(plan, rest, limit - 1, memo);
        if (skip.cut) return cut;
        CettaMamChoiceCharge take = cetta_mam_choices_count(
            plan, rest & plan->fits[first], limit - 1 - skip.cost, memo);
        if (take.cut) return cut;
        cost = skip.cost + 1 + take.cost;
    }
    memo->keys[first] = set;
    memo->counts[first] = cost;
    return (CettaMamChoiceCharge){cost, false};
}

static inline CettaMamChoiceCharge cetta_mam_choices_charge(
        const CettaMamChoices *plan, uint64_t set, uint64_t limit) {
    CettaMamChoiceCounts memo = {0};
    return cetta_mam_choices_count(plan, set, limit, &memo);
}

static inline void cetta_mam_choices_start(CettaMamChoiceSearch *search, uint64_t set) {
    search->length = 1;
    search->pending[0] = (CettaMamChoiceBranch){set, 0, 0};
}

/* A skipped offer must be excluded by some later selection. If every
 * remaining offer could join it, this branch contains no maximal result.
 * An offered bit disappears in both children. At most one deferred sibling
 * per original bit is live. Include the least available bit first to keep
 * the ordinary lexicographic order of the maximal lists. */
static inline bool cetta_mam_choices_next(const CettaMamChoices *plan, CettaMamChoiceSearch *search,
                                          uint64_t *result) {
    while (search->length) {
        CettaMamChoiceBranch b = search->pending[--search->length];
        if (!b.remaining) {
            if (b.skipped) continue;
            *result = b.selected;
            return true;
        }
        bool impossible = false;
        for (uint64_t missing = b.skipped; missing; missing &= missing - 1) {
            uint32_t j = cetta_mam_choice_first(missing);
            if (!(b.remaining & ~plan->fits[j])) { impossible = true; break; }
        }
        if (impossible) continue;
        uint64_t bit = b.remaining & (0 - b.remaining);
        uint64_t fits = plan->fits[cetta_mam_choice_first(bit)];
        uint64_t left = b.remaining ^ bit;
        if (left & ~fits)
            search->pending[search->length++] = (CettaMamChoiceBranch){left, b.skipped | bit, b.selected};
        search->pending[search->length++] = (CettaMamChoiceBranch){
            left & fits, b.skipped & fits, b.selected | bit};
    }
    return false;
}

#endif
