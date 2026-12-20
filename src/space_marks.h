#ifndef CETTA_SPACE_MARKS_H
#define CETTA_SPACE_MARKS_H

#include "term_universe.h"

/* In an append-ordered sequence an occurrence keeps its original
 * position when a neighbour is erased. A bit per retired occurrence
 * and a Fenwick counter per word give the surviving rank. The caller
 * owns the storage, supplies zero bits on extension and erases each
 * position at most once. Entries beyond the covered prefix are live. */

static inline CettaIndex space_mark_lowbit(CettaIndex i) {
    return i & (~i + 1u);
}

/* Each byte of the result counts the set bits of that byte of `bits`. */
static inline uint64_t space_marks_byte_counts(uint64_t bits) {
    bits -= (bits >> 1) & UINT64_C(0x5555555555555555);
    bits = (bits & UINT64_C(0x3333333333333333)) +
        ((bits >> 2) & UINT64_C(0x3333333333333333));
    return (bits + (bits >> 4)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
}

/* The set bits of a word: the instruction where the target has one, else
 * the byte counts summed, not the C library's call. */
static inline CettaIndex space_marks_bits(uint64_t bits) {
#if defined(__POPCNT__)
    return (CettaIndex)__builtin_popcountll(bits);
#else
    return (CettaIndex)((space_marks_byte_counts(bits) *
                         UINT64_C(0x0101010101010101)) >> 56);
#endif
}

/* The occurrences of word `word` that [0, occurrences) covers. */
static inline uint64_t space_marks_word_occurrences(CettaIndex occurrence_count,
                                             CettaIndex word) {
    CettaIndex first = word * 64u;
    if (occurrence_count >= first + 64u)
        return ~UINT64_C(0);
    return occurrence_count > first ? (UINT64_C(1) << (occurrence_count - first)) - 1u : 0u;
}

/* The live occurrences before `occurrence`, which is at most `occurrences`: the tree's count of
 * the words before its word, and the unmarked bits below it in its word. */
static inline CettaIndex space_marks_live_before(const uint64_t *marks,
                                          const CettaIndex *tree,
                                          CettaIndex slot) {
    CettaIndex live = 0u;
    for (CettaIndex i = slot >> 6; i > 0u; i -= space_mark_lowbit(i))
        live += tree[i];
    if (slot & 63u)
        live += space_marks_bits(
            ~marks[slot >> 6] & ((UINT64_C(1) << (slot & 63u)) - 1u));
    return live;
}

static inline void space_marks_tree_add(CettaIndex *tree, CettaIndex extent,
                                        CettaIndex word, CettaIndex delta) {
    CettaIndex words = (extent + 63u) >> 6;
    for (CettaIndex i = word + 1u; i <= words; i += space_mark_lowbit(i))
        tree[i] += delta;
}

static inline void space_marks_extend(const uint64_t *marks, CettaIndex *tree,
                                      CettaIndex extent, CettaIndex occurrence_count) {
    CettaIndex old_words = (extent + 63u) >> 6;
    CettaIndex words = (occurrence_count + 63u) >> 6;
    if (words - old_words > 64u) {
        /* Rebuild: each word's own count, then fold it into its parent. */
        for (CettaIndex i = 1u; i <= words; i++)
            tree[i] = space_marks_bits(
                ~marks[i - 1u] & space_marks_word_occurrences(occurrence_count, i - 1u));
        for (CettaIndex i = 1u; i <= words; i++) {
            CettaIndex parent = i + space_mark_lowbit(i);
            if (parent <= words)
                tree[parent] += tree[i];
        }
        return;
    }
    /* The occurrences that fall in the last word already in the tree. */
    if (old_words != 0u && (extent & 63u) != 0u) {
        CettaIndex end = occurrence_count < old_words * 64u ? occurrence_count : old_words * 64u;
        space_marks_tree_add(tree, extent, old_words - 1u, end - extent);
    }
    /* Each new word enters with its occurrences: its own count, plus the counts
     * of the words its node spans before it. */
    for (CettaIndex i = old_words + 1u; i <= words; i++) {
        CettaIndex own = space_marks_bits(
            ~marks[i - 1u] & space_marks_word_occurrences(occurrence_count, i - 1u));
        tree[i] = own + space_marks_live_before(
                                    marks, tree, (i - 1u) * 64u) -
            space_marks_live_before(marks, tree,
                                    (i - space_mark_lowbit(i)) * 64u);
    }
}

static inline void space_marks_erase(uint64_t *marks, CettaIndex *tree, CettaIndex *extent,
                                     CettaIndex slot) {
    if (*extent <= slot) {
        space_marks_extend(marks, tree, *extent, slot + 1u);
        *extent = slot + 1u;
    }
    marks[slot >> 6] |= UINT64_C(1) << (slot & 63u);
    space_marks_tree_add(tree, *extent, slot >> 6, (CettaIndex)-1);
}

#endif
