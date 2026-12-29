#ifndef CETTA_MAM_BIT_RANK_H
#define CETTA_MAM_BIT_RANK_H

#include <stdint.h>

/* Byte i gives the population of byte i in the input word. */
static inline uint64_t cetta_mam_byte_counts(uint64_t bits) {
    bits -= (bits >> 1) & UINT64_C(0x5555555555555555);
    bits = (bits & UINT64_C(0x3333333333333333)) +
        ((bits >> 2) & UINT64_C(0x3333333333333333));
    return (bits + (bits >> 4)) & UINT64_C(0x0F0F0F0F0F0F0F0F);
}

static inline uint32_t cetta_mam_popcount(uint64_t bits) {
#if defined(__POPCNT__) && (defined(__GNUC__) || defined(__clang__))
    return (uint32_t)__builtin_popcountll(bits);
#else
    return (uint32_t)((cetta_mam_byte_counts(bits) * UINT64_C(0x0101010101010101)) >> 56);
#endif
}

/* Rank below a zero-based bit position in this word. */
static inline uint32_t cetta_mam_rank_below(uint64_t bits, uint32_t bit) {
    return cetta_mam_popcount(bits & ((UINT64_C(1) << bit) - 1u));
}

#endif
