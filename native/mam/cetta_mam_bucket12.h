/* cetta_mam_bucket12.h - 12-way 64-byte cache-line SWAR hash bucket (32-bit indices).
 *
 * Packs 12 1-byte fingerprints + count + 12 32-bit slab indices into a single
 * 64-byte cache line (71% denser than 7-way 64-bit pointer buckets). Uses
 * borrow-free portable ISO C11 SWAR tag matching with zero SIMD lock-in.
 */
#ifndef CETTA_MAM_BUCKET12_H
#define CETTA_MAM_BUCKET12_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define CETTA_MAM_B12_SLOTS 12u

typedef struct {
    uint8_t tag[CETTA_MAM_B12_SLOTS];  /* 0..11: nonzero 8-bit hash fingerprint */
    uint8_t count;                     /* 12:    occupied slots in [0, 12] */
    uint8_t pad[3];                    /* 13..15: reserved */
    uint32_t slot[CETTA_MAM_B12_SLOTS];/* 16..63: 32-bit object/slab indices */
} CettaMamBucket12;

_Static_assert(sizeof(CettaMamBucket12) == 64u,
               "CettaMamBucket12 must be 64 bytes (1 cache line)");

static inline uint8_t cetta_mam_b12_tag(uint32_t h) {
    uint8_t t = (uint8_t)(h >> 24);
    return t ? t : 1u;
}

static inline uint64_t cetta_mam_b12_match_lo(const CettaMamBucket12 *b, uint8_t want,
                                              uint8_t *count_out) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint64_t w0;
    memcpy(&w0, b->tag, sizeof w0);
    uint8_t n = b->count;
    *count_out = n;
    if (n == 0u) return 0ULL;
    uint8_t nlo = n < 8u ? n : 8u;
    uint64_t valid = 0x8080808080808080ULL >> ((8u - nlo) * 8u);
    uint64_t x = w0 ^ (0x0101010101010101ULL * (uint64_t)want);
    uint64_t hi = (x | 0x8080808080808080ULL) - 0x0101010101010101ULL;
    return ~hi & ~x & valid;
#else
    uint8_t n = b->count;
    *count_out = n;
    uint8_t nlo = n < 8u ? n : 8u;
    uint64_t hits = 0ULL;
    for (uint8_t s = 0; s < nlo; s++)
        if (b->tag[s] == want) hits |= 1ULL << (s * 8u + 7u);
    return hits;
#endif
}

static inline uint32_t cetta_mam_b12_match_hi(const CettaMamBucket12 *b, uint8_t want, uint8_t n) {
    if (n <= 8u) return 0u;
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint32_t w1;
    memcpy(&w1, b->tag + 8u, sizeof w1);
    uint32_t valid = 0x80808080u >> ((12u - n) * 8u);
    uint32_t x = w1 ^ (0x01010101u * (uint32_t)want);
    uint32_t hi = (x | 0x80808080u) - 0x01010101u;
    return ~hi & ~x & valid;
#else
    uint32_t hits = 0u;
    for (uint8_t s = 8u; s < n; s++)
        if (b->tag[s] == want) hits |= 1u << ((s - 8u) * 8u + 7u);
    return hits;
#endif
}

#endif /* CETTA_MAM_BUCKET12_H */
