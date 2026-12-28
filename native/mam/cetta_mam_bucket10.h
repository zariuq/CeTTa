/* cetta_mam_bucket10.h - 10-way 64-byte cache-line SWAR hash bucket (16-bit tags, 32-bit indices).
 *
 * DRAM-regime complement to cetta_mam_bucket12.h (8-bit tags):
 *   Packs 10 16-bit fingerprints + count + 10 32-bit slab/node indices into a
 *   single 64-byte cache line (20 + 4 + 40 = 64 bytes).
 *
 * Why 16-bit tags for DRAM-resident stores:
 *   When the backing node array exceeds L3 cache (e.g. >150 MiB Lean / large
 *   Transform term tables), an 8-bit tag suffers ~3.5% false-positive probes per
 *   75%-full bucket, each triggering a random DRAM cache miss in equality checks.
 *   A 16-bit tag cuts false probes ~300x to ~0.011% while remaining 1.88x denser
 *   than 50%-load 64-bit open addressing (~8.5 B/entry vs 16.0 B/entry).
 *
 * Uses borrow-free portable ISO C11 16-bit-lane SWAR tag matching (zero SIMD lock-in).
 */
#ifndef CETTA_MAM_BUCKET10_H
#define CETTA_MAM_BUCKET10_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define CETTA_MAM_B10_SLOTS 10u

typedef struct {
    uint16_t tag[CETTA_MAM_B10_SLOTS];  /*  0..19: nonzero 16-bit hash fingerprints */
    uint8_t count;                      /*     20: occupied slots in [0, 10] */
    uint8_t pad[3];                     /* 21..23: reserved (8-byte aligns slot[]) */
    uint32_t slot[CETTA_MAM_B10_SLOTS]; /* 24..63: 32-bit object/slab indices */
} CettaMamBucket10;

_Static_assert(sizeof(CettaMamBucket10) == 64u,
               "CettaMamBucket10 must be 64 bytes (1 cache line)");

static inline uint16_t cetta_mam_b10_tag32(uint32_t h) {
    uint16_t t = (uint16_t)(h >> 16);
    return t ? t : 1u;
}

static inline uint16_t cetta_mam_b10_tag64(uint64_t h) {
    uint16_t t = (uint16_t)(h >> 48);
    return t ? t : 1u;
}

/* Shared borrow-free 10-way SWAR comparison over the three loaded tag words.
 * Precondition: want != 0 and unoccupied slots s >= count hold zero tags. */
static inline uint32_t cetta_mam_b10_match_words(uint64_t w0, uint64_t w1,
                                                 uint32_t w2, uint16_t want) {
    uint64_t pat = 0x0001000100010001ULL * (uint64_t)want;
    uint64_t x0 = w0 ^ pat;
    uint64_t h0 = ~((x0 | 0x8000800080008000ULL) - 0x0001000100010001ULL) &
                  ~x0 & 0x8000800080008000ULL;
    uint64_t x1 = w1 ^ pat;
    uint64_t h1 = ~((x1 | 0x8000800080008000ULL) - 0x0001000100010001ULL) &
                  ~x1 & 0x8000800080008000ULL;
    uint32_t x2 = w2 ^ (uint32_t)pat;
    uint32_t h2 = ~((x2 | 0x80008000u) - 0x00010001u) & ~x2 & 0x80008000u;
    uint32_t m0 = (uint32_t)((((h0 >> 15) * 0x0001000200040008ULL) >> 48) & 0xfu);
    uint32_t m1 = (uint32_t)((((h1 >> 15) * 0x0001000200040008ULL) >> 44) & 0xf0u);
    uint32_t m2 = ((h2 >> 7) & 0x100u) | ((h2 >> 22) & 0x200u);
    return m0 | m1 | m2;
}

/* Branchless 10-way SWAR match returning a 10-bit hit mask (bit s set iff
 * s < count && b->tag[s] == want) and writing *count_out = b->count.
 * Precondition: want != 0 and unoccupied slots s >= count hold b->tag[s] == 0.
 * Zero count-dependent branches eliminates bucket-fill branch mispredictions. */
static inline uint32_t cetta_mam_b10_match_mask10(const CettaMamBucket10 *b, uint16_t want,
                                                  uint8_t *count_out) {
    *count_out = b->count;
    uint64_t w0 = (uint64_t)b->tag[0] | ((uint64_t)b->tag[1] << 16) |
                  ((uint64_t)b->tag[2] << 32) | ((uint64_t)b->tag[3] << 48);
    uint64_t w1 = (uint64_t)b->tag[4] | ((uint64_t)b->tag[5] << 16) |
                  ((uint64_t)b->tag[6] << 32) | ((uint64_t)b->tag[7] << 48);
    uint32_t w2 = (uint32_t)b->tag[8] | ((uint32_t)b->tag[9] << 16);
    return cetta_mam_b10_match_words(w0, w1, w2, want);
}

static inline uint32_t cetta_mam_b10_match_at(const CettaMamBucket10 *buckets, size_t bi,
                                              uint16_t want, uint8_t *count_out) {
    *count_out = buckets[bi].count;
    uint64_t w0 = (uint64_t)buckets[bi].tag[0] | ((uint64_t)buckets[bi].tag[1] << 16) |
                  ((uint64_t)buckets[bi].tag[2] << 32) | ((uint64_t)buckets[bi].tag[3] << 48);
    uint64_t w1 = (uint64_t)buckets[bi].tag[4] | ((uint64_t)buckets[bi].tag[5] << 16) |
                  ((uint64_t)buckets[bi].tag[6] << 32) | ((uint64_t)buckets[bi].tag[7] << 48);
    uint32_t w2 = (uint32_t)buckets[bi].tag[8] | ((uint32_t)buckets[bi].tag[9] << 16);
    return cetta_mam_b10_match_words(w0, w1, w2, want);
}

/* Matches lanes [0..3] (returns bit 16*s + 15 set on hit) and writes count_out. */
static inline uint64_t cetta_mam_b10_match0(const CettaMamBucket10 *b, uint16_t want,
                                            uint8_t *count_out) {
    uint8_t n = b->count;
    *count_out = n;
    if (n == 0u) return 0ULL;
    uint64_t w = (uint64_t)b->tag[0] | ((uint64_t)b->tag[1] << 16) |
                 ((uint64_t)b->tag[2] << 32) | ((uint64_t)b->tag[3] << 48);
    uint8_t n0 = n < 4u ? n : 4u;
    uint64_t valid = 0x8000800080008000ULL >> ((4u - n0) * 16u);
    uint64_t x = w ^ (0x0001000100010001ULL * (uint64_t)want);
    uint64_t hi = (x | 0x8000800080008000ULL) - 0x0001000100010001ULL;
    return ~hi & ~x & valid;
}

/* Matches lanes [4..7] (returns bit 16*(s-4) + 15 set on hit). */
static inline uint64_t cetta_mam_b10_match1(const CettaMamBucket10 *b, uint16_t want, uint8_t n) {
    if (n <= 4u) return 0ULL;
    uint64_t w = (uint64_t)b->tag[4] | ((uint64_t)b->tag[5] << 16) |
                 ((uint64_t)b->tag[6] << 32) | ((uint64_t)b->tag[7] << 48);
    uint8_t n1 = n < 8u ? (uint8_t)(n - 4u) : 4u;
    uint64_t valid = 0x8000800080008000ULL >> ((4u - n1) * 16u);
    uint64_t x = w ^ (0x0001000100010001ULL * (uint64_t)want);
    uint64_t hi = (x | 0x8000800080008000ULL) - 0x0001000100010001ULL;
    return ~hi & ~x & valid;
}

/* Matches lanes [8..9] (returns bit 16*(s-8) + 15 set on hit). */
static inline uint32_t cetta_mam_b10_match2(const CettaMamBucket10 *b, uint16_t want, uint8_t n) {
    if (n <= 8u) return 0u;
    uint32_t w = (uint32_t)b->tag[8] | ((uint32_t)b->tag[9] << 16);
    uint8_t n2 = (uint8_t)(n - 8u);
    uint32_t valid = 0x80008000u >> ((2u - n2) * 16u);
    uint32_t x = w ^ (0x00010001u * (uint32_t)want);
    uint32_t hi = (x | 0x80008000u) - 0x00010001u;
    return ~hi & ~x & valid;
}

#endif /* CETTA_MAM_BUCKET10_H */
