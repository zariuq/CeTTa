#ifndef CETTA_MAM_PACKED_PREFIX_H
#define CETTA_MAM_PACKED_PREFIX_H

#include "cetta_mam_bit_rank.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>

/* An append-only column with stable external positions. Finish a block
 * only when a read-only mask identifies all rows needed beyond it.
 * The mask is borrowed and missing words are zero. The open suffix
 * stays dense. See Machines.Cursor.PackedPrefix. */
typedef struct {
    uint32_t cut, skipped;
    const uint64_t *bits;
    uint32_t *before;
    size_t words;
} CettaMamPackedPrefix;

static inline bool cetta_mam_packed_init(CettaMamPackedPrefix *p, const uint64_t *bits, size_t words) {
    if (words && (!bits || words > UINT32_MAX / 64u + 1u ||
                  words > SIZE_MAX / sizeof(uint32_t))) return false;
    uint32_t *before = words ? malloc(words * sizeof(*before)) : NULL;
    if (words && !before) return false;
    uint32_t rank = 0;
    for (size_t w = 0; w < words; ++w) {
        before[w] = rank;
        uint32_t kept = cetta_mam_popcount(bits[w]);
        if (kept > UINT32_MAX - rank) {
            free(before);
            return false;
        }
        rank += kept;
    }
    *p = (CettaMamPackedPrefix){.bits = bits, .before = before, .words = words};
    return true;
}

static inline void cetta_mam_packed_free(CettaMamPackedPrefix *p) {
    free(p->before);
    *p = (CettaMamPackedPrefix){0};
}

/* The caller has established that pos exists. Check presence before
 * rank: a removed record may have the rank of the first new value. */
static inline bool cetta_mam_packed_at(const CettaMamPackedPrefix *p, uint32_t pos, uint32_t *out) {
    if (pos >= p->cut) {
        *out = pos - p->skipped;
        return true;
    }
    uint32_t word = pos >> 6, bit = pos & 63u;
    if (word >= p->words) return false;
    uint64_t bits = p->bits[word];
    if (!(bits & (UINT64_C(1) << bit))) return false;
    *out = p->before[word] + cetta_mam_rank_below(bits, bit);
    return true;
}

/* Requires total >= cut. The result is also the next write position. */
static inline uint32_t cetta_mam_packed_size(const CettaMamPackedPrefix *p, uint32_t total) {
    return total - p->skipped;
}

/* Seal the whole open suffix. Only selected fields move and they
 * always move left or stay put. Old roots keep their positions. */
static inline bool cetta_mam_packed_seal(CettaMamPackedPrefix *p, uint32_t *values, uint32_t total) {
    if (total < p->cut) return false;
    uint32_t write = p->cut - p->skipped;
    for (uint32_t pos = p->cut; pos < total && (pos >> 6) < p->words;) {
        uint32_t start = pos & 63u;
        uint32_t n = total - pos < 64u - start ? total - pos : 64u - start;
        uint64_t bits = p->bits[pos >> 6] >> start;
        if (n < 64u) bits &= (UINT64_C(1) << n) - 1u;
        while (bits) {
#if defined(__GNUC__) || defined(__clang__)
            uint32_t j = (uint32_t)__builtin_ctzll(bits);
#else
            uint32_t j = cetta_mam_popcount((bits & (0u - bits)) - 1u);
#endif
            values[write++] = values[pos + j - p->skipped];
            bits &= bits - 1u;
        }
        pos += n;
    }
    p->cut = total;
    p->skipped = total - write;
    return true;
}

#endif
