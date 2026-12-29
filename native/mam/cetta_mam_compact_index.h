/* cetta_mam_compact_index.h - generic 10-way SWAR bucket hash index with
 * sticky-overflow visibility, finite probe bounds, and O(1) swap-with-last delete.
 *
 * Semantic contract (separated from the 64-byte SWAR layout in cetta_mam_bucket10.h):
 *   - Home bucket:   home(h, B) = h & (B - 1), for power-of-two B >= 1.
 *   - Filter tag:    filter_tag(h) in [1, 65535], derived deterministically from
 *                    the 32-bit hash h (nonzero even for h == 0). It is a
 *                    pre-filter before caller full-key equality, not independent
 *                    entropy beyond the 32-bit hash.
 *   - Retained id:   nonzero 32-bit handle stored beside its filter tag; exact
 *                    key equality is always checked by the caller.
 *   - Visibility:    if a live entry (h, id) sits in bucket p, every bucket on
 *                    the cyclic arc [home(h, B), p) has its sticky overflow flag
 *                    set (pad[0] != 0).
 *   - Termination:   every probe loop scans at most B buckets, guaranteeing
 *                    termination even if all B buckets have pad[0] != 0.
 *   - Deletion:      swap-with-last within bucket p preserves pad[0] (sticky),
 *                    so an early hole never hides a live later overflowed entry.
 *   - Churn bound:   callers repack once sticky overflows reach B / 2.
 *   - OOM safety:    resize or repack failure leaves the prior table untouched.
 */
#ifndef CETTA_MAM_COMPACT_INDEX_H
#define CETTA_MAM_COMPACT_INDEX_H

#include "cetta_mam_bucket10.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { CETTA_MAM_B10_INIT_BUCKETS = 128u };

/* Branchless portable ISO C11 lowest-set-bit index for nonzero 10-bit masks. */
static inline uint8_t cetta_mam_b10_ctz10(uint32_t m) {
    uint32_t low = m & (0u - m);
    return (uint8_t)(((low & 0x2aau) != 0u) |
                     (((low & 0x0ccu) != 0u) << 1) |
                     (((low & 0x0f0u) != 0u) << 2) |
                     (((low & 0x300u) != 0u) << 3));
}

/* Nonzero 16-bit filter tag derived from a 32-bit hash (valid for hash == 0). */
static inline uint16_t cetta_mam_b10_filter_tag(uint32_t hash) {
    return cetta_mam_b10_tag32(hash * UINT32_C(0x9e3779b9));
}

static inline size_t cetta_mam_b10_home(uint32_t hash, size_t buckets) {
    return (size_t)hash & (buckets - 1u);
}

static inline bool cetta_mam_b10_overflow(const CettaMamBucket10 *b) {
    return b->pad[0] != 0u;
}

static inline void cetta_mam_b10_mark_overflow(CettaMamBucket10 *b, size_t *overflows) {
    if (!b->pad[0]) {
        b->pad[0] = 1u;
        ++*overflows;
    }
}

/* Growth trigger at 75% load (7.5 entries/bucket, ~8.5 B/entry). If growth is
 * refused under OOM, retries every B/16 inserts up to 90% load. */
static inline bool cetta_mam_b10_needs_grow(size_t used, size_t buckets) {
    if (!buckets) return true;
    size_t soft = buckets * 7u + buckets / 2u;
    if (used < soft) return false;
    size_t hard = buckets * 9u;
    if (used >= hard) return true;
    size_t step = buckets >= 16u ? buckets / 16u : 1u;
    return (used & (step - 1u)) == 0u;
}

/* Post-collection bucket sizing: smallest power-of-two B >= INIT_BUCKETS
 * with B >= ceil((indexed + 2) / 6) (live load <= 60%, ~10.7 B/entry), leaving
 * >= 15% hysteresis headroom below the 75% live-growth threshold so collection
 * boundaries never sawtooth-rehash. Computed overflow-free for any size_t. */
static inline size_t cetta_mam_b10_buckets_for(size_t indexed) {
    size_t need = indexed / 6u + 1u + (indexed % 6u == 5u ? 1u : 0u);
    size_t buckets = CETTA_MAM_B10_INIT_BUCKETS;
    while (buckets < need && buckets <= SIZE_MAX / 2u)
        buckets *= 2u;
    return buckets;
}

static inline bool cetta_mam_b10_has_room(size_t used, size_t buckets, bool emergency) {
    if (!buckets) return false;
    return used < buckets * 9u ||
           (emergency && used + 1u < buckets * CETTA_MAM_B10_SLOTS);
}

/* Saturating deletion credit min(buckets, credit + removed) for deletion-triggered
 * overflow repacks (distinct from ordinary 75% growth and post-collection rebuilds).
 * Spending credit on every attempt bounds cumulative old-table bucket count
 * attempted by total removed entries, and cumulative target bucket count attempted
 * by 2 * total removed entries (since repack may double to 2*B at >= 5*B live). */
static inline size_t cetta_mam_b10_credit_add(size_t credit, size_t buckets, size_t removed) {
    if (credit >= buckets || removed >= buckets - credit) return buckets;
    return credit + removed;
}

/* Amortized repack trigger: requires BOTH overflow pressure (overflows >= B/2)
 * AND accumulated deletion credit (deletes >= B). Callers spend/reset deletes
 * on every rebuild attempt (including allocation failure) and on growth/collect. */
static inline bool cetta_mam_b10_needs_repack(size_t buckets, size_t overflows, size_t deletes) {
    return buckets != 0u && overflows >= buckets / 2u && deletes >= buckets;
}

/* Swap-with-last removal of slot s inside bucket b, keeping pad[0] sticky and
 * maintaining b->tag[k] == 0 for all k >= b->count. */
static inline void cetta_mam_b10_remove_slot(CettaMamBucket10 *b, uint8_t s) {
    uint8_t last = --b->count;
    b->tag[s] = b->tag[last];
    b->slot[s] = b->slot[last];
    b->tag[last] = 0u;
    b->slot[last] = 0u;
}

/* Low-level placement starting at start_bi (which must lie on the caller's probed
 * chain with all preceding buckets from home(hash) already marked overflow).
 * Precondition: the caller has already scanned the entire sticky overflow chain
 * from home(hash) to confirm key absence (a vacancy before an overflow mark is
 * NOT evidence of absence). Guaranteed to terminate in at most bucket_count steps. */
static inline bool cetta_mam_b10_insert_at(CettaMamBucket10 *buckets, size_t bucket_count,
                                           size_t *overflows, size_t start_bi,
                                           uint32_t hash, uint32_t id) {
    size_t mask = bucket_count - 1u, bi = start_bi & mask;
    uint16_t tag = cetta_mam_b10_filter_tag(hash);
    for (size_t step = 0; step < bucket_count; ++step, bi = (bi + 1u) & mask) {
        if (buckets[bi].count < CETTA_MAM_B10_SLOTS) {
            uint8_t s = buckets[bi].count++;
            buckets[bi].tag[s] = tag;
            buckets[bi].slot[s] = id;
            return true;
        }
        if (!buckets[bi].pad[0]) {
            buckets[bi].pad[0] = 1u;
            ++*overflows;
        }
    }
    return false;
}

static inline bool cetta_mam_b10_insert_raw(CettaMamBucket10 *buckets, size_t bucket_count,
                                            size_t *overflows, uint32_t hash, uint32_t id) {
    return cetta_mam_b10_insert_at(buckets, bucket_count, overflows,
                                   cetta_mam_b10_home(hash, bucket_count), hash, id);
}

/* Locate by immutable handle while rows are compacted. Relocation
 * preserves the key and its tag. A zero destination erases the entry. */
static inline bool cetta_mam_b10_relocate(CettaMamBucket10 *buckets, size_t bucket_count,
                                          uint32_t hash, uint32_t id, uint32_t destination) {
    size_t mask = bucket_count - 1u, bi = cetta_mam_b10_home(hash, bucket_count);
    uint16_t tag = cetta_mam_b10_filter_tag(hash);
    for (size_t step = 0; step < bucket_count; ++step, bi = (bi + 1u) & mask) {
        uint8_t cnt = 0;
        for (uint32_t m = cetta_mam_b10_match_at(buckets, bi, tag, &cnt); m; m &= m - 1u) {
            uint8_t s = cetta_mam_b10_ctz10(m);
            if (buckets[bi].slot[s] == id) {
                if (destination) buckets[bi].slot[s] = destination;
                else cetta_mam_b10_remove_slot(&buckets[bi], s);
                return true;
            }
        }
        if (!buckets[bi].pad[0]) return false;
    }
    return false;
}

static inline bool cetta_mam_b10_remove(CettaMamBucket10 *buckets, size_t bucket_count,
                                        uint32_t hash, uint32_t id) {
    return cetta_mam_b10_relocate(buckets, bucket_count, hash, id, 0);
}

#endif /* CETTA_MAM_COMPACT_INDEX_H */
