/* cetta_qdag_bank.h - Layer 1 of Q-DAG: Multi-Sorted Linear Stack +
 * Deterministic Low-First Bitset Slot Bank + Optional 32-Entry MRU Cache.
 *
 * Implements the universal Linear-Affine-Borrow resource machine:
 *   - Linear grade (q = 1):   sort-indexed linear stack S_s (PUSH / POP / BORROW)
 *   - Shared grade (q >= 2):  bounded reusable slot bank B_s with deterministic
 *                             3-level 64-bit Low-First free bitset (SAVE / KEEP / TAKE)
 *   - Syntactic independence: slot allocation and reclamation depend solely on
 *                             wire annotations, supporting strict and probe modes
 *                             and 1-pass static resource validation.
 *
 * Portable ISO C11, zero external dependencies. */
#ifndef CETTA_QDAG_BANK_H
#define CETTA_QDAG_BANK_H

#include "cetta_qdag_frame.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define CETTA_QDAG_LIKELY(x) __builtin_expect(!!(x), 1)
#define CETTA_QDAG_UNLIKELY(x) __builtin_expect(!!(x), 0)
static inline unsigned cetta_qdag_ctz64(uint64_t x) { return (unsigned)__builtin_ctzll(x); }
#else
#define CETTA_QDAG_LIKELY(x) (!!(x))
#define CETTA_QDAG_UNLIKELY(x) (!!(x))
static inline unsigned cetta_qdag_ctz64(uint64_t x) {
    unsigned n = 0;
    while ((x & 1ULL) == 0ULL) { x >>= 1; n++; }
    return n;
}
#endif

/* Unique sentinel representing a refused/failed placeholder (probe mode) or
 * occupied static-validation token. Never equals NULL or any heap pointer. */
static inline void *cetta_qdag_failed_sentinel(void) {
    static char sentinel;
    return (void *)&sentinel;
}

static inline void *cetta_qdag_valid_token(void) {
    static char token;
    return (void *)&token;
}

#define CETTA_QDAG_FAILED (cetta_qdag_failed_sentinel())
#define CETTA_QDAG_VALID_TOK (cetta_qdag_valid_token())
#define CETTA_QDAG_MRU_SIZE 32u
/* Neither a stack nor a bank holds more, so doubling its size cannot overflow. */
#define CETTA_QDAG_MAX_LIVE (UINT32_C(1) << 31)

typedef struct {
    /* Linear stack S_s */
    void **stk;
    uint32_t sp;
    uint32_t cap_stk;
    uint32_t max_stk;     /* 0 = unlimited; else static ceiling */
    uint32_t peak_sp;

    /* Reusable Low-First Slot Bank B_s */
    void **slots;         /* NULL = free, CETTA_QDAG_FAILED = probe fail, else live ptr */
    uint64_t *l0;         /* 1 bit per slot: 1 = FREE (reusable < next_fresh), 0 = USED */
    uint64_t *l1;         /* 1 bit per 64 slots: 1 = subtree has any FREE bit */
    uint64_t *l2;         /* 1 bit per 4096 slots: 1 = subtree has any FREE bit */
    uint32_t w0, w1, w2;
    uint32_t hint_w0;     /* Invariant: every l0[w] with w < hint_w0 is 0 */
    uint32_t next_fresh;
    uint32_t cap_slots;
    uint32_t max_slots;   /* 0 = unlimited; else static ceiling */
    uint32_t live_slots;
    uint32_t peak_slots;

    /* Optional 32-entry MRU cache of bank slot indices (UINT32_MAX = empty) */
    uint32_t mru[CETTA_QDAG_MRU_SIZE];
    bool use_mru;
} CettaQdagSort;

static inline void cetta_qdag_sort_init(CettaQdagSort *s, uint32_t max_stk,
                                        uint32_t max_slots, bool use_mru) {
    memset(s, 0, sizeof *s);
    s->max_stk = max_stk;
    s->max_slots = max_slots;
    s->use_mru = use_mru;
    for (uint32_t i = 0; i < CETTA_QDAG_MRU_SIZE; i++) s->mru[i] = UINT32_MAX;
}

/* The sorts of a stream, with the ceilings and the cache that its header names. */
static inline void cetta_qdag_sorts_init(CettaQdagSort *sorts, const CettaQdagHeader *h) {
    for (uint32_t i = 0; i < h->nsorts; i++)
        cetta_qdag_sort_init(&sorts[i], h->max_stack[i], h->max_slots[i],
                             (h->flags & CETTA_QDAG_FLAG_MRU32) != 0u);
}

static inline void cetta_qdag_sort_free(CettaQdagSort *s) {
    if (!s) return;
    free(s->stk);
    free(s->slots);
    free(s->l0);
    free(s->l1);
    free(s->l2);
    memset(s, 0, sizeof *s);
}

static inline bool cetta_qdag_sort_reserve_stk(CettaQdagSort *s, uint32_t need) {
    if ((s->max_stk && need > s->max_stk) || need > CETTA_QDAG_MAX_LIVE) return false;
    if (need <= s->cap_stk) return true;
    uint32_t nc = s->cap_stk ? s->cap_stk * 2u : 64u;
    while (nc < need) nc *= 2u;
    if (s->max_stk && nc > s->max_stk) nc = s->max_stk;
    void **ns = (void **)realloc(s->stk, (size_t)nc * sizeof(void *));
    if (!ns) return false;
    s->stk = ns;
    s->cap_stk = nc;
    return true;
}

static inline bool cetta_qdag_sort_reserve_bank(CettaQdagSort *s, uint32_t need) {
    if ((s->max_slots && need > s->max_slots) || need > CETTA_QDAG_MAX_LIVE) return false;
    if (need <= s->cap_slots) return true;
    uint32_t nc = s->cap_slots ? s->cap_slots * 2u : 256u;
    while (nc < need) nc *= 2u;
    if (s->max_slots && nc > s->max_slots) nc = s->max_slots;
    /* Round capacity up to a multiple of 64 so l0 words align cleanly. */
    nc = (nc + 63u) & ~63u;
    uint32_t nw0 = nc >> 6;
    uint32_t nw1 = (nw0 + 63u) >> 6;
    uint32_t nw2 = (nw1 + 63u) >> 6;

    void **ns = (void **)realloc(s->slots, (size_t)nc * sizeof(void *));
    if (!ns) return false;
    memset(ns + s->cap_slots, 0, (size_t)(nc - s->cap_slots) * sizeof(void *));
    s->slots = ns;

    if (nw0 > s->w0) {
        uint64_t *n0 = (uint64_t *)realloc(s->l0, (size_t)nw0 * sizeof(uint64_t));
        if (!n0) return false;
        memset(n0 + s->w0, 0, (size_t)(nw0 - s->w0) * sizeof(uint64_t));
        s->l0 = n0;
        s->w0 = nw0;
    }
    if (nw1 > s->w1) {
        uint64_t *n1 = (uint64_t *)realloc(s->l1, (size_t)nw1 * sizeof(uint64_t));
        if (!n1) return false;
        memset(n1 + s->w1, 0, (size_t)(nw1 - s->w1) * sizeof(uint64_t));
        s->l1 = n1;
        s->w1 = nw1;
    }
    if (nw2 > s->w2) {
        uint64_t *n2 = (uint64_t *)realloc(s->l2, (size_t)nw2 * sizeof(uint64_t));
        if (!n2) return false;
        memset(n2 + s->w2, 0, (size_t)(nw2 - s->w2) * sizeof(uint64_t));
        s->l2 = n2;
        s->w2 = nw2;
    }
    s->cap_slots = nc;
    return true;
}

/* ------------------------------------------------------------------------ */
/* Deterministic 32-entry MRU slot cache (shared by encoder & decoder)       */
/* ------------------------------------------------------------------------ */

static inline int cetta_qdag_mru_find(const CettaQdagSort *s, uint32_t slot) {
    for (int i = 0; i < (int)CETTA_QDAG_MRU_SIZE; i++) {
        if (s->mru[i] == slot) return i;
    }
    return -1;
}

static inline void cetta_qdag_mru_push(CettaQdagSort *s, uint32_t slot) {
    if (!s->use_mru) return;
    if (s->mru[0] == slot) return;
    int pos = (int)CETTA_QDAG_MRU_SIZE - 1;
    for (int i = 1; i < (int)CETTA_QDAG_MRU_SIZE; i++) {
        if (s->mru[i] == slot) { pos = i; break; }
    }
    for (int i = pos; i > 0; i--) s->mru[i] = s->mru[i - 1];
    s->mru[0] = slot;
}

static inline void cetta_qdag_mru_evict(CettaQdagSort *s, uint32_t slot) {
    if (!s->use_mru) return;
    for (int i = 0; i < (int)CETTA_QDAG_MRU_SIZE; i++) {
        if (s->mru[i] == slot) {
            for (int j = i; j + 1 < (int)CETTA_QDAG_MRU_SIZE; j++)
                s->mru[j] = s->mru[j + 1];
            s->mru[CETTA_QDAG_MRU_SIZE - 1u] = UINT32_MAX;
            return;
        }
    }
}

/* ------------------------------------------------------------------------ */
/* Linear stack operations (PUSH / POP / BORROW)                             */
/* ------------------------------------------------------------------------ */

static inline bool cetta_qdag_push(CettaQdagSort *s, void *val) {
    if (CETTA_QDAG_UNLIKELY(s->max_stk && s->sp >= s->max_stk)) return false;
    if (CETTA_QDAG_UNLIKELY(s->sp >= s->cap_stk)) {
        if (!cetta_qdag_sort_reserve_stk(s, s->sp + 1u)) return false;
    }
    s->stk[s->sp++] = val;
    if (s->sp > s->peak_sp) s->peak_sp = s->sp;
    return true;
}

static inline bool cetta_qdag_pop(CettaQdagSort *s, void **out) {
    if (CETTA_QDAG_UNLIKELY(s->sp == 0u)) return false;
    *out = s->stk[--s->sp];
    return true;
}

static inline bool cetta_qdag_borrow(const CettaQdagSort *s, void **out) {
    if (CETTA_QDAG_UNLIKELY(s->sp == 0u)) return false;
    *out = s->stk[s->sp - 1u];
    return true;
}

/* ------------------------------------------------------------------------ */
/* Low-First Bitset Slot Bank operations (SAVE / KEEP / TAKE)                */
/* ------------------------------------------------------------------------ */

static inline bool cetta_qdag_bank_save(CettaQdagSort *s, void *val, uint32_t *out_slot) {
    /* Fast O(1) lowest-free hit at hint_w0 (invariant: all l0[w < hint_w0] == 0). */
    uint32_t hw = s->hint_w0;
    if (CETTA_QDAG_LIKELY(hw < s->w0)) {
        uint64_t m0 = s->l0[hw];
        if (CETTA_QDAG_LIKELY(m0 != 0ULL)) {
            unsigned b0 = cetta_qdag_ctz64(m0);
            uint32_t slot = (hw << 6) | b0;
            m0 &= m0 - 1ULL;
            s->l0[hw] = m0;
            if (CETTA_QDAG_UNLIKELY(m0 == 0ULL)) {
                uint32_t i1 = hw >> 6;
                uint32_t i2 = i1 >> 6;
                uint64_t m1 = s->l1[i1] & ~(1ULL << (hw & 63u));
                s->l1[i1] = m1;
                if (!m1) s->l2[i2] &= ~(1ULL << (i1 & 63u));
                s->hint_w0 = hw + 1u;
            }
            s->slots[slot] = val;
            s->live_slots++;
            cetta_qdag_mru_push(s, slot);
            if (out_slot) *out_slot = slot;
            return true;
        }
    }
    /* Slow path: advance across 3-level summary tree from hint_w0 >> 12. */
    for (uint32_t i2 = hw >> 12; i2 < s->w2; i2++) {
        uint64_t m2 = s->l2[i2];
        if (!m2) continue;
        unsigned b2 = cetta_qdag_ctz64(m2);
        uint32_t i1 = (i2 << 6) | b2;
        uint64_t m1 = s->l1[i1];
        unsigned b1 = cetta_qdag_ctz64(m1);
        uint32_t i0 = (i1 << 6) | b1;
        uint64_t m0 = s->l0[i0];
        unsigned b0 = cetta_qdag_ctz64(m0);
        uint32_t slot = (i0 << 6) | b0;
        m0 &= m0 - 1ULL;
        s->l0[i0] = m0;
        if (!m0) {
            m1 &= ~(1ULL << b1);
            s->l1[i1] = m1;
            if (!m1) s->l2[i2] &= ~(1ULL << b2);
            s->hint_w0 = i0 + 1u;
        } else {
            s->hint_w0 = i0;
        }
        s->slots[slot] = val;
        s->live_slots++;
        cetta_qdag_mru_push(s, slot);
        if (out_slot) *out_slot = slot;
        return true;
    }
    /* No freed slot below next_fresh: allocate fresh slot at high-water mark. */
    uint32_t slot = s->next_fresh;
    if (CETTA_QDAG_UNLIKELY(s->max_slots && slot >= s->max_slots)) return false;
    if (CETTA_QDAG_UNLIKELY(slot >= s->cap_slots)) {
        if (!cetta_qdag_sort_reserve_bank(s, slot + 1u)) return false;
    }
    s->hint_w0 = s->w0;
    s->next_fresh = slot + 1u;
    if (s->next_fresh > s->peak_slots) s->peak_slots = s->next_fresh;
    s->slots[slot] = val;
    s->live_slots++;
    cetta_qdag_mru_push(s, slot);
    if (out_slot) *out_slot = slot;
    return true;
}

/* Non-mutating bank peek for atomic decode/validate phase before commit. */
static inline bool cetta_qdag_bank_peek(const CettaQdagSort *s, uint32_t slot, void **out) {
    if (CETTA_QDAG_UNLIKELY(slot >= s->next_fresh)) return false;
    void *v = s->slots[slot];
    if (CETTA_QDAG_UNLIKELY(!v)) return false;
    *out = v;
    return true;
}

/* Commit-phase bank access (called only after kernel step succeeds or commits FAILED). */
static inline void cetta_qdag_bank_commit_access(CettaQdagSort *s, uint32_t slot, bool take) {
    if (take) {
        s->slots[slot] = NULL;
        uint32_t i0 = slot >> 6;
        uint64_t prev0 = s->l0[i0];
        s->l0[i0] = prev0 | (1ULL << (slot & 63u));
        if (i0 < s->hint_w0) s->hint_w0 = i0;
        if (CETTA_QDAG_UNLIKELY(prev0 == 0ULL)) {
            uint32_t i1 = i0 >> 6;
            uint32_t i2 = i1 >> 6;
            s->l1[i1] |= (1ULL << (i0 & 63u));
            s->l2[i2] |= (1ULL << (i1 & 63u));
        }
        s->live_slots--;
        cetta_qdag_mru_evict(s, slot);
    } else {
        cetta_qdag_mru_push(s, slot);
    }
}

static inline bool cetta_qdag_bank_read(CettaQdagSort *s, uint32_t slot, bool take, void **out) {
    if (!cetta_qdag_bank_peek(s, slot, out)) return false;
    cetta_qdag_bank_commit_access(s, slot, take);
    return true;
}

/* The values that a sort holds, first those on its stack, then those in the
 * slots in use. Start with AT = 0. */
static inline bool cetta_qdag_sort_next(const CettaQdagSort *s, uint64_t *at, void **out) {
    while (*at < s->sp) {
        void *v = s->stk[(*at)++];
        if (v) { *out = v; return true; }
    }
    uint64_t slot = *at - s->sp;
    while (slot < s->next_fresh) {
        uint64_t rest = ~s->l0[slot >> 6] >> (slot & 63u);
        if (!rest) {
            slot = (slot | 63u) + 1u;
            continue;
        }
        slot += cetta_qdag_ctz64(rest);
        if (slot >= s->next_fresh) break;
        void *v = s->slots[slot++];
        if (v) {
            *at = s->sp + slot;
            *out = v;
            return true;
        }
    }
    return false;
}

/* ------------------------------------------------------------------------ */
/* Bijective canonical Ref encoding / decoding                               */
/* ------------------------------------------------------------------------ */

static inline size_t cetta_qdag_put_uleb(uint8_t *out, uint64_t v) {
    size_t n = 0;
    while (v >= 0x80u) {
        out[n++] = (uint8_t)((v & 0x7fu) | 0x80u);
        v >>= 7;
    }
    out[n++] = (uint8_t)v;
    return n;
}

/* Minimal ULEB128 decoder for up to nine bytes, that is, values < 2^63.
 * Returns 0=ok, 1=need_input, 2=malformed, 3=more than nine bytes. */
static inline int cetta_qdag_get_uleb63(const uint8_t **pp, const uint8_t *end,
                                        bool final, uint64_t *out) {
    const uint8_t *p = *pp;
    uint64_t v = 0;
    for (unsigned i = 0; i < 9u; i++) {
        if (p >= end) return final ? 2 : 1;
        uint8_t b = *p++;
        v |= (uint64_t)(b & 0x7fu) << (7u * i);
        if ((b & 0x80u) == 0u) {
            if (i > 0u && b == 0u) return 2;
            *pp = p;
            *out = v;
            return 0;
        }
    }
    return 3;
}

/* The same for lengths, counts and references, which are < 2^62. */
static inline int cetta_qdag_get_uleb(const uint8_t **pp, const uint8_t *end,
                                      bool final, uint64_t *out) {
    const uint8_t *p = *pp;
    int rc = cetta_qdag_get_uleb63(&p, end, final, out);
    if (rc != 0) return rc == 1 ? 1 : 2;
    if (*out >= ((uint64_t)1u << 62)) return 2;
    *pp = p;
    return 0;
}

/* Encodes a bank reference (slot, take) using the unified canonical bijection:
 *   use_mru == 0: minimal ULEB128(2*slot + take)
 *   use_mru == 1:
 *     - codes 0..63:    1-byte MRU hit  (2*idx + take)
 *     - codes 64..inf:  minimal ULEB128(64 + 2*slot + take)
 *       (slots 0..31 -> 64..127 = 1 byte; slots 32..8159 -> 2 bytes; etc.) */
static inline size_t cetta_qdag_encode_ref(const CettaQdagSort *s, uint32_t slot,
                                           bool take, uint8_t *out) {
    uint64_t t = take ? 1u : 0u;
    if (!s->use_mru) {
        return cetta_qdag_put_uleb(out, ((uint64_t)slot << 1) | t);
    }
    int idx = cetta_qdag_mru_find(s, slot);
    if (idx >= 0) {
        out[0] = (uint8_t)(((unsigned)idx << 1) | t);
        return 1u;
    }
    return cetta_qdag_put_uleb(out, 64u + ((uint64_t)slot << 1) + t);
}

/* What the code of a reference means, in O(1) (zero linear scan on decode).
 * Canonical encoder always emits the MRU code when present; decoder accepts
 * either the MRU code (0..63) or direct code (64 + 2*slot + take) as denoting
 * the same (slot, take) access.  False if the code names no slot. */
static inline bool cetta_qdag_ref_of(const CettaQdagSort *s, uint64_t code,
                                     uint32_t *out_slot, bool *out_take) {
    uint64_t slot = code >> 1;
    if (s->use_mru) slot = code < 64u ? s->mru[slot] : (code - 64u) >> 1;
    if (CETTA_QDAG_UNLIKELY(slot >= UINT32_MAX)) return false;
    *out_slot = (uint32_t)slot;
    *out_take = (code & 1u) != 0u;
    return true;
}

/* Decodes a bank reference.  Returns 0=ok, 1=need_input, 2=malformed. */
static inline int cetta_qdag_decode_ref(const CettaQdagSort *s,
                                        const uint8_t **pp, const uint8_t *end,
                                        bool final, uint32_t *out_slot, bool *out_take) {
    uint64_t code = 0;
    int rc = cetta_qdag_get_uleb(pp, end, final, &code);
    if (rc != 0) return rc;
    return cetta_qdag_ref_of(s, code, out_slot, out_take) ? 0 : 2;
}

#endif /* CETTA_QDAG_BANK_H */
