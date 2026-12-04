/* rc_symmap.c - open-addressed hash maps for a sort declared (rep SORT symmap NIL NODE).
 * Generic: constructor ids are parameters (rc_symmap_init).  See rc_symmap.h for the contract.
 *
 * A SymMap value is an immediate: (SYMMAP_TAG_BIT | (version << 20) | id), where SYMMAP_TAG_BIT
 * is bit 62 (never set by Nat, Word, Binary, Slices or Table immediates, allowing rc_symmap_sweep
 * to identify live map handles generically).  Id 0 is the empty map (no array allocated).  Id k > 0
 * names map k of the current run, and only its current version is accepted; any use of an older
 * version stops the run as a refinement violation.
 *
 * Keys are interned byte strings (RC_REP_BYTES): equal byte strings are the same RcINode pointer
 * and carry a precomputed 32-bit hash in RC_INODE(key)->hash, so lookup needs neither hashing nor
 * byte comparison.  Values may be any sort (immediates, interned nodes, or moving heap terms);
 * moving young heap values are tracked in a dirty list for minor GC and evacuated on major GC.
 */
#include "../rule_runtime/rc_rt.h"
#include "rc_symmap.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint16_t sm_c_nil, sm_c_node;
void rc_symmap_init(uint16_t nil_ctor, uint16_t node_ctor) { sm_c_nil = nil_ctor; sm_c_node = node_ctor; }
uint16_t rc_symmap_nil_ctor(void) { return sm_c_nil; }
uint16_t rc_symmap_node_ctor(void) { return sm_c_node; }

typedef struct { T *key; T *val; } RcSymSlot;

typedef struct {
    RcSymSlot *slots;
    uint32_t cap;         /* power of 2, 0 if unallocated */
    uint32_t len;         /* number of stored keys */
    uint64_t version;
    uint32_t *dirty;      /* slot indices holding young heap values since last minor GC */
    size_t ndirty, dirty_cap;
    bool in_use;
    bool marked;
} RcSymMap;

static RcSymMap *smaps;
static size_t nsmaps, smaps_cap, smaps_live;

#define SYMMAP_TAG_BIT     (UINT64_C(1) << 62)
#define SYMMAP_ID_BITS     20u
#define SYMMAP_ID_MASK     ((UINT64_C(1) << SYMMAP_ID_BITS) - 1u)
#define SYMMAP_MAX_VERSION (UINT64_C(1) << 41)
#define SYMMAP_VER_MASK    ((UINT64_C(1) << 41) - 1u)
#define SYMMAP_NUL(c)      ((T *)(uintptr_t)&rc_nul[(c)])

static inline T *sm_value(uint64_t id, uint64_t version) {
    return RC_IMM(SYMMAP_TAG_BIT | ((version & SYMMAP_VER_MASK) << SYMMAP_ID_BITS) | (id & SYMMAP_ID_MASK));
}
static inline bool sm_is_imm_handle(T *x) {
    return RC_IS_IMM(x) && ((RC_IMM_VAL(x) & SYMMAP_TAG_BIT) != 0u);
}

T *rc_symmap_empty(void) { return sm_value(0u, 0u); }

void rc_symmap_reset(void) {
    for (size_t i = 0; i < smaps_cap; i++) {
        free(smaps[i].slots);
        free(smaps[i].dirty);
    }
    free(smaps);
    smaps = NULL;
    nsmaps = smaps_cap = smaps_live = 0;
}

size_t rc_symmap_active(void) { return smaps_live; }

static __attribute__((noinline)) uint64_t sm_new(void) {
    for (size_t i = 0; i < nsmaps; i++) {
        if (!smaps[i].in_use) {
            smaps[i].in_use = true;
            smaps[i].len = 0;
            smaps[i].version = 0;
            smaps[i].ndirty = 0;
            smaps[i].marked = false;
            smaps_live++;
            return (uint64_t)(i + 1u);
        }
    }
    if (nsmaps + 1u > SYMMAP_ID_MASK) rc_refinement_fail("a symmap id");
    if (nsmaps == smaps_cap) {
        size_t cap = smaps_cap ? 2u * smaps_cap : 8u;
        RcSymMap *n = (RcSymMap *)realloc(smaps, cap * sizeof *n);
        if (!n) rc_refinement_fail("memory");
        memset(n + smaps_cap, 0, (cap - smaps_cap) * sizeof *n);
        smaps = n;
        smaps_cap = cap;
    }
    smaps[nsmaps].in_use = true;
    smaps_live++;
    return ++nsmaps;
}

static __attribute__((noinline)) void sm_grow(RcSymMap *m) {
    uint32_t ncap = m->cap ? m->cap * 2u : 16u;
    if (ncap < m->cap) rc_refinement_fail("symmap capacity overflow");
    RcSymSlot *ns = (RcSymSlot *)calloc(ncap, sizeof *ns);
    if (!ns) rc_refinement_fail("memory");
    uint32_t mask = ncap - 1u;
    m->ndirty = 0;
    for (uint32_t i = 0; i < m->cap; i++) {
        T *k = m->slots[i].key;
        if (!k) continue;
        T *v = m->slots[i].val;
        uint32_t j = RC_INODE(k)->hash & mask;
        while (ns[j].key) j = (j + 1u) & mask;
        ns[j].key = k;
        ns[j].val = v;
        if (RC_IS_HEAP(v) && v->space == RC_SPACE_YOUNG) {
            if (m->ndirty == m->dirty_cap) {
                size_t dcap = m->dirty_cap ? 2u * m->dirty_cap : 32u;
                uint32_t *nd = (uint32_t *)realloc(m->dirty, dcap * sizeof *nd);
                if (!nd) { free(ns); rc_refinement_fail("memory"); }
                m->dirty = nd;
                m->dirty_cap = dcap;
            }
            m->dirty[m->ndirty++] = j;
        }
    }
    free(m->slots);
    m->slots = ns;
    m->cap = ncap;
}

static __attribute__((noinline)) void sm_grow_dirty(RcSymMap *m) {
    size_t cap = m->dirty_cap ? 2u * m->dirty_cap : 32u;
    uint32_t *n = (uint32_t *)realloc(m->dirty, cap * sizeof *n);
    if (!n) rc_refinement_fail("memory");
    m->dirty = n;
    m->dirty_cap = cap;
}

static inline void sm_insert(RcSymMap *m, T *key, T *val) {
    if (__builtin_expect(!RC_IS_INODE(key), 0)) rc_refinement_fail("symmap key is not interned bytes");
    if (__builtin_expect((uint64_t)(m->len + 1u) * 2u > (uint64_t)m->cap, 0)) sm_grow(m);
    uint32_t mask = m->cap - 1u;
    uint32_t i = RC_INODE(key)->hash & mask;
    for (;;) {
        T *k = m->slots[i].key;
        if (k == key) {
            m->slots[i].val = val;
            break;
        }
        if (!k) {
            m->slots[i].key = key;
            m->slots[i].val = val;
            m->len++;
            break;
        }
        i = (i + 1u) & mask;
    }
    if (RC_IS_HEAP(val) && val->space == RC_SPACE_YOUNG) {
        if (__builtin_expect(m->ndirty == m->dirty_cap, 0)) sm_grow_dirty(m);
        m->dirty[m->ndirty++] = i;
    }
}

static inline T *sm_bump(uint64_t id) {
    RcSymMap *m = &smaps[id - 1u];
    if (__builtin_expect(++m->version >= SYMMAP_MAX_VERSION, 0)) rc_refinement_fail("a symmap version");
    return sm_value(id, m->version);
}

/* ---- module form (AA-tree) to hash map ---- */
static void sm_fill_from_tree(RcSymMap *m, T *x) {
    if (sm_is_imm_handle(x)) {
        uint64_t v = RC_IMM_VAL(x) & ~SYMMAP_TAG_BIT;
        uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
        if (id == 0u) return;
        if (id > nsmaps || !smaps[id - 1u].in_use || smaps[id - 1u].version != ver)
            rc_refinement_fail("a symmap used after its update");
        const RcSymMap *src = &smaps[id - 1u];
        for (uint32_t i = 0; i < src->cap; i++)
            if (src->slots[i].key) sm_insert(m, src->slots[i].key, src->slots[i].val);
        return;
    }
    if (!RC_IS_HEAP(x)) rc_refinement_fail("a symmap");
    if (x->tag == sm_c_nil) return;
    if (x->tag != sm_c_node || x->n != 5u) rc_refinement_fail("a symmap node");
    sm_fill_from_tree(m, x->k[3]);
    sm_insert(m, x->k[1], x->k[2]);
    sm_fill_from_tree(m, x->k[4]);
}

static __attribute__((noinline)) uint64_t sm_from_module(T *x) {
    if (x->tag == sm_c_nil) return 0u;
    uint64_t id = sm_new();
    RcSymMap *m = &smaps[id - 1u];
    sm_fill_from_tree(m, x);
    m->version = 1u;
    return id;
}

/* returns NULL for empty map, else live RcSymMap*; *id_out receives id (0 for empty) */
static inline RcSymMap *sm_of(T *x, uint64_t *id_out) {
    if (__builtin_expect(RC_IS_HEAP(x), 0)) {
        uint64_t id = sm_from_module(x);
        *id_out = id;
        return id ? &smaps[id - 1u] : NULL;
    }
    if (__builtin_expect(!sm_is_imm_handle(x), 0)) rc_refinement_fail("a symmap");
    uint64_t v = RC_IMM_VAL(x) & ~SYMMAP_TAG_BIT;
    uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
    *id_out = id;
    if (__builtin_expect(id == 0u, 0)) return NULL;
    if (__builtin_expect(id > nsmaps, 0)) rc_refinement_fail("a symmap of another run");
    RcSymMap *m = &smaps[id - 1u];
    if (__builtin_expect(!m->in_use || m->version != ver, 0))
        rc_refinement_fail("a symmap used after its update");
    return m;
}

/* ---- hash map to canonical balanced AA-tree read-back (sorted by rc_bytes_cmp) ---- */
static int sm_slot_cmp(const void *a, const void *b) {
    const RcSymSlot *sa = (const RcSymSlot *)a, *sb = (const RcSymSlot *)b;
    return rc_bytes_cmp(sa->key, sb->key);
}

static uint64_t sm_balanced_height(size_t n) {
    if (n == 0u) return 0u;
    size_t mid = n / 2u;
    uint64_t hl = sm_balanced_height(mid);
    uint64_t hr = sm_balanced_height(n - mid - 1u);
    return 1u + (hl > hr ? hl : hr);
}

static T *sm_build_tree(const RcSymSlot *arr, size_t lo, size_t hi, uint64_t *lv_out) {
    if (lo >= hi) {
        if (lv_out) *lv_out = 0u;
        return SYMMAP_NUL(sm_c_nil);
    }
    size_t mid = lo + (hi - lo) / 2u;
    uint64_t ll = 0u, rl = 0u;
    T *l = sm_build_tree(arr, lo, mid, &ll);
    T *r = sm_build_tree(arr, mid + 1u, hi, &rl);
    uint64_t lv = 1u + (ll > rl ? ll : rl);
    if (lv_out) *lv_out = lv;
    return rc_mk5(sm_c_node, RC_IMM(lv), arr[mid].key, arr[mid].val, l, r);
}

static RcSymSlot *sm_sorted_entries(const RcSymMap *m, size_t *n_out) {
    size_t n = m ? (size_t)m->len : 0u;
    *n_out = n;
    if (!n) return NULL;
    RcSymSlot *arr = (RcSymSlot *)malloc(n * sizeof *arr);
    if (!arr) rc_refinement_fail("memory");
    size_t j = 0;
    for (uint32_t i = 0; i < m->cap; i++)
        if (m->slots[i].key) arr[j++] = m->slots[i];
    qsort(arr, n, sizeof *arr, sm_slot_cmp);
    return arr;
}

uint16_t rc_symmap_tag(T *x) {
    uint64_t id;
    RcSymMap *m = sm_of(x, &id);
    return (!m || m->len == 0u) ? sm_c_nil : sm_c_node;
}

T *rc_symmap_kid(T *x, int i) {
    uint64_t id;
    RcSymMap *m = sm_of(x, &id);
    if (!m || m->len == 0u) rc_refinement_fail("kid of empty symmap");
    size_t n = 0;
    RcSymSlot *arr = sm_sorted_entries(m, &n);
    size_t mid = n / 2u;
    T *res;
    switch (i) {
    case 0: res = RC_IMM(sm_balanced_height(n)); break;
    case 1: res = arr[mid].key; break;
    case 2: res = arr[mid].val; break;
    case 3: res = sm_build_tree(arr, 0u, mid, NULL); break;
    case 4: res = sm_build_tree(arr, mid + 1u, n, NULL); break;
    default: free(arr); rc_refinement_fail("bad symmap kid");
    }
    free(arr);
    return res;
}

T *rc_symmap_readback(T *x) {
    if (RC_IS_HEAP(x)) return x;
    uint64_t id;
    RcSymMap *m = sm_of(x, &id);
    if (!m || m->len == 0u) return SYMMAP_NUL(sm_c_nil);
    size_t n = 0;
    RcSymSlot *arr = sm_sorted_entries(m, &n);
    T *t = sm_build_tree(arr, 0u, n, NULL);
    free(arr);
    return t;
}

/* ---- map extensionality & BST check (for -DRC_CHECK_NATIVE) ---- */
static bool sm_collect_bst(T *x, RcSymSlot **buf, size_t *len, size_t *cap) {
    if (sm_is_imm_handle(x)) {
        uint64_t v = RC_IMM_VAL(x) & ~SYMMAP_TAG_BIT;
        uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
        if (id == 0u) return true;
        if (id > nsmaps || !smaps[id - 1u].in_use || smaps[id - 1u].version != ver) return false;
        size_t n = 0;
        RcSymSlot *arr = sm_sorted_entries(&smaps[id - 1u], &n);
        if (n > 0u) {
            if (*len > 0u && rc_bytes_cmp((*buf)[*len - 1u].key, arr[0].key) >= 0) {
                free(arr);
                return false;
            }
            if (*len + n > *cap) {
                size_t ncap = *cap ? *cap : 32u;
                while (ncap < *len + n) ncap *= 2u;
                RcSymSlot *nb = (RcSymSlot *)realloc(*buf, ncap * sizeof *nb);
                if (!nb) { free(arr); rc_refinement_fail("memory"); }
                *buf = nb;
                *cap = ncap;
            }
            memcpy(*buf + *len, arr, n * sizeof *arr);
            *len += n;
        }
        free(arr);
        return true;
    }
    if (!RC_IS_HEAP(x)) return false;
    if (x->tag == sm_c_nil) return true;
    if (x->tag != sm_c_node || x->n != 5u) return false;
    if (!sm_collect_bst(x->k[3], buf, len, cap)) return false;
    if (*len > 0u && rc_bytes_cmp((*buf)[*len - 1u].key, x->k[1]) >= 0) return false;
    if (*len == *cap) {
        size_t ncap = *cap ? *cap * 2u : 32u;
        RcSymSlot *nb = (RcSymSlot *)realloc(*buf, ncap * sizeof *nb);
        if (!nb) rc_refinement_fail("memory");
        *buf = nb;
        *cap = ncap;
    }
    (*buf)[(*len)++] = (RcSymSlot){x->k[1], x->k[2]};
    return sm_collect_bst(x->k[4], buf, len, cap);
}

bool rc_symmap_tree_equiv(T *a, T *b) {
    if (a == b) return true;
    RcSymSlot *ea = NULL, *eb = NULL;
    size_t na = 0, ca = 0, nb = 0, cb = 0;
    bool ok = sm_collect_bst(a, &ea, &na, &ca) && sm_collect_bst(b, &eb, &nb, &cb) && na == nb;
    for (size_t i = 0; ok && i < na; i++) {
        if (ea[i].key != eb[i].key || !rc_term_equal(ea[i].val, eb[i].val)) ok = false;
    }
    free(ea);
    free(eb);
    return ok;
}

/* ---- the blocks ---- */
bool rc_symmap_lookup(T *m_val, T *key, T **val_out) {
    uint64_t id;
    RcSymMap *m = sm_of(m_val, &id);
    if (!m || m->len == 0u) return false;
    if (__builtin_expect(!RC_IS_INODE(key), 0)) rc_refinement_fail("symmap key is not interned bytes");
    uint32_t mask = m->cap - 1u;
    uint32_t i = RC_INODE(key)->hash & mask;
    for (;;) {
        T *k = m->slots[i].key;
        if (k == key) { *val_out = m->slots[i].val; return true; }
        if (!k) return false;
        i = (i + 1u) & mask;
    }
}

T *rc_symmap_put(T *m_val, T *key, T *val) {
    uint64_t id;
    RcSymMap *m = sm_of(m_val, &id);
    if (!m) {
        id = sm_new();
        m = &smaps[id - 1u];
    }
    sm_insert(m, key, val);
    return sm_bump(id);
}

/* ---- collector hooks & generic unreachable-map reclamation ---- */
void rc_symmap_roots(int major, T *(*evac)(T *x)) {
    for (size_t k = 0; k < nsmaps; k++) {
        RcSymMap *m = &smaps[k];
        if (!m->in_use) continue;
        if (major) {
            for (uint32_t i = 0; i < m->cap; i++)
                if (m->slots[i].key) m->slots[i].val = evac(m->slots[i].val);
        } else {
            for (size_t d = 0; d < m->ndirty; d++) {
                uint32_t idx = m->dirty[d];
                if (idx < m->cap && m->slots[idx].key)
                    m->slots[idx].val = evac(m->slots[idx].val);
            }
        }
        m->ndirty = 0;
    }
}

static void sm_mark_val(T *x) {
    if (!x) return;
    if (sm_is_imm_handle(x)) {
        uint64_t v = RC_IMM_VAL(x) & ~SYMMAP_TAG_BIT;
        uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
        if (id > 0u && id <= nsmaps && smaps[id - 1u].in_use && smaps[id - 1u].version == ver) {
            RcSymMap *m = &smaps[id - 1u];
            if (!m->marked) {
                m->marked = true;
                for (uint32_t i = 0; i < m->cap; i++)
                    if (m->slots[i].key) sm_mark_val(m->slots[i].val);
            }
        }
        return;
    }
    if (!RC_IS_HEAP(x) || (x->flags & RC_FLAG_BYTES)) return;
    for (uint32_t i = 0; i < x->n; i++) sm_mark_val(x->k[i]);
}

void rc_symmap_sweep(T *const *roots, size_t nroots, size_t (*extra_mark)(void (*mark)(T *))) {
    if (!smaps_live) return;
    for (size_t i = 0; i < nsmaps; i++) smaps[i].marked = false;
    for (size_t i = 0; i < nroots; i++) sm_mark_val(roots[i]);
    if (extra_mark) extra_mark(sm_mark_val);
    for (size_t i = 0; i < nsmaps; i++) {
        RcSymMap *m = &smaps[i];
        if (!m->in_use || m->marked) continue;
        if (m->cap <= 64u && m->slots) {
            memset(m->slots, 0, (size_t)m->cap * sizeof *m->slots);
        } else {
            free(m->slots);
            m->slots = NULL;
            m->cap = 0;
        }
        m->len = 0;
        m->version = 0;
        m->ndirty = 0;
        m->in_use = false;
        smaps_live--;
    }
}

void rc_symmap_stats(uint64_t *maps, uint64_t *entries) {
    uint64_t e = 0;
    for (size_t i = 0; i < nsmaps; i++)
        if (smaps[i].in_use) e += smaps[i].len;
    *maps = smaps_live;
    *entries = e;
}

/* Inline fast paths for translation units that #include rc_symmap.c ahead of generated rules */
static inline __attribute__((always_inline)) bool rc_symmap_lookup_fast_(T *m_val, T *key, T **val_out) {
    if (__builtin_expect(sm_is_imm_handle(m_val) && RC_IS_INODE(key), 1)) {
        uint64_t v = RC_IMM_VAL(m_val) & ~SYMMAP_TAG_BIT;
        uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
        if (__builtin_expect(id - 1u < nsmaps, 1)) {
            const RcSymMap *m = &smaps[id - 1u];
            if (__builtin_expect(m->in_use && m->version == ver && m->cap > 0u, 1)) {
                uint32_t mask = m->cap - 1u;
                uint32_t i = RC_INODE(key)->hash & mask;
                for (;;) {
                    T *k = m->slots[i].key;
                    if (k == key) { *val_out = m->slots[i].val; return true; }
                    if (!k) return false;
                    i = (i + 1u) & mask;
                }
            }
        } else if (id == 0u) {
            return false;
        }
    }
    return rc_symmap_lookup(m_val, key, val_out);
}

static inline __attribute__((always_inline)) T *rc_symmap_put_fast_(T *m_val, T *key, T *val) {
    if (__builtin_expect(sm_is_imm_handle(m_val) && RC_IS_INODE(key), 1)) {
        uint64_t v = RC_IMM_VAL(m_val) & ~SYMMAP_TAG_BIT;
        uint64_t id = v & SYMMAP_ID_MASK, ver = v >> SYMMAP_ID_BITS;
        if (__builtin_expect(id - 1u < nsmaps, 1)) {
            RcSymMap *m = &smaps[id - 1u];
            if (__builtin_expect(m->in_use && m->version == ver && ver + 1u < SYMMAP_MAX_VERSION &&
                                 (uint64_t)(m->len + 1u) * 2u <= (uint64_t)m->cap &&
                                 !(RC_IS_HEAP(val) && val->space == RC_SPACE_YOUNG), 1)) {
                uint32_t mask = m->cap - 1u;
                uint32_t i = RC_INODE(key)->hash & mask;
                for (;;) {
                    T *k = m->slots[i].key;
                    if (k == key) { m->slots[i].val = val; break; }
                    if (!k) { m->slots[i].key = key; m->slots[i].val = val; m->len++; break; }
                    i = (i + 1u) & mask;
                }
                m->version = ver + 1u;
                return sm_value(id, ver + 1u);
            }
        }
    }
    return rc_symmap_put(m_val, key, val);
}

#ifdef rc_symmap_lookup
#undef rc_symmap_lookup
#endif
#define rc_symmap_lookup(m, k, out) rc_symmap_lookup_fast_((m), (k), (out))
#ifdef rc_symmap_put
#undef rc_symmap_put
#endif
#define rc_symmap_put(m, k, v) rc_symmap_put_fast_((m), (k), (v))
