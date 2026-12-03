/* rc_intern.c - the interning store (see rc_intern.h for the contract). */
#include "rc_intern.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint32_t hash; uint32_t pad; RcINode *node; } Slot;
static Slot *slot;              /* open addressing, power-of-two capacity; the hash beside the node */
static size_t cap, count;
static uint64_t bytes_live, bytes_live_base, bytes_since, ncollect, nfreed;
static bool fresh, active;
T **rc_intern_nullary_tab;      /* nullary[c]: the node of constructor c, made at first use */
size_t rc_intern_nnullary;
static void (*on_collect[8])(void);
static int non_collect;

/* Slab bump allocator for small interned nodes (payload <= 64 bytes, 8-byte aligned):
 * eliminates per-node malloc/free overhead and packs co-created nodes onto contiguous
 * cache lines.  Dead slab nodes returned by rc_intern_collect go onto per-size-class
 * freelists; rc_intern_free releases all slabs in O(#slabs). */
#define RC_SLAB_MAX_PAYLOAD 64u
#define RC_SLAB_NCLS ((RC_SLAB_MAX_PAYLOAD >> 3) + 1u)
#define RC_SLAB_INIT_BYTES ((size_t)64 << 10)
#define RC_SLAB_MAX_BYTES ((size_t)1 << 20)
typedef struct RcISlab {
    struct RcISlab *next;
    size_t cap;
    uint8_t data[];
} RcISlab;
static RcISlab *slabs;
static uint8_t *slab_cur, *slab_end;
static size_t slab_next_cap;
static void *slab_free[RC_SLAB_NCLS];

static inline size_t node_payload(const RcINode *x) {
    return x->ctor == RC_INTERN_BYTES
        ? ((size_t)x->n + 7u) & ~(size_t)7u
        : ((size_t)x->n + (size_t)x->nslots) * sizeof(T *);
}

#define KEEP_BYTES ((uint64_t)16 << 20)

static _Noreturn void oom(void) { rc_refinement_fail("the interning store is out of memory"); }

/* the slot table (random lookups: a large one on large pages, rc_alloc_table) */
static Slot *slots_new(size_t n) { return rc_alloc_table(n * sizeof(Slot)); }

static inline uint32_t mix(uint64_t h) {
    h ^= h >> 33; h *= 0xff51afd7ed558ccdull; h ^= h >> 33; h *= 0xc4ceb9fe1a85ec53ull; h ^= h >> 33;
    return (uint32_t)h;
}
static uint32_t hash_node(uint16_t c, uint32_t n, T *const *kids) {
    uint64_t h = 0x9e3779b97f4a7c15ull ^ ((uint64_t)c << 32) ^ n;
    for (uint32_t i = 0; i < n; i++) h = (h ^ (uint64_t)(uintptr_t)kids[i]) * 0x100000001b3ull + (h >> 29);
    return mix(h);
}
static uint32_t hash_bytes(const uint8_t *b, size_t n) {
    uint64_t h = 1469598103934665603ull ^ RC_INTERN_BYTES;
    for (size_t i = 0; i < n; i++) { h ^= b[i]; h *= 1099511628211ull; }
    return mix(h ^ n);
}

static void grow(void) {
    size_t ncap = cap ? 2 * cap : 4096;
    Slot *ns = slots_new(ncap);
    if (!ns) oom();
    for (size_t i = 0; i < cap; i++) {
        RcINode *x = slot[i].node;
        if (!x) continue;
        size_t j = x->hash & (ncap - 1);
        while (ns[j].node) j = (j + 1) & (ncap - 1);
        ns[j] = slot[i];
    }
    free(slot);
    slot = ns;
    cap = ncap;
}

static RcINode *new_node_slow(size_t payload) {
    size_t sz = sizeof(RcINode) + payload;
    if (payload > RC_SLAB_MAX_PAYLOAD) {
        RcINode *x = malloc(sz);
        if (!x) oom();
        return x;
    }
    size_t scap = slab_next_cap ? slab_next_cap : RC_SLAB_INIT_BYTES;
    if (scap < sz) scap = sz;
    RcISlab *s = malloc(sizeof(RcISlab) + scap);
    if (!s) oom();
    s->next = slabs;
    s->cap = scap;
    slabs = s;
    slab_next_cap = scap < RC_SLAB_MAX_BYTES ? scap * 2u : RC_SLAB_MAX_BYTES;
    slab_cur = s->data + sz;
    slab_end = s->data + scap;
    return (RcINode *)s->data;
}

static inline RcINode *new_node(size_t payload) {
    size_t sz = sizeof(RcINode) + payload;
    bytes_live += sz;
    bytes_since += sz;
    if (__builtin_expect(payload <= RC_SLAB_MAX_PAYLOAD, 1)) {
        size_t cls = payload >> 3;
        void *p = slab_free[cls];
        if (__builtin_expect(p != NULL, 0)) {
            void *next;
            memcpy(&next, p, sizeof next);
            slab_free[cls] = next;
            return (RcINode *)p;
        }
        if (__builtin_expect(slab_cur != NULL && (size_t)(slab_end - slab_cur) >= sz, 1)) {
            RcINode *x = (RcINode *)slab_cur;
            slab_cur += sz;
            return x;
        }
    }
    return new_node_slow(payload);
}

static inline bool same_kids(T *const *a, T *const *b, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (a[i] != b[i]) return false;
    return true;
}
/* A direct-mapped front cache of the nodes of at most three children looked up or made last: an
 * entry holds a node's constructor and children beside the node, so a repeated construction is found
 * without probing the table or reading the node.  Cleared whenever nodes may be freed. */
#ifndef RC_INTERN_FRONT_BITS
#define RC_INTERN_FRONT_BITS 12
#endif
#ifndef RC_INTERN_FRONT2_BITS
#define RC_INTERN_FRONT2_BITS 14
#endif
typedef struct { uint16_t c; uint8_t n; uint8_t shared; uint32_t h; T *k[3]; RcINode *x; } FrontEntry;
typedef struct { uint32_t h; uint16_t c; uint16_t shared; T *k0; T *k1; RcINode *x; } Front2;
static FrontEntry *front;
static Front2 *front2;
#define RC_INTERN_FRONT_LEN  ((size_t)1 << RC_INTERN_FRONT_BITS)
#define RC_INTERN_FRONT2_LEN ((size_t)1 << RC_INTERN_FRONT2_BITS)
#define RC_INTERN_FRONT_MIN  1024u
static void front_clear(void) {
    if (front) memset(front, 0, RC_INTERN_FRONT_LEN * sizeof *front);
    if (front2) memset(front2, 0, RC_INTERN_FRONT2_LEN * sizeof *front2);
}
static inline uint32_t hash_node2(uint16_t c, T *k0, T *k1) {
    uint64_t a = ((uint64_t)(uintptr_t)k0 ^ ((uint64_t)c * 0x9e3779b97f4a7c15ull)) * 0xff51afd7ed558ccdull;
    uint64_t b = ((uint64_t)(uintptr_t)k1 ^ 0x517cc1b727220a95ull) * 0xc4ceb9fe1a85ec53ull;
    uint64_t h = a ^ (b >> 27) ^ (b << 37);
    h ^= h >> 33;
    h *= 0x94d049bb133111ebull;
    return (uint32_t)(h ^ (h >> 32));
}
#ifndef RC_INTERN_TRACK_DAG
#define RC_INTERN_TRACK_DAG 1
#endif
T *rc_intern_node2(uint16_t c, T *k0, T *k1) {
    if (__builtin_expect(!active, 0)) rc_intern_begin();
    uint32_t h = hash_node2(c, k0, k1);
    Front2 *f = NULL;
    if (__builtin_expect(front2 != NULL, 1)) {
        f = &front2[h >> (32 - RC_INTERN_FRONT2_BITS)];
        if (__builtin_expect(f->x != NULL && f->h == h && f->c == c && f->k0 == k0 && f->k1 == k1, 1)) {
#if RC_INTERN_TRACK_DAG
            if (__builtin_expect(!f->shared, 0)) { f->x->meta |= RC_INODE_SHARED; f->shared = 1; }
#endif
            return RC_IVAL(f->x);
        }
    } else if (__builtin_expect(count >= RC_INTERN_FRONT_MIN, 0)) {
        front2 = calloc(RC_INTERN_FRONT2_LEN, sizeof *front2);
        if (front2) f = &front2[h >> (32 - RC_INTERN_FRONT2_BITS)];
    }
    if (__builtin_expect(2 * (count + 1) > cap, 0)) grow();
    size_t mask = cap - 1;
    size_t j = h & mask;
    for (; slot[j].node; j = (j + 1) & mask) {
        if (slot[j].hash == h) {
            RcINode *x = slot[j].node;
            if (x->ctor == c && x->n == 2u && x->kid[0] == k0 && x->kid[1] == k1) {
#if RC_INTERN_TRACK_DAG
                if (__builtin_expect(!(x->meta & RC_INODE_SHARED), 0)) x->meta |= RC_INODE_SHARED;
                if (f) f->shared = 1;
#endif
                if (f) { f->h = h; f->c = c; f->k0 = k0; f->k1 = k1; f->x = x; }
                return RC_IVAL(x);
            }
        }
    }
    uint8_t ns = rc_ctor_slots[c];
    RcINode *x = new_node((2u + ns) * sizeof(T *));
#if RC_INTERN_TRACK_DAG
    uint32_t max_h = 0;
    if (RC_IS_INODE(k0)) {
        RcINode *ch = RC_INODE(k0);
        uint32_t m = ch->meta;
        max_h = m & RC_INODE_H_MASK;
        if (!(m & RC_INODE_SHARED))
            ch->meta = (m & RC_INODE_USED1) ? (m | RC_INODE_SHARED) : (m | RC_INODE_USED1);
    }
    if (RC_IS_INODE(k1)) {
        RcINode *ch = RC_INODE(k1);
        uint32_t m = ch->meta;
        uint32_t ch_h = m & RC_INODE_H_MASK;
        if (ch_h > max_h) max_h = ch_h;
        if (!(m & RC_INODE_SHARED))
            ch->meta = (m & RC_INODE_USED1) ? (m | RC_INODE_SHARED) : (m | RC_INODE_USED1);
    }
    x->meta = max_h < RC_INODE_H_MASK ? max_h + 1u : RC_INODE_H_MASK;
#else
    x->meta = 0;
#endif
    x->hash = h; x->ctor = c; x->mark = 0; x->nslots = ns; x->n = 2u;
    x->kid[0] = k0; x->kid[1] = k1;
    for (uint32_t i = 0; i < ns; i++) x->kid[2u + i] = NULL;
    slot[j].hash = h; slot[j].node = x;
    count++;
    if (f) { f->h = h; f->c = c; f->shared = 0; f->k0 = k0; f->k1 = k1; f->x = x; }
    return RC_IVAL(x);
}
T *rc_intern_node(uint16_t c, uint32_t n, T *const *kids) {
    if (n == 2u) return rc_intern_node2(c, kids[0], kids[1]);
    if (!active) rc_intern_begin();
    uint32_t h = hash_node(c, n, kids);
    FrontEntry *f = NULL;
    if (n <= 3) {
        if (__builtin_expect(front != NULL, 1)) {
            f = &front[h >> (32 - RC_INTERN_FRONT_BITS)];
            if (f->x && f->h == h && f->c == c && f->n == n && same_kids(f->k, kids, n)) {
#if RC_INTERN_TRACK_DAG
                if (__builtin_expect(!f->shared, 0)) { f->x->meta |= RC_INODE_SHARED; f->shared = 1; }
#endif
                return RC_IVAL(f->x);
            }
        } else if (__builtin_expect(count >= RC_INTERN_FRONT_MIN, 0)) {
            front = calloc(RC_INTERN_FRONT_LEN, sizeof *front);
            if (front) f = &front[h >> (32 - RC_INTERN_FRONT_BITS)];
        }
    }
    if (2 * (count + 1) > cap) grow();
    size_t j = h & (cap - 1);
    for (; slot[j].node; j = (j + 1) & (cap - 1)) {
        if (slot[j].hash == h) {
            RcINode *x = slot[j].node;
            if (x->ctor == c && x->n == n && same_kids(x->kid, kids, n)) {
#if RC_INTERN_TRACK_DAG
                if (!(x->meta & RC_INODE_SHARED)) x->meta |= RC_INODE_SHARED;
                if (f) f->shared = 1;
#endif
                if (f) { f->c = c; f->n = (uint8_t)n; f->h = h; for (uint32_t i = 0; i < n; i++) f->k[i] = kids[i]; f->x = x; }
                return RC_IVAL(x);
            }
        }
    }
    uint8_t ns = rc_ctor_slots[c];
    RcINode *x = new_node((n + ns) * sizeof(T *));
#if RC_INTERN_TRACK_DAG
    uint32_t max_h = 0;
    for (uint32_t i = 0; i < n; i++) {
        if (RC_IS_INODE(kids[i])) {
            RcINode *ch = RC_INODE(kids[i]);
            uint32_t m = ch->meta;
            uint32_t ch_h = m & RC_INODE_H_MASK;
            if (ch_h > max_h) max_h = ch_h;
            if (!(m & RC_INODE_SHARED))
                ch->meta = (m & RC_INODE_USED1) ? (m | RC_INODE_SHARED) : (m | RC_INODE_USED1);
        }
    }
#endif
    x->hash = h; x->ctor = c; x->mark = 0; x->nslots = ns; x->n = n;
    uint32_t diag = 0u;
    if (n == 0u) diag = RC_INODE_DIAG;
    else if (n == 3u && kids[0] == kids[1] && RC_IS_INODE(kids[2]) && (RC_INODE(kids[2])->meta & RC_INODE_DIAG))
        diag = RC_INODE_DIAG;
#if RC_INTERN_TRACK_DAG
    x->meta = (n ? (max_h < RC_INODE_H_MASK ? max_h + 1u : RC_INODE_H_MASK) : 0u) | diag;
#else
    x->meta = diag;
#endif
    if (n) memcpy(x->kid, kids, n * sizeof(T *));
    for (uint32_t i = 0; i < ns; i++) x->kid[n + i] = NULL;
    slot[j].hash = h; slot[j].node = x;
    count++;
    if (f) { f->c = c; f->n = (uint8_t)n; f->shared = 0; f->h = h; for (uint32_t i = 0; i < n; i++) f->k[i] = kids[i]; f->x = x; }
    return RC_IVAL(x);
}

T *rc_intern_bytes(const uint8_t *b, size_t n) {
    if (!active) rc_intern_begin();
    if (n > UINT32_MAX) rc_refinement_fail("a byte string too long for the interning store");
    uint32_t h = hash_bytes(b, n);
    if (2 * (count + 1) > cap) grow();
    size_t j = h & (cap - 1);
    for (; slot[j].node; j = (j + 1) & (cap - 1)) {
        RcINode *x = slot[j].node;
        if (slot[j].hash == h && x->ctor == RC_INTERN_BYTES && x->n == n && (n == 0 || !memcmp(x->kid, b, n))) return RC_IVAL(x);
    }
    RcINode *x = new_node((n + 7) & ~(size_t)7);
    x->hash = h; x->ctor = RC_INTERN_BYTES; x->mark = 0; x->nslots = 0; x->n = (uint32_t)n; x->meta = 0;
    if (n) memcpy(x->kid, b, n);
    slot[j].hash = h; slot[j].node = x;
    count++;
    return RC_IVAL(x);
}

T *rc_intern_nullary(uint16_t c) {
    if (c < rc_intern_nnullary && rc_intern_nullary_tab[c]) return rc_intern_nullary_tab[c];
    if (c >= rc_intern_nnullary) {
        size_t nn = (size_t)c + 64;
        T **a = realloc(rc_intern_nullary_tab, nn * sizeof *a);
        if (!a) oom();
        memset(a + rc_intern_nnullary, 0, (nn - rc_intern_nnullary) * sizeof *a);
        rc_intern_nullary_tab = a;
        rc_intern_nnullary = nn;
    }
    return rc_intern_nullary_tab[c] = rc_intern_node(c, 0, NULL);
}

/* ---- collection ---- */
static RcINode **mstack;
static size_t msp, mcap;
static void mark_push(RcINode *x) {
    if (x->mark) return;
    x->mark = 1;
    if (x->ctor == RC_INTERN_BYTES || x->n == 0) return;
    if (msp == mcap) {
        mcap = mcap ? 2 * mcap : 1024;
        RcINode **s = realloc(mstack, mcap * sizeof *s);
        if (!s) oom();
        mstack = s;
    }
    mstack[msp++] = x;
}
static void mark_value(T *v, void *ctx) {
    (void)ctx;
    if (!RC_IS_INODE(v)) return;
    mark_push(RC_INODE(v));
    while (msp) {
        RcINode *x = mstack[--msp];
        for (uint32_t i = 0; i < x->n; i++)
            if (RC_IS_INODE(x->kid[i])) mark_push(RC_INODE(x->kid[i]));
    }
}

void rc_intern_on_collect(void (*fn)(void)) {
    for (int i = 0; i < non_collect; i++) if (on_collect[i] == fn) return;
    if (non_collect < 8) on_collect[non_collect++] = fn;
}

size_t (*rc_intern_held_hook)(void (*mark)(T *v));
static uint64_t epoch;
static uint64_t collect_gen = 1;
uint64_t rc_intern_epoch(void) { return epoch; }
uint64_t rc_intern_collect_gen(void) { return collect_gen; }
static void mark_held(T *v) { mark_value(v, NULL); }

/* the live values are those rc_walk_live reaches and the host's held values: call after rc_major_now
 * (or with an empty heap) */
void rc_intern_collect(int nroots) {
    if (!active || !cap) return;
    collect_gen++;
    front_clear();
    for (int i = 0; i < non_collect; i++) on_collect[i]();
    rc_walk_live(nroots, mark_value, NULL);
    for (size_t c = 0; c < rc_intern_nnullary; c++) if (rc_intern_nullary_tab[c]) mark_value(rc_intern_nullary_tab[c], NULL);
    if (rc_intern_held_hook) rc_intern_held_hook(mark_held);
    size_t live = 0;
    for (size_t i = 0; i < cap; i++) if (slot[i].node && slot[i].node->mark) live++;
    size_t ncap = 4096;
    while (ncap < 2 * (live + 1)) ncap *= 2;
    Slot *ns = slots_new(ncap);
    if (!ns) oom();
    for (size_t i = 0; i < cap; i++) {
        RcINode *x = slot[i].node;
        if (!x) continue;
        if (!x->mark) {
            size_t payload = node_payload(x);
            size_t sz = sizeof(RcINode) + payload;
            bytes_live -= sz;
            nfreed++;
            if (payload <= RC_SLAB_MAX_PAYLOAD) {
                size_t cls = payload >> 3;
                void *next = slab_free[cls];
                memcpy(x, &next, sizeof next);
                slab_free[cls] = x;
            } else {
                free(x);
            }
            continue;
        }
        x->mark = 0;
        x->meta &= ~RC_INODE_LAW_MASK;
        for (uint32_t k = 0; k < x->nslots; k++) x->kid[x->n + k] = NULL;   /* the memo slots are caches */
        size_t j = x->hash & (ncap - 1);
        while (ns[j].node) j = (j + 1) & (ncap - 1);
        ns[j] = slot[i];
    }
    free(slot);
    slot = ns;
    cap = ncap;
    count = live;
    bytes_live_base = bytes_live;
    bytes_since = 0;
    ncollect++;
}

static __attribute__((noinline)) void rc_intern_safepoint_slow(int nroots) {
    rc_major_now(nroots);
    rc_intern_collect(nroots);
}

void rc_intern_safepoint(int nroots) {
    uint64_t limit = bytes_live_base > KEEP_BYTES ? bytes_live_base : KEEP_BYTES;
    if (__builtin_expect(!active || bytes_since <= limit, 1)) return;
    rc_intern_safepoint_slow(nroots);
}

/* ---- life ---- */
void rc_intern_fresh(bool f) { fresh = f; }
bool rc_intern_active(void) { return active; }
void rc_intern_free(void) {
    if (!active) return;
    collect_gen++;
    free(front);
    front = NULL;
    free(front2);
    front2 = NULL;
    for (int i = 0; i < non_collect; i++) on_collect[i]();
    for (size_t i = 0; i < cap; i++) {
        RcINode *x = slot[i].node;
        if (x && node_payload(x) > RC_SLAB_MAX_PAYLOAD) free(x);
    }
    for (RcISlab *s = slabs; s; ) {
        RcISlab *next = s->next;
        free(s);
        s = next;
    }
    slabs = NULL;
    slab_cur = slab_end = NULL;
    slab_next_cap = 0;
    memset(slab_free, 0, sizeof slab_free);
    free(slot);
    slot = NULL;
    cap = count = 0;
    free(rc_intern_nullary_tab);
    rc_intern_nullary_tab = NULL;
    rc_intern_nnullary = 0;
    bytes_live = bytes_live_base = bytes_since = 0;
    active = false;
    epoch++;
    rc_free_statics();
    rc_reset_constants();
}
void rc_intern_begin(void) {
    if (active && !fresh) return;
    rc_intern_free();
    active = true;
}
void rc_intern_end(void) {
    if (!active) return;
    if (fresh) { rc_intern_free(); return; }
    if (bytes_live <= KEEP_BYTES) return;
    rc_runtime_reset();
    rc_intern_collect(0);
    if (bytes_live > KEEP_BYTES && !(rc_intern_held_hook && rc_intern_held_hook(NULL))) rc_intern_free();
}

RcInternStats rc_intern_stats(void) { return (RcInternStats){count, bytes_live, ncollect, nfreed}; }
