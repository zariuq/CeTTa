/* Split-Slab Locally-Nameless Lean Kernel Core:
 * 1-based interned FName + O(1) prefix-bounded name_to_decl, exact antichain
 * FLevel algebra, 16-byte split FastExpr slabs built on native/mam/, DAG-memoized
 * locally-nameless instantiate/abstract, per-decl param_epoch scope validation,
 * and worker-isolated parallel wave snapshots. */
#define _GNU_SOURCE
#include "lean_fast.h"
#include "eval.h"
#include "deep_call.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

/* =========================================================================
 * 1. Utilities, Memory & Hash Mix
 * ========================================================================= */

static inline __attribute__((always_inline)) uint32_t mix32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x ? x : 1u;
}

static inline __attribute__((always_inline)) uint32_t hash2(uint32_t tag, uint32_t a, uint32_t b) {
    return mix32((tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du));
}

static inline __attribute__((always_inline)) uint32_t hash3(uint32_t tag, uint32_t a, uint32_t b, uint32_t c) {
    return mix32((tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du) ^ (c * 0x27d4eb2fu));
}

static uint32_t fnv1a_32(const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    uint32_t h = 2166136261u;
    for (size_t i = 0; i < len; ++i) h = (h ^ p[i]) * 16777619u;
    return h ? h : 1u;
}

static void advise_hugepage(void *ptr, size_t bytes, bool enable) {
#ifdef MADV_HUGEPAGE
    if (enable && ptr && bytes >= (2u << 20))
        (void)madvise(ptr, bytes, MADV_HUGEPAGE);
#else
    (void)ptr; (void)bytes; (void)enable;
#endif
}

static bool grow_buf(FastKernel *k, void **ptr, uint32_t *cap, uint32_t need, size_t elem, uint32_t init) {
    if (!cetta_mam_grow_slab(ptr, cap, *cap, need, elem, init, k->strat.use_hugepages))
        return fk_fail(k, LEAN_RESOURCE, "slab allocation");
    return true;
}

static bool grow_buf_live(FastKernel *k, void **ptr, uint32_t *cap, uint32_t live, uint32_t need, size_t elem, uint32_t init) {
    if (!cetta_mam_grow_slab(ptr, cap, live, need, elem, init, k->strat.use_hugepages))
        return fk_fail(k, LEAN_RESOURCE, "slab allocation");
    return true;
}

static bool grow_size(FastKernel *k, void **ptr, size_t *cap, size_t need, size_t elem, size_t init) {
    if (need <= *cap) return true;
    size_t n = *cap ? *cap * 2u : init;
    if (n < need) n = need;
    if (n > SIZE_MAX / elem) return fk_fail(k, LEAN_RESOURCE, "buffer capacity");
    void *p = realloc(*ptr, n * elem);
    if (!p) return fk_fail(k, LEAN_RESOURCE, "allocation");
    *ptr = p;
    *cap = n;
    advise_hugepage(p, n * elem, k->strat.use_hugepages);
    return true;
}

bool fk_fail(FastKernel *k, LeanVerdict status, const char *reason) {
    if (k->status == LEAN_ACCEPT) {
        k->status = status;
        k->reason = reason;
        k->eph_dedup_limit = 0u;
    }
    return false;
}

bool fk_give_up(FastKernel *k, LeanLimit limit, const char *reason) {
    if (k->status == LEAN_ACCEPT) k->limit = limit;
    return fk_fail(k, LEAN_RESOURCE, reason);
}

bool fk_tick_slow(FastKernel *k, uintptr_t here, bool ticked) {
    if (k->status != LEAN_ACCEPT) return false;
    size_t depth = here < k->stack_anchor ? k->stack_anchor - here : here - k->stack_anchor;
    if (depth > k->stack_budget) return fk_give_up(k, LEAN_TOO_LARGE, "stack");
    if (ticked) {
        if (k->is_worker && k->wave_first_fail &&
            atomic_load_explicit(k->wave_first_fail, memory_order_relaxed) <= k->wave_job_idx)
            return fk_fail(k, LEAN_RESOURCE, "aborted");
        if (!(k->work & 8191u) && eval_native_interrupted())
            return fk_fail(k, LEAN_RESOURCE, "interrupted");
        return true;
    }
    return fk_give_up(k, LEAN_SPENT, "work");
}

/* =========================================================================
 * 2. Trace Byte Buffer
 * ========================================================================= */

static bool tb_reserve(FastTraceBuf *b, size_t extra) {
    if (b->oom) return false;
    if (b->len + extra <= b->cap) return true;
    size_t ncap = b->cap ? b->cap * 2u : 256u;
    while (ncap < b->len + extra) {
        if (ncap > SIZE_MAX / 2u) { b->oom = true; return false; }
        ncap *= 2u;
    }
    uint8_t *p = realloc(b->data, ncap);
    if (!p) { b->oom = true; return false; }
    b->data = p;
    b->cap = ncap;
    return true;
}

void fk_trace_free(FastTraceBuf *b) {
    free(b->data);
    *b = (FastTraceBuf){0};
}

bool fk_trace_u8(FastTraceBuf *b, uint8_t v) {
    if (!tb_reserve(b, 1)) return false;
    b->data[b->len++] = v;
    return true;
}

bool fk_trace_uleb(FastTraceBuf *b, uint32_t v) {
    do {
        uint8_t byte = (uint8_t)(v & 0x7fu);
        v >>= 7;
        if (v) byte |= 0x80u;
        if (!fk_trace_u8(b, byte)) return false;
    } while (v);
    return true;
}

bool fk_trace_bytes(FastTraceBuf *b, const uint8_t *src, size_t n) {
    if (!n) return true;
    if (!tb_reserve(b, n)) return false;
    memcpy(b->data + b->len, src, n);
    b->len += n;
    return true;
}

/* =========================================================================
 * 3. Export ID Table (delegated to native/mam/cetta_mam_id_table.h)
 * ========================================================================= */

void fk_id_table_free(FastIdTable *t) {
    cetta_mam_id_table_free(t);
}

bool fk_id_table_append(FastKernel *k, FastIdTable *t, uint64_t id, uint32_t val) {
    CettaMamIdStatus st = cetta_mam_id_table_append(t, id, val, k->strat.use_hugepages);
    if (__builtin_expect(st == CETTA_MAM_ID_OK, 1)) return true;
    if (st == CETTA_MAM_ID_DUPLICATE) return fk_fail(k, LEAN_REFUSE, "duplicate export index");
    return fk_fail(k, LEAN_RESOURCE, "export index");
}

bool fk_id_table_get(const FastIdTable *t, uint64_t id, uint32_t *out) {
    return cetta_mam_id_table_get(t, id, out);
}

/* =========================================================================
 * 4. Byte Pool & Canonical Interned Names (1-based: 0=none, 1=anonymous)
 * ========================================================================= */

static bool push_bytes(FastKernel *k, const void *src, size_t len, uint32_t *out_off) {
    if (k->is_worker) {
        if (len > (size_t)FEXPR_IDX_MASK || k->w_bytes_len > FEXPR_IDX_MASK - (uint32_t)len - 1u)
            return fk_fail(k, LEAN_RESOURCE, "worker byte pool overflow");
        if (!grow_buf_live(k, (void **)&k->w_bytes, &k->w_bytes_cap, k->w_bytes_len,
                           k->w_bytes_len + (uint32_t)len + 1u, 1u, 1024u))
            return false;
        uint32_t off = k->w_bytes_len;
        if (len) memcpy(k->w_bytes + off, src, len);
        k->w_bytes[off + len] = '\0';
        k->w_bytes_len = off + (uint32_t)len + 1u;
        *out_off = FK_WORKER_BIT | off;
        return true;
    }
    if (k->bytes_len > FEXPR_IDX_MASK - len - 1u)
        return fk_fail(k, LEAN_RESOURCE, "byte pool overflow");
    if (!grow_size(k, (void **)&k->bytes, &k->bytes_cap, k->bytes_len + len + 1u, 1u, 65536u))
        return false;
    *out_off = (uint32_t)k->bytes_len;
    if (len) memcpy(k->bytes + k->bytes_len, src, len);
    k->bytes[k->bytes_len + len] = '\0';
    k->bytes_len += len + 1u;
    return true;
}

static bool name_tables_grow(FastKernel *k, uint32_t need) {
    if (need <= k->names_cap) return true;
    uint32_t old_cap = k->names_cap;
    uint32_t ncap = old_cap ? old_cap * 2u : 4096u;
    if (ncap < need) ncap = need;
    if (ncap > FEXPR_IDX_MASK) return fk_fail(k, LEAN_RESOURCE, "name table");
    FastName *nn = realloc(k->names, (size_t)ncap * sizeof(*nn));
    uint32_t *nd = realloc(k->name_to_decl, (size_t)ncap * sizeof(*nd));
    uint32_t *pm = realloc(k->param_mark, (size_t)ncap * sizeof(*pm));
    uint32_t *ps = realloc(k->param_slot, (size_t)ncap * sizeof(*ps));
    if (!nn || !nd || !pm || !ps) {
        if (nn) k->names = nn;
        if (nd) k->name_to_decl = nd;
        if (pm) k->param_mark = pm;
        if (ps) k->param_slot = ps;
        return fk_fail(k, LEAN_RESOURCE, "name allocation");
    }
    memset(nd + old_cap, 0, (size_t)(ncap - old_cap) * sizeof(*nd));
    memset(pm + old_cap, 0, (size_t)(ncap - old_cap) * sizeof(*pm));
    memset(ps + old_cap, 0, (size_t)(ncap - old_cap) * sizeof(*ps));
    k->names = nn;
    k->name_to_decl = nd;
    k->param_mark = pm;
    k->param_slot = ps;
    k->names_cap = ncap;
    return true;
}

static bool name_hash_rehash(FastKernel *k) {
    uint32_t ncap = k->name_hash_cap ? k->name_hash_cap * 2u : 8192u;
    uint32_t *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "name hash");
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 2; i < k->names_len; ++i) {
        uint32_t s = k->names[i].hash & mask;
        while (nh[s]) s = (s + 1u) & mask;
        nh[s] = i;
    }
    free(k->name_hash);
    k->name_hash = nh;
    k->name_hash_cap = ncap;
    return true;
}

FName fk_name_str(FastKernel *k, FName parent, const char *s, size_t len) {
    if (k->status) return 0;
    uint32_t sh = fnv1a_32(s, len);
    uint32_t h = hash2(FN_STR, parent, sh);
    if ((size_t)k->names_len * 2u >= k->name_hash_cap) {
        if (!name_hash_rehash(k)) return 0;
    }
    uint32_t mask = k->name_hash_cap - 1u;
    uint32_t slot = h & mask;
    while (k->name_hash[slot]) {
        FName id = k->name_hash[slot];
        const FastName *fn = &k->names[id];
        if (fn->hash == h && fn->kind == FN_STR && fn->parent == parent &&
            fn->len_hi == (uint32_t)len && !memcmp(k->bytes + fn->off, s, len))
            return id;
        slot = (slot + 1u) & mask;
    }
    if (!name_tables_grow(k, k->names_len + 1u)) return 0;
    uint32_t off;
    if (!push_bytes(k, s, len, &off)) return 0;
    FName id = k->names_len++;
    k->names[id] = (FastName){parent, off, (uint32_t)len, h, FN_STR, {0}};
    k->name_hash[slot] = id;
    return id;
}

FName fk_name_num(FastKernel *k, FName parent, uint64_t num) {
    if (k->status) return 0;
    uint32_t lo = (uint32_t)num, hi = (uint32_t)(num >> 32);
    uint32_t h = hash3(FN_NUM, parent, lo, hi);
    if ((size_t)k->names_len * 2u >= k->name_hash_cap) {
        if (!name_hash_rehash(k)) return 0;
    }
    uint32_t mask = k->name_hash_cap - 1u;
    uint32_t slot = h & mask;
    while (k->name_hash[slot]) {
        FName id = k->name_hash[slot];
        const FastName *fn = &k->names[id];
        if (fn->hash == h && fn->kind == FN_NUM && fn->parent == parent &&
            fn->off == lo && fn->len_hi == hi)
            return id;
        slot = (slot + 1u) & mask;
    }
    if (!name_tables_grow(k, k->names_len + 1u)) return 0;
    FName id = k->names_len++;
    k->names[id] = (FastName){parent, lo, hi, h, FN_NUM, {0}};
    k->name_hash[slot] = id;
    return id;
}

FName fk_name_bignum(FastKernel *k, FName parent, const char *digits, size_t len) {
    if (k->status) return 0;
    /* Normalize any value fitting in uint64_t onto FN_NUM so spellings never split! */
    if (len > 0 && len <= 20) {
        uint64_t v = 0;
        bool fits = true;
        for (size_t i = 0; i < len; ++i) {
            uint64_t d = (uint64_t)(digits[i] - '0');
            if (d > 9u || v > (UINT64_MAX - d) / 10u) { fits = false; break; }
            v = v * 10u + d;
        }
        if (fits) return fk_name_num(k, parent, v);
    }
    uint32_t sh = fnv1a_32(digits, len);
    uint32_t h = hash2(FN_BIGNUM, parent, sh);
    if ((size_t)k->names_len * 2u >= k->name_hash_cap) {
        if (!name_hash_rehash(k)) return 0;
    }
    uint32_t mask = k->name_hash_cap - 1u;
    uint32_t slot = h & mask;
    while (k->name_hash[slot]) {
        FName id = k->name_hash[slot];
        const FastName *fn = &k->names[id];
        if (fn->hash == h && fn->kind == FN_BIGNUM && fn->parent == parent &&
            fn->len_hi == (uint32_t)len && !memcmp(k->bytes + fn->off, digits, len))
            return id;
        slot = (slot + 1u) & mask;
    }
    if (!name_tables_grow(k, k->names_len + 1u)) return 0;
    uint32_t off;
    if (!push_bytes(k, digits, len, &off)) return 0;
    FName id = k->names_len++;
    k->names[id] = (FastName){parent, off, (uint32_t)len, h, FN_BIGNUM, {0}};
    k->name_hash[slot] = id;
    return id;
}

FName fk_name_suffix(FastKernel *k, FName base, const char *s) {
    return fk_name_str(k, base, s, strlen(s));
}

FName fk_name_cstr(FastKernel *k, const char *dotted) {
    FName cur = FNAME_ANON;
    while (*dotted) {
        size_t n = strcspn(dotted, ".");
        cur = fk_name_str(k, cur, dotted, n);
        if (!cur) return 0;
        dotted += n;
        if (*dotted == '.') ++dotted;
    }
    return cur;
}

uint32_t fk_push_names(FastKernel *k, const FName *items, uint32_t count) {
    if (!count) return 0;
    ptrdiff_t alias_off = (k->fn_pool && items >= k->fn_pool && items < k->fn_pool + k->fn_pool_cap)
                        ? (items - k->fn_pool) : -1;
    if (!grow_buf(k, (void **)&k->fn_pool, &k->fn_pool_cap, k->fn_pool_len + count, sizeof(FName), 4096u))
        return 0;
    if (alias_off >= 0) items = k->fn_pool + alias_off;
    uint32_t off = k->fn_pool_len;
    memcpy(k->fn_pool + off, items, (size_t)count * sizeof(FName));
    k->fn_pool_len += count;
    return off;
}

/* =========================================================================
 * 5. Interned Universe Levels & Exact Antichain Guarded-Summand Algebra
 * ========================================================================= */

static bool level_hash_rehash(FastKernel *k) {
    uint32_t ncap = k->level_hash_cap ? k->level_hash_cap * 2u : 2048u;
    uint32_t *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "level hash");
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 1; i < k->levels_len; ++i) {
        uint32_t s = k->levels[i].hash & mask;
        while (nh[s]) s = (s + 1u) & mask;
        nh[s] = i;
    }
    free(k->level_hash);
    k->level_hash = nh;
    k->level_hash_cap = ncap;
    return true;
}

static FLevel intern_level(FastKernel *k, FLevelTag tag, uint32_t a, uint32_t b, uint8_t flags) {
    if (k->status) return 0;
    uint32_t h = hash2((uint32_t)tag, a, b);
    if ((size_t)k->levels_len * 2u >= k->level_hash_cap) {
        if (!level_hash_rehash(k)) return 0;
    }
    uint32_t mask = k->level_hash_cap - 1u;
    uint32_t slot = h & mask;
    while (k->level_hash[slot]) {
        FLevel id = k->level_hash[slot];
        const FastLevel *fl = &k->levels[id];
        if (fl->hash == h && fl->tag == (uint8_t)tag && fl->a == a && fl->b == b)
            return id;
        slot = (slot + 1u) & mask;
    }
    if (!grow_buf(k, (void **)&k->levels, &k->levels_cap, k->levels_len + 1u, sizeof(FastLevel), 1024u))
        return 0;
    FLevel id = k->levels_len++;
    k->levels[id] = (FastLevel){a, b, h, 0, 0, (uint8_t)tag, flags};
    k->level_hash[slot] = id;
    return id;
}

FLevel fk_lvl_zero(void) { return 0; }

FLevel fk_lvl_succ(FastKernel *k, FLevel a) {
    uint8_t fl = (uint8_t)((k->levels[a].flags & 1u) | 2u | 4u); /* is_pos = true! */
    return intern_level(k, FL_SUCC, a, 0, fl);
}

FLevel fk_lvl_max(FastKernel *k, FLevel a, FLevel b) {
    uint8_t fl = (uint8_t)((k->levels[a].flags | k->levels[b].flags) & 1u);
    return intern_level(k, FL_MAX, a, b, fl);
}

FLevel fk_lvl_imax(FastKernel *k, FLevel a, FLevel b) {
    uint8_t fl = (uint8_t)((k->levels[a].flags | k->levels[b].flags) & 1u);
    return intern_level(k, FL_IMAX, a, b, fl);
}

FLevel fk_lvl_param(FastKernel *k, FName name) {
    return intern_level(k, FL_PARAM, name, 0, 1u); /* has_param = 1 */
}

uint32_t fk_push_levels(FastKernel *k, const FLevel *items, uint32_t count) {
    if (!count) return 0;
    if (k->is_worker) {
        ptrdiff_t alias_off = (k->w_fl_pool && items >= k->w_fl_pool && items < k->w_fl_pool + k->w_fl_cap)
                            ? (items - k->w_fl_pool) : -1;
        if (!grow_buf_live(k, (void **)&k->w_fl_pool, &k->w_fl_cap, k->w_fl_len,
                           k->w_fl_len + count, sizeof(FLevel), 512u))
            return 0;
        if (alias_off >= 0) items = k->w_fl_pool + alias_off;
        uint32_t off = k->w_fl_len;
        memcpy(k->w_fl_pool + off, items, (size_t)count * sizeof(FLevel));
        k->w_fl_len += count;
        return FK_WORKER_BIT | off;
    }
    ptrdiff_t alias_off = (k->fl_pool && items >= k->fl_pool && items < k->fl_pool + k->fl_pool_cap)
                        ? (items - k->fl_pool) : -1;
    if (!grow_buf_live(k, (void **)&k->fl_pool, &k->fl_pool_cap, k->fl_pool_len,
                       k->fl_pool_len + count, sizeof(FLevel), 4096u))
        return 0;
    if (alias_off >= 0) items = k->fl_pool + alias_off;
    uint32_t off = k->fl_pool_len;
    memcpy(k->fl_pool + off, items, (size_t)count * sizeof(FLevel));
    k->fl_pool_len += count;
    return off;
}

/* Exact antichain guarded-summand normalization (1-to-1 match with lean_level.c!) */
static bool guard_subset(const FastKernel *k, uint32_t off_a, uint16_t len_a,
                         uint32_t off_b, uint16_t len_b) {
    if (!len_a) return true;
    if (len_a > len_b) return false;
    const FName *ga = k->guard_pool + off_a;
    const FName *gb = k->guard_pool + off_b;
    uint16_t j = 0;
    for (uint16_t i = 0; i < len_a; ++i) {
        FName v = ga[i];
        while (j < len_b && gb[j] < v) ++j;
        if (j >= len_b || gb[j++] != v) return false;
    }
    return true;
}

static bool summand_dominates(const FastKernel *k, FLSummand a, FLSummand b) {
    bool tall = (b.base == 0)
        ? ((uint64_t)a.offset + (a.base != 0 ? 1u : 0u) >= (uint64_t)b.offset)
        : (a.base == b.base && a.offset >= b.offset);
    return tall && guard_subset(k, a.guard_off, a.guard_len, b.guard_off, b.guard_len);
}

static bool join_guards(FastKernel *k, uint32_t off_a, uint16_t len_a,
                        uint32_t off_b, uint16_t len_b,
                        uint32_t *out_off, uint16_t *out_len) {
    if (!len_b) { *out_off = off_a; *out_len = len_a; return true; }
    if (!len_a) { *out_off = off_b; *out_len = len_b; return true; }
    uint32_t need = (uint32_t)len_a + (uint32_t)len_b;
    if (need > UINT16_MAX) return fk_fail(k, LEAN_RESOURCE, "universe guard");
    if (!grow_buf(k, (void **)&k->guard_pool, &k->guard_pool_cap, k->guard_pool_len + need, sizeof(FName), 1024u))
        return false;
    const FName *ga = k->guard_pool + off_a;
    const FName *gb = k->guard_pool + off_b;
    FName *dst = k->guard_pool + k->guard_pool_len;
    uint16_t i = 0, j = 0, num = 0;
    while (i < len_a || j < len_b) {
        FName l = i < len_a ? ga[i] : 0;
        FName r = j < len_b ? gb[j] : 0;
        if (!r || (l && l < r)) { dst[num++] = l; ++i; }
        else { dst[num++] = r; ++j; if (l == r) ++i; }
    }
    *out_off = k->guard_pool_len;
    *out_len = num;
    k->guard_pool_len += num;
    return true;
}

typedef struct {
    FLSummand *items;
    uint32_t   len, cap;
} FLMaxBuf;

static bool fl_include(FastKernel *k, FLMaxBuf *m, FLSummand s) {
    for (uint32_t i = 0; i < m->len;) {
        if (!fk_tick(k)) return false;
        if (summand_dominates(k, m->items[i], s)) return true;
        if (summand_dominates(k, s, m->items[i])) m->items[i] = m->items[--m->len];
        else ++i;
    }
    if (m->len == m->cap) {
        uint32_t ncap = m->cap ? m->cap * 2u : 8u;
        FLSummand *np = realloc(m->items, (size_t)ncap * sizeof(*np));
        if (!np) return fk_fail(k, LEAN_RESOURCE, "level normal form");
        m->items = np;
        m->cap = ncap;
    }
    m->items[m->len++] = s;
    return true;
}

static bool fl_normalize(FastKernel *k, FLevel u) {
    if (u == 0) return true;
    if (k->levels[u].nf_off) return true;
    if (!fk_tick(k)) return false;
    FastLevel fl = k->levels[u];
    FLMaxBuf buf = {0};
    bool ok = true;
    if (fl.tag == FL_PARAM) {
        if (!grow_buf(k, (void **)&k->guard_pool, &k->guard_pool_cap, k->guard_pool_len + 1u, sizeof(FName), 1024u))
            return false;
        uint32_t goff = k->guard_pool_len++;
        k->guard_pool[goff] = fl.a;
        ok = fl_include(k, &buf, (FLSummand){goff, 1, 0, fl.a, 0});
    } else if (fl.tag == FL_SUCC) {
        ok = fl_normalize(k, fl.a);
        if (ok) ok = fl_include(k, &buf, (FLSummand){0, 0, 0, 0, 1});
        if (ok) {
            uint32_t xoff = fl.a ? k->levels[fl.a].nf_off - 1u : 0;
            uint16_t xlen = fl.a ? k->levels[fl.a].nf_len : 0;
            for (uint16_t i = 0; ok && i < xlen; ++i) {
                FLSummand s = k->nf_pool[xoff + i];
                if (s.offset == UINT32_MAX) { ok = fk_fail(k, LEAN_RESOURCE, "level offset"); break; }
                s.offset += 1u;
                ok = fl_include(k, &buf, s);
            }
        }
    } else if (fl.tag == FL_MAX || fl.tag == FL_IMAX) {
        ok = fl_normalize(k, fl.b);
        if (ok) {
            uint32_t yoff = fl.b ? k->levels[fl.b].nf_off - 1u : 0;
            uint16_t ylen = fl.b ? k->levels[fl.b].nf_len : 0;
            if (fl.tag == FL_IMAX && ylen == 0) {
                /* imax _ 0 == 0 -> empty normal form! */
            } else {
                ok = fl_normalize(k, fl.a);
                if (ok) {
                    uint32_t xoff = fl.a ? k->levels[fl.a].nf_off - 1u : 0;
                    uint16_t xlen = fl.a ? k->levels[fl.a].nf_len : 0;
                    bool positive = (fl.tag == FL_MAX);
                    for (uint16_t i = 0; ok && i < ylen; ++i) {
                        FLSummand b = k->nf_pool[yoff + i];
                        if (b.guard_len == 0) positive = true;
                        ok = fl_include(k, &buf, b);
                    }
                    for (uint16_t i = 0; ok && i < xlen; ++i) {
                        FLSummand a = k->nf_pool[xoff + i];
                        if (positive) {
                            ok = fl_include(k, &buf, a);
                        } else {
                            for (uint16_t j = 0; ok && j < ylen; ++j) {
                                FLSummand b = k->nf_pool[yoff + j];
                                uint32_t goff; uint16_t glen;
                                ok = join_guards(k, a.guard_off, a.guard_len,
                                                 b.guard_off, b.guard_len, &goff, &glen);
                                if (ok) ok = fl_include(k, &buf, (FLSummand){goff, glen, 0, a.base, a.offset});
                            }
                        }
                    }
                }
            }
        }
    }
    if (ok) {
        if (buf.len > UINT16_MAX) ok = fk_fail(k, LEAN_RESOURCE, "level summands");
        else if (buf.len == 0) {
            k->levels[u].nf_off = 1u; /* empty slice sentinel */
            k->levels[u].nf_len = 0;
        } else if (grow_buf(k, (void **)&k->nf_pool, &k->nf_pool_cap, k->nf_pool_len + buf.len, sizeof(FLSummand), 1024u)) {
            uint32_t off = k->nf_pool_len;
            memcpy(k->nf_pool + off, buf.items, (size_t)buf.len * sizeof(FLSummand));
            k->nf_pool_len += buf.len;
            k->levels[u].nf_off = off + 1u;
            k->levels[u].nf_len = (uint16_t)buf.len;
        } else ok = false;
    }
    free(buf.items);
    return ok;
}

bool fk_lvl_le(FastKernel *k, FLevel a, FLevel b) {
    if (a == b || a == 0) return true;
    if (!fl_normalize(k, a) || !fl_normalize(k, b)) return false;
    uint32_t xoff = a ? k->levels[a].nf_off - 1u : 0;
    uint16_t xlen = a ? k->levels[a].nf_len : 0;
    uint32_t yoff = b ? k->levels[b].nf_off - 1u : 0;
    uint16_t ylen = b ? k->levels[b].nf_len : 0;
    for (uint16_t i = 0; i < xlen; ++i) {
        bool found = false;
        FLSummand xi = k->nf_pool[xoff + i];
        for (uint16_t j = 0; !found && j < ylen; ++j)
            found = summand_dominates(k, k->nf_pool[yoff + j], xi);
        if (!found) return false;
    }
    return true;
}

bool fk_lvl_eq(FastKernel *k, FLevel a, FLevel b) {
    return a == b || (fk_lvl_le(k, a, b) && fk_lvl_le(k, b, a));
}

bool fk_lvls_eq(FastKernel *k, const FLevel *a, const FLevel *b, uint32_t n) {
    for (uint32_t i = 0; i < n; ++i)
        if (a[i] != b[i] && !fk_lvl_eq(k, a[i], b[i])) return false;
    return true;
}

bool fk_lvl_is_pos(FastKernel *k, FLevel u) {
    if (u == 0) return false;
    uint8_t fl = k->levels[u].flags;
    if (fl & 4u) return (fl & 2u) != 0;
    if (k->levels[u].tag == FL_SUCC) { k->levels[u].flags |= 6u; return true; }
    if (!fl_normalize(k, u)) return false;
    uint32_t off = k->levels[u].nf_off - 1u;
    uint16_t len = k->levels[u].nf_len;
    bool pos = false;
    for (uint16_t i = 0; i < len; ++i)
        if (k->nf_pool[off + i].guard_len == 0) { pos = true; break; }
    k->levels[u].flags |= (uint8_t)(4u | (pos ? 2u : 0u));
    return pos;
}

bool fk_lvl_is_nonzero(FastKernel *k, FLevel u) {
    return fk_lvl_is_pos(k, u) || (!fk_lvl_eq(k, u, 0) && !k->status);
}

FLevel fk_lvl_rebuild_max(FastKernel *k, FLevelTag op, FLevel a, FLevel b) {
    if (a == b || a == 0) return b;
    if (op == FL_IMAX && !fk_lvl_is_pos(k, b)) {
        if (b == 0 || (k->levels[a].tag == FL_SUCC && k->levels[a].a == 0)) return b;
        return fk_lvl_imax(k, a, b);
    }
    if (b == 0) return a;
    if (k->levels[b].tag == FL_MAX && (k->levels[b].a == a || k->levels[b].b == a)) return b;
    if (k->levels[a].tag == FL_MAX && (k->levels[a].a == b || k->levels[a].b == b)) return a;
    FLevel x = a, y = b;
    while (k->levels[x].tag == FL_SUCC && k->levels[y].tag == FL_SUCC) {
        x = k->levels[x].a;
        y = k->levels[y].a;
    }
    if (k->levels[x].tag == FL_SUCC) {
        do x = k->levels[x].a; while (k->levels[x].tag == FL_SUCC);
        if (x == y) return a;
    } else if (k->levels[y].tag == FL_SUCC) {
        do y = k->levels[y].a; while (k->levels[y].tag == FL_SUCC);
        if (x == y) return b;
    }
    return fk_lvl_max(k, a, b);
}

FLevel fk_lvl_product(FastKernel *k, FLevel a, FLevel b) {
    if (a == b || b == 0 || a == 0) return b;
    if (k->levels[a].tag == FL_SUCC && k->levels[a].a == 0) return b;
    if (fk_lvl_le(k, a, b)) return b;
    if (!fk_lvl_is_pos(k, b)) return fk_lvl_imax(k, a, b);
    if (fk_lvl_le(k, b, a)) return a;
    return fk_lvl_max(k, a, b);
}

FLevel fk_lvl_subst(FastKernel *k, FLevel u, const FName *params, const FLevel *vals, uint32_t n) {
    if (!n || !(k->levels[u].flags & 1u)) return u;
    FastLevel fl = k->levels[u];
    switch ((FLevelTag)fl.tag) {
    case FL_ZERO: return 0;
    case FL_PARAM:
        if (n == 1u) return params[0] == fl.a ? vals[0] : u;
        if (n == 2u) return params[0] == fl.a ? vals[0] : (params[1] == fl.a ? vals[1] : u);
        for (uint32_t i = 0; i < n; ++i)
            if (params[i] == fl.a) return vals[i];
        return u;
    case FL_SUCC: {
        FLevel s = fk_lvl_subst(k, fl.a, params, vals, n);
        return s == fl.a ? u : fk_lvl_succ(k, s);
    }
    case FL_MAX:
    case FL_IMAX: {
        FLevel la = fk_lvl_subst(k, fl.a, params, vals, n);
        FLevel lb = fk_lvl_subst(k, fl.b, params, vals, n);
        if (la == fl.a && lb == fl.b) return u;
        if (!k->strat.emit_trace || k->lvl_rebuild)
            return fk_lvl_rebuild_max(k, (FLevelTag)fl.tag, la, lb);
        return fl.tag == FL_MAX ? fk_lvl_max(k, la, lb) : fk_lvl_imax(k, la, lb);
    }
    }
    return u;
}

bool fk_lvl_well_scoped(FastKernel *k, FLevel u) {
    if (!(k->levels[u].flags & 1u)) return true;
    if (k->cur_params_count == 0) return fk_fail(k, LEAN_REFUSE, "unbound universe parameter");
    if (u < k->lvl_scope_cap && k->lvl_scope_mark[u] == k->param_epoch) return true;
    FastLevel fl = k->levels[u];
    bool ok = false;
    switch ((FLevelTag)fl.tag) {
    case FL_ZERO: ok = true; break;
    case FL_PARAM:
        ok = fl.a < k->names_len && k->param_mark[fl.a] == k->param_epoch;
        if (!ok) fk_fail(k, LEAN_REFUSE, "unbound universe parameter");
        break;
    case FL_SUCC: ok = fk_lvl_well_scoped(k, fl.a); break;
    case FL_MAX:
    case FL_IMAX: ok = fk_lvl_well_scoped(k, fl.a) && fk_lvl_well_scoped(k, fl.b); break;
    }
    if (ok) {
        if (u >= k->lvl_scope_cap) {
            uint32_t old = k->lvl_scope_cap;
            if (grow_buf(k, (void **)&k->lvl_scope_mark, &k->lvl_scope_cap, u + 1u, sizeof(uint32_t), 1024u))
                memset(k->lvl_scope_mark + old, 0, (size_t)(k->lvl_scope_cap - old) * sizeof(uint32_t));
        }
        if (u < k->lvl_scope_cap) k->lvl_scope_mark[u] = k->param_epoch;
    }
    return ok;
}

/* =========================================================================
 * 6. Split 16-Byte FastExpr Allocation (Export / Ephemeral / Persistent)
 * ========================================================================= */

static inline __attribute__((always_inline)) uint32_t hash_slot2(uint32_t tag, uint32_t a, uint32_t b) {
    uint32_t h = (tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du);
    return h ^ (h >> 16);
}

static inline __attribute__((always_inline)) uint32_t fast_hash2(uint32_t tag, uint32_t a, uint32_t b) {
    return hash_slot2(tag, a, b);
}

static inline __attribute__((always_inline)) uint32_t fast_hash3(uint32_t tag, uint32_t a, uint32_t b, uint32_t c) {
    uint32_t h = (tag * 0x9e3779b1u) ^ (a * 0x85ebca77u) ^ (b * 0xc2b2ae3du) ^ (c * 0x27d4eb2fu);
    return h ^ (h >> 16);
}

#define FE_NO_HASH_MASK ((1u << FE_CONST) | (1u << FE_LET) | (1u << FE_PROJ))

static inline __attribute__((always_inline)) uint32_t leaf_struct_hash(const FastExpr *x) {
    if (__builtin_expect(((1u << x->tag) & FE_NO_HASH_MASK) == 0u, 1))
        return x->extra;
    if (x->tag == FE_CONST) return fast_hash3(FE_CONST, x->a, x->extra, x->extra == 1 ? x->b : 0u);
    if (x->tag == FE_PROJ)  return fast_hash2(FE_PROJ, x->a, x->b);
    return FE_LET;
}

static __attribute__((noinline)) uint32_t node_hash_slow(const FastKernel *k, const FastExpr *n) {
    if (n->tag == FE_CONST) {
        if (n->extra == 0) return fast_hash2(FE_CONST, n->a, 0u);
        if (n->extra == 1) return fast_hash3(FE_CONST, n->a, 1u, n->b);
        uint32_t h = fast_hash2(FE_CONST, n->a, n->extra);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, n, &ibuf, &uc);
        for (uint32_t i = 0; i < uc; ++i) h = fast_hash2(h, us[i], i);
        return h;
    }
    if (n->tag == FE_PROJ) {
        uint32_t h = fast_hash2(FE_PROJ, n->a, n->b);
        const FastExpr *o = fk_node(k, n->extra);
        uint32_t guard = 0;
        while (o->tag == FE_PROJ && ++guard < 16u) {
            h = fast_hash3(h, o->a, o->b, FE_PROJ);
            o = fk_node(k, o->extra);
        }
        return fast_hash2(h, leaf_struct_hash(o), guard);
    }
    const FastExpr *na = fk_node(k, n->a), *nb = fk_node(k, n->b), *nc = fk_node(k, n->extra);
    return fast_hash3(FE_LET ^ leaf_struct_hash(na), leaf_struct_hash(nb), leaf_struct_hash(nc),
                      (uint32_t)na->tag | ((uint32_t)nb->tag << 8) | ((uint32_t)nc->tag << 16));
}

static inline __attribute__((always_inline)) uint32_t node_hash_inline(const FastKernel *k, const FastExpr *n) {
    if (__builtin_expect(((1u << n->tag) & FE_NO_HASH_MASK) == 0u, 1))
        return n->extra;
    if (n->tag == FE_CONST && n->extra <= 1u)
        return n->extra == 0u ? fast_hash2(FE_CONST, n->a, 0u) : fast_hash3(FE_CONST, n->a, 1u, n->b);
    return node_hash_slow(k, n);
}

static inline __attribute__((always_inline)) uint32_t eph_binop_hash(uint32_t tag, FExpr a, FExpr b) {
    uint64_t ab = ((uint64_t)b << 32) | (uint64_t)a;
    if (tag != (uint32_t)FE_APP) ab ^= (uint64_t)tag * UINT64_C(0x9e3779b185ebca87);
    return (uint32_t)(((ab ^ (ab >> 33)) * UINT64_C(0xff51afd7ed558ccd)) >> 32);
}

#define WALK_MEMO_BITS 14u
static inline __attribute__((always_inline)) uint32_t walk_slot(uint32_t e, uint32_t meta) {
    uint32_t h = e * 0x9e3779b1u + (meta ? meta * 0x85ebca77u : 0u);
    return h >> (32u - WALK_MEMO_BITS);
}

/* 4-way cache-line-aligned stamped DAG memoization with 8-line probe window:
 * stays in a single 64-byte cache line in the common case while preventing
 * 1-way eviction blowups on deeply shared towers. */
static inline __attribute__((always_inline)) bool walk_memo_get(
        const FastKernel *k, uint32_t stamp, FExpr e, uint32_t meta, FExpr *out) {
    uint32_t mask = k->walk_memo_mask;
    uint32_t base = walk_slot(e, meta) & ~3u;
    for (uint32_t probe = 0; probe < 32u; probe += 4u) {
        const FastCache1 *line = &k->walk_memo[(base + probe) & mask];
        for (uint32_t i = 0; i < 4u; ++i) {
            if (line[i].stamp != stamp) return false;
            if (line[i].key == e && line[i].meta == meta) {
                *out = line[i].val;
                return true;
            }
        }
    }
    return false;
}

static inline __attribute__((always_inline)) void walk_memo_put(
        FastKernel *k, uint32_t stamp, FExpr e, uint32_t meta, FExpr val) {
    uint32_t mask = k->walk_memo_mask;
    uint32_t base = walk_slot(e, meta) & ~3u;
    for (uint32_t probe = 0; probe < 32u; probe += 4u) {
        FastCache1 *line = &k->walk_memo[(base + probe) & mask];
        for (uint32_t i = 0; i < 4u; ++i) {
            if (line[i].stamp != stamp || (line[i].key == e && line[i].meta == meta)) {
                line[i] = (FastCache1){e, val, stamp, meta};
                return;
            }
        }
    }
    k->walk_memo[base] = (FastCache1){e, val, stamp, meta};
}

static inline __attribute__((always_inline)) uint32_t eph_key_hash(const FastKernel *k, const FastExpr *n) {
    switch ((FExprTag)n->tag) {
    case FE_APP:
    case FE_LAM:
    case FE_PI:
        return eph_binop_hash((uint32_t)n->tag, n->a, n->b);
    case FE_BVAR:
    case FE_FVAR:
    case FE_SORT:
        return fast_hash2((uint32_t)n->tag, n->a, 0u);
    case FE_LET:
    case FE_PROJ:
        return fast_hash3((uint32_t)n->tag, n->a, n->b, n->extra);
    case FE_CONST:
        if (n->extra == 0) return fast_hash2(FE_CONST, n->a, 0u);
        if (n->extra == 1) return fast_hash3(FE_CONST, n->a, 1u, n->b);
        {
            uint32_t h = fast_hash2(FE_CONST, n->a, n->extra);
            FLevel ibuf; uint32_t uc = 0;
            const FLevel *us = fk_const_levels(k, n, &ibuf, &uc);
            for (uint32_t i = 0; i < uc; ++i) h = fast_hash2(h, us[i], i);
            return h;
        }
    default: /* FE_NAT, FE_STR, FE_BYTES */
        return n->extra;
    }
}

static inline __attribute__((always_inline)) uint32_t expr_hash_inline(const FastKernel *k, FExpr e) {
    return node_hash_inline(k, fk_node(k, e));
}

uint32_t fk_expr_hash(const FastKernel *k, FExpr e) {
    return expr_hash_inline(k, e);
}

static bool pers_hash_rehash(FastKernel *k) {
    uint32_t ncap = k->pers_hash_cap ? k->pers_hash_cap * 2u : 16384u;
    uint32_t *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "pers hash");
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 1; i < k->pers_len; ++i) {
        uint32_t h = fk_expr_hash(k, FEXPR_PERS_BIT | i);
        uint32_t s = h & mask;
        while (nh[s]) s = (s + 1u) & mask;
        nh[s] = i;
    }
    free(k->pers_hash);
    k->pers_hash = nh;
    k->pers_hash_cap = ncap;
    return true;
}

static inline __attribute__((always_inline)) bool fast_node_raw_eq(const FastKernel *k, const FastExpr *x, const FastExpr *y) {
    if (__builtin_expect(x->tag != FE_CONST && x->tag < FE_NAT, 1)) {
        return x->a == y->a && x->b == y->b && x->extra == y->extra &&
               x->lbb == y->lbb && x->tag == y->tag && ((x->flags ^ y->flags) & 0x0Fu) == 0;
    }
    if (x->tag != y->tag || ((x->flags ^ y->flags) & 0x0Fu) != 0) return false;
    if (x->tag == FE_CONST) {
        if (x->a != y->a || x->extra != y->extra) return false;
        if (x->extra == 0) return true;
        if (x->extra == 1) return x->b == y->b;
        FLevel ix, iy; uint32_t cx = 0, cy = 0;
        const FLevel *ux = fk_const_levels(k, x, &ix, &cx);
        const FLevel *uy = fk_const_levels(k, y, &iy, &cy);
        return !memcmp(ux, uy, (size_t)cx * sizeof(FLevel));
    }
    if (x->tag == FE_NAT) {
        if (x->flags & FE_F_SMALL_NAT) return x->a == y->a;
        return cetta_big_cmp(fk_big_ptr(k, x->a), fk_big_ptr(k, y->a)) == 0;
    }
    /* FE_STR / FE_BYTES */
    return x->b == y->b && !memcmp(fk_bytes_ptr(k, x->a), fk_bytes_ptr(k, y->a), x->b);
}

static bool eph_dedup_grow(FastKernel *k) {
    if (__builtin_expect(k->status != LEAN_ACCEPT, 0)) return false;
    size_t old_cap = (size_t)k->eph_dedup_mask + 1u;
    size_t ncap = old_cap ? old_cap * 2u : 16384u;
    while (ncap < (size_t)k->eph_len * 2u + 2u) ncap *= 2u;
    if (ncap > (size_t)FEXPR_IDX_MASK + 1u) return fk_fail(k, LEAN_RESOURCE, "eph hash");
    FastEphSlot *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "eph hash");
    advise_hugepage(nh, ncap * sizeof(*nh), k->strat.use_hugepages);
    uint32_t mask = (uint32_t)(ncap - 1u);
    uint32_t st_hi = k->eph_stamp_hi;
    for (uint32_t i = 1; i < k->eph_len; ++i) {
        uint32_t h = eph_key_hash(k, &k->eph_exprs[i]);
        uint32_t s = h & mask;
        while ((nh[s].stamp & 0xffffff00u) == st_hi) s = (s + 1u) & mask;
        nh[s] = (FastEphSlot){i, st_hi | (h >> 24)};
    }
    free(k->eph_dedup);
    k->eph_dedup = nh;
    k->eph_dedup_mask = mask;
    k->eph_dedup_limit = (uint32_t)(ncap >> 1);
    return true;
}

static inline __attribute__((always_inline)) FExpr alloc_eph_fast(FastKernel *k, FastExpr node) {
    if (__builtin_expect(k->eph_len >= k->eph_dedup_limit, 0)) {
        if (!eph_dedup_grow(k)) return 0;
    }
    uint32_t h = eph_key_hash(k, &node);
    uint32_t mask = k->eph_dedup_mask;
    uint32_t st_hi = k->eph_stamp_hi;
    uint32_t st_fp = st_hi | (h >> 24);
    FastEphSlot *ht = k->eph_dedup;
    uint32_t slot = h & mask;
    for (;;) {
        uint32_t s = ht[slot].stamp;
        if ((s - st_hi) >= 256u) break;
        if (s == st_fp) {
            uint32_t eid = ht[slot].id;
            if (fast_node_raw_eq(k, &k->eph_exprs[eid], &node)) {
                k->eph_exprs[eid].flags |= FE_F_DAG;
                return FEXPR_EPH_BIT | eid;
            }
        }
        slot = (slot + 1u) & mask;
    }
    if (__builtin_expect(k->eph_len >= k->eph_cap, 0)) {
        if (!grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
            return 0;
        k->slabs[2] = k->slabs[3] = k->eph_exprs;
    }
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    if ((k->eph_len < 1024u || (k->eph_len & 31u) == 0u) &&
        !grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
        return 0;
    k->slabs[2] = k->slabs[3] = k->eph_exprs;
#endif
    uint32_t id = k->eph_len++;
    k->eph_exprs[id] = node;
    ht[slot] = (FastEphSlot){id, st_fp};
    return FEXPR_EPH_BIT | id;
}

static inline uint16_t sat_u16(uint32_t v) { return v > 65535u ? 65535u : (uint16_t)v; }
static inline uint16_t max_u16(uint16_t a, uint16_t b) { return a > b ? a : b; }
static inline uint16_t dec_lbb(uint16_t x) { return x == 0 ? 0 : (x == 65535u ? 65535u : (uint16_t)(x - 1u)); }

/* Out-of-line L1I-resident ephemeral hash-consing for FE_APP / FE_LAM / FE_PI:
 * Uses 8-bit hash fingerprint packed into FastEphSlot.stamp to reject 99.6% of linear-probe
 * collisions without touching eph_exprs[], plus 64-bit packed (a, b) compare, without dirtying
 * children's cache lines on misses (FE_F_DAG is set on dedup hits and propagated from source). */
/* Specialized inline ephemeral hash-consing for FE_APP (90% of all ephemeral allocations!) */
static inline __attribute__((always_inline)) FExpr mk_eph_app(FastKernel *k, FExpr a, FExpr b) {
    if (__builtin_expect(k->eph_len >= k->eph_dedup_limit, 0)) {
        if (!eph_dedup_grow(k)) return 0;
    }
    uint64_t ab = ((uint64_t)b << 32) | (uint64_t)a;
    uint32_t h = (uint32_t)(((ab ^ (ab >> 33)) * UINT64_C(0xff51afd7ed558ccd)) >> 32);
    uint32_t mask = k->eph_dedup_mask;
    uint32_t st_hi = k->eph_stamp_hi;
    uint32_t st_fp = st_hi | (h >> 24);
    FastEphSlot *ht = k->eph_dedup;
    FastExpr *ep = k->eph_exprs;
    uint32_t slot = h & mask;
    for (;;) {
        uint32_t s = ht[slot].stamp;
        if ((s - st_hi) >= 256u) break;
        if (s == st_fp) {
            uint32_t eid = ht[slot].id;
            FastExpr *cand = &ep[eid];
            uint64_t cab;
            memcpy(&cab, &cand->a, sizeof(cab));
            if (cab == ab && cand->tag == (uint8_t)FE_APP) {
                cand->flags |= FE_F_DAG;
                return FEXPR_EPH_BIT | eid;
            }
        }
        slot = (slot + 1u) & mask;
    }
    const FastExpr *na = fk_node(k, a), *nb = fk_node(k, b);
    uint16_t lbb = max_u16(na->lbb, nb->lbb);
    uint8_t fl = (uint8_t)(((na->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR)) |
                           (na->flags & nb->flags & FE_F_CANON));
    uint32_t sh = fast_hash2((uint32_t)FE_APP, node_hash_inline(k, na), node_hash_inline(k, nb));
    if (__builtin_expect(k->eph_len >= k->eph_cap, 0)) {
        if (!grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
            return 0;
        k->slabs[2] = k->slabs[3] = k->eph_exprs;
        ep = k->eph_exprs;
    }
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    if ((k->eph_len < 1024u || (k->eph_len & 31u) == 0u) &&
        !grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
        return 0;
    k->slabs[2] = k->slabs[3] = k->eph_exprs;
    ep = k->eph_exprs;
#endif
    uint32_t id = k->eph_len++;
    ep[id] = (FastExpr){a, b, sh, lbb, (uint8_t)FE_APP, fl};
    ht[slot] = (FastEphSlot){id, st_fp};
    return FEXPR_EPH_BIT | id;
}

static inline __attribute__((always_inline)) FExpr mk_eph_binop(FastKernel *k, FExprTag tag, FExpr a, FExpr b) {
    if (__builtin_expect(k->eph_len >= k->eph_dedup_limit, 0)) {
        if (!eph_dedup_grow(k)) return 0;
    }
    uint64_t ab = ((uint64_t)b << 32) | (uint64_t)a;
    uint32_t h = eph_binop_hash((uint32_t)tag, a, b);
    uint32_t mask = k->eph_dedup_mask;
    uint32_t st_hi = k->eph_stamp_hi;
    uint32_t st_fp = st_hi | (h >> 24);
    FastEphSlot *ht = k->eph_dedup;
    FastExpr *ep = k->eph_exprs;
    uint32_t slot = h & mask;
    for (;;) {
        uint32_t s = ht[slot].stamp;
        if ((s - st_hi) >= 256u) break;
        if (s == st_fp) {
            uint32_t eid = ht[slot].id;
            FastExpr *cand = &ep[eid];
            uint64_t cab;
            memcpy(&cab, &cand->a, sizeof(cab));
            if (cab == ab && cand->tag == (uint8_t)tag) {
                cand->flags |= FE_F_DAG;
                return FEXPR_EPH_BIT | eid;
            }
        }
        slot = (slot + 1u) & mask;
    }
    const FastExpr *na = fk_node(k, a), *nb = fk_node(k, b);
    uint16_t lbb = (tag == FE_APP) ? max_u16(na->lbb, nb->lbb) : max_u16(na->lbb, dec_lbb(nb->lbb));
    uint8_t fl = (uint8_t)(((na->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR)) |
                           (na->flags & nb->flags & FE_F_CANON));
    uint32_t sh = fast_hash2((uint32_t)tag, node_hash_inline(k, na), node_hash_inline(k, nb));
    if (__builtin_expect(k->eph_len >= k->eph_cap, 0)) {
        if (!grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
            return 0;
        k->slabs[2] = k->slabs[3] = k->eph_exprs;
        ep = k->eph_exprs;
    }
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    if ((k->eph_len < 1024u || (k->eph_len & 31u) == 0u) &&
        !grow_buf_live(k, (void **)&k->eph_exprs, &k->eph_cap, k->eph_len, k->eph_len + 1u, sizeof(FastExpr), 65536u))
        return 0;
    k->slabs[2] = k->slabs[3] = k->eph_exprs;
    ep = k->eph_exprs;
#endif
    uint32_t id = k->eph_len++;
    ep[id] = (FastExpr){a, b, sh, lbb, (uint8_t)tag, fl};
    ht[slot] = (FastEphSlot){id, st_fp};
    return FEXPR_EPH_BIT | id;
}

static FExpr alloc_expr(FastKernel *k, FastExpr node, int slab) {
    if (__builtin_expect(k->status != LEAN_ACCEPT, 0)) return 0;
    if (slab == 1) return alloc_eph_fast(k, node);
    if (slab == 0) { /* export slab */
        if (__builtin_expect(k->exp_len >= k->exp_cap, 0)) {
            if (!grow_buf_live(k, (void **)&k->exp_exprs, &k->exp_cap, k->exp_len, k->exp_len + 1u, sizeof(FastExpr), 65536u))
                return 0;
            k->slabs[0] = k->exp_exprs;
        }
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
        if ((k->exp_len < 512u || (k->exp_len & 63u) == 0u) &&
            !grow_buf_live(k, (void **)&k->exp_exprs, &k->exp_cap, k->exp_len, k->exp_len + 1u, sizeof(FastExpr), 65536u))
            return 0;
        k->slabs[0] = k->exp_exprs;
#endif
        uint32_t id = k->exp_len++;
        k->exp_exprs[id] = node;
        return id;
    }
    /* slab == 2: persistent closed monomorphic interned pool */
    if (__builtin_expect((size_t)k->pers_len * 2u >= k->pers_hash_cap, 0)) {
        if (!pers_hash_rehash(k)) return 0;
    }
    uint32_t h = node_hash_inline(k, &node);
    uint32_t mask = k->pers_hash_cap - 1u;
    uint32_t slot = h & mask;
    while (k->pers_hash[slot]) {
        uint32_t id = k->pers_hash[slot];
        if (fast_node_raw_eq(k, &k->pers_exprs[id], &node)) {
            k->pers_exprs[id].flags |= FE_F_DAG;
            return FEXPR_PERS_BIT | id;
        }
        slot = (slot + 1u) & mask;
    }
    if (__builtin_expect(k->pers_len >= k->pers_cap, 0)) {
        if (!grow_buf_live(k, (void **)&k->pers_exprs, &k->pers_cap, k->pers_len, k->pers_len + 1u, sizeof(FastExpr), 16384u))
            return 0;
        k->slabs[1] = k->pers_exprs;
    }
#ifdef CETTA_MAM_STRESS_MOVING_SLABS
    if ((k->pers_len < 512u || (k->pers_len & 31u) == 0u) &&
        !grow_buf_live(k, (void **)&k->pers_exprs, &k->pers_cap, k->pers_len, k->pers_len + 1u, sizeof(FastExpr), 16384u))
        return 0;
    k->slabs[1] = k->pers_exprs;
#endif
    uint32_t id = k->pers_len++;
    k->pers_exprs[id] = node;
    k->pers_hash[slot] = id;
    ++k->stats.pers_alloc;
    return FEXPR_PERS_BIT | id;
}

FExpr fk_mk_bvar(FastKernel *k, uint32_t idx, int slab) {
    FastExpr n = {idx, 0, fast_hash2(FE_BVAR, idx, 0), sat_u16(idx + 1u), FE_BVAR, slab == 1 ? FE_F_CANON : 0};
    return slab == 1 ? alloc_eph_fast(k, n) : alloc_expr(k, n, slab);
}

FExpr fk_mk_fvar(FastKernel *k, uint32_t fvar_id) {
    if (__builtin_expect(fvar_id < k->next_fvar && k->lctx[fvar_id].fve != 0, 1))
        return k->lctx[fvar_id].fve;
    uint8_t fl = FE_F_HAS_FVAR | FE_F_CANON;
    if (fvar_id < k->next_fvar && k->lctx[fvar_id].val != 0) fl |= FE_F_LET_FVAR;
    FastExpr n = {fvar_id, 0, fast_hash2(FE_FVAR, fvar_id, 0), 0, FE_FVAR, fl};
    FExpr out = alloc_eph_fast(k, n); /* always ephemeral! */
    if (fvar_id < k->next_fvar && out) k->lctx[fvar_id].fve = out;
    return out;
}

FExpr fk_mk_sort(FastKernel *k, FLevel u, int slab) {
    uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | (slab == 1 ? FE_F_CANON : 0u));
    FastExpr n = {u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl};
    return slab == 1 ? alloc_eph_fast(k, n) : alloc_expr(k, n, slab);
}

FExpr fk_mk_const(FastKernel *k, FName name, const FLevel *us, uint32_t count, int slab) {
    uint8_t fl = (slab == 1) ? FE_F_CANON : 0u;
    for (uint32_t i = 0; i < count; ++i)
        if (k->levels[us[i]].flags & 1u) { fl |= FE_F_HAS_PARAM; break; }
    uint32_t b = 0;
    if (count == 1) b = us[0];
    else if (count > 1) {
        b = fk_push_levels(k, us, count);
        if (k->status) return 0;
    }
    FastExpr n = {name, b, count, 0, FE_CONST, fl};
    return slab == 1 ? alloc_eph_fast(k, n) : alloc_expr(k, n, slab);
}

static inline void mark_node_ref(FastKernel *k, FExpr e) {
    if (!e) return;
    FastExpr *nd = &k->slabs[e >> 30][e & FEXPR_IDX_MASK];
    if (nd->flags & FE_F_SEEN) nd->flags |= (FE_F_SHARED | FE_F_DAG);
    else nd->flags |= FE_F_SEEN;
}

void fk_mark_exp_ref(FastKernel *k, FExpr e) {
    mark_node_ref(k, e);
}

FExpr fk_mk_app(FastKernel *k, FExpr fn, FExpr arg, int slab) {
    if (__builtin_expect(slab == 1, 1)) return mk_eph_app(k, fn, arg);
    if (slab == 0) { mark_node_ref(k, fn); mark_node_ref(k, arg); }
    const FastExpr *nf = fk_node(k, fn), *na = fk_node(k, arg);
    uint16_t lbb = max_u16(nf->lbb, na->lbb);
    uint8_t fl = (uint8_t)((nf->flags | na->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
    uint32_t h = fast_hash2(FE_APP, node_hash_inline(k, nf), node_hash_inline(k, na));
    FastExpr n = {fn, arg, h, lbb, FE_APP, fl};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_lam(FastKernel *k, FExpr dom, FExpr body, int slab) {
    if (__builtin_expect(slab == 1, 1)) return mk_eph_binop(k, FE_LAM, dom, body);
    if (slab == 0) { mark_node_ref(k, dom); mark_node_ref(k, body); }
    const FastExpr *nd = fk_node(k, dom), *nb = fk_node(k, body);
    uint16_t lbb = max_u16(nd->lbb, dec_lbb(nb->lbb));
    uint8_t fl = (uint8_t)((nd->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
    uint32_t h = fast_hash2(FE_LAM, node_hash_inline(k, nd), node_hash_inline(k, nb));
    FastExpr n = {dom, body, h, lbb, FE_LAM, fl};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_pi(FastKernel *k, FExpr dom, FExpr body, int slab) {
    if (__builtin_expect(slab == 1, 1)) return mk_eph_binop(k, FE_PI, dom, body);
    if (slab == 0) { mark_node_ref(k, dom); mark_node_ref(k, body); }
    const FastExpr *nd = fk_node(k, dom), *nb = fk_node(k, body);
    uint16_t lbb = max_u16(nd->lbb, dec_lbb(nb->lbb));
    uint8_t fl = (uint8_t)((nd->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
    uint32_t h = fast_hash2(FE_PI, node_hash_inline(k, nd), node_hash_inline(k, nb));
    FastExpr n = {dom, body, h, lbb, FE_PI, fl};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_let(FastKernel *k, FExpr type, FExpr val, FExpr body, int slab) {
    if (__builtin_expect(slab == 0, 0)) { mark_node_ref(k, type); mark_node_ref(k, val); mark_node_ref(k, body); }
    const FastExpr *nt = fk_node(k, type), *nv = fk_node(k, val), *nb = fk_node(k, body);
    uint16_t lbb = max_u16(max_u16(nt->lbb, nv->lbb), dec_lbb(nb->lbb));
    uint8_t fl = (uint8_t)((nt->flags | nv->flags | nb->flags) & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
    if (slab == 1)
        fl |= (uint8_t)(nt->flags & nv->flags & nb->flags & FE_F_CANON);
    FastExpr n = {type, val, body, lbb, FE_LET, fl};
    return __builtin_expect(slab == 1, 1) ? alloc_eph_fast(k, n) : alloc_expr(k, n, slab);
}

FExpr fk_mk_proj(FastKernel *k, FName sname, uint32_t idx, FExpr obj, int slab) {
    if (__builtin_expect(slab == 0, 0)) mark_node_ref(k, obj);
    const FastExpr *no = fk_node(k, obj);
    uint8_t fl = (uint8_t)(no->flags & (FE_F_HAS_FVAR | FE_F_HAS_PARAM | FE_F_LET_FVAR));
    if (slab == 1) fl |= (uint8_t)(no->flags & FE_F_CANON);
    FastExpr n = {sname, idx, obj, no->lbb, FE_PROJ, fl};
    return __builtin_expect(slab == 1, 1) ? alloc_eph_fast(k, n) : alloc_expr(k, n, slab);
}

FExpr fk_mk_nat_u32(FastKernel *k, uint32_t v, int slab) {
    FastExpr n = {v, 0, hash2(FE_NAT, v, 1u), 0, FE_NAT, (uint8_t)(FE_F_SMALL_NAT | (slab == 1 ? FE_F_CANON : 0u))};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_nat_big(FastKernel *k, const CettaBigInteger *v, int slab) {
    int64_t iv;
    if (cetta_big_fits_i64(v, &iv) && iv >= 0 && iv <= UINT32_MAX)
        return fk_mk_nat_u32(k, (uint32_t)iv, slab);
    uint32_t idx;
    if (k->is_worker) {
        if (!grow_buf_live(k, (void **)&k->w_bigs, &k->w_bigs_cap, k->w_bigs_len,
                           k->w_bigs_len + 1u, sizeof(CettaBigInteger), 16u))
            return 0;
        idx = k->w_bigs_len++;
        cetta_big_init(&k->w_bigs[idx]);
        if (!cetta_big_abs(&k->w_bigs[idx], v)) return fk_fail(k, LEAN_RESOURCE, "bigint") ? 0 : 0;
        idx |= FK_WORKER_BIT;
    } else {
        if (!grow_buf_live(k, (void **)&k->bigs, &k->bigs_cap, k->bigs_len,
                           k->bigs_len + 1u, sizeof(CettaBigInteger), 64u))
            return 0;
        idx = k->bigs_len++;
        cetta_big_init(&k->bigs[idx]);
        if (!cetta_big_abs(&k->bigs[idx], v)) return fk_fail(k, LEAN_RESOURCE, "bigint") ? 0 : 0;
    }
    uint64_t bl = 0;
    if (!cetta_big_bit_length(v, &bl)) return fk_fail(k, LEAN_RESOURCE, "bigint") ? 0 : 0;
    uint64_t m = cetta_big_mod_u64(v, 0x7fffffffu);
    uint32_t h = hash2(FE_NAT, (uint32_t)bl, (uint32_t)m);
    FastExpr n = {idx, 0, h, 0, FE_NAT, slab == 1 ? FE_F_CANON : 0u};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_nat_str(FastKernel *k, const char *digits, size_t len, int slab) {
    /* Fast path for small <=9-digit decimals (99.99% of Nat literals!) */
    if (len > 0 && len <= 9) {
        uint32_t v = 0;
        for (size_t i = 0; i < len; ++i) v = v * 10u + (uint32_t)(digits[i] - '0');
        return fk_mk_nat_u32(k, v, slab);
    }
    char *tmp = malloc(len + 1u);
    if (!tmp) { fk_fail(k, LEAN_RESOURCE, "nat literal"); return 0; }
    memcpy(tmp, digits, len);
    tmp[len] = '\0';
    CettaBigInteger big;
    cetta_big_init(&big);
    bool ok = cetta_big_set_text(&big, tmp);
    free(tmp);
    FExpr out = ok ? fk_mk_nat_big(k, &big, slab) : 0;
    cetta_big_free(&big);
    return out;
}

FExpr fk_mk_str(FastKernel *k, const char *data, size_t len, int slab) {
    uint32_t off;
    if (!push_bytes(k, data, len, &off)) return 0;
    uint32_t h = hash2(FE_STR, (uint32_t)len, fnv1a_32(data, len));
    FastExpr n = {off, (uint32_t)len, h, 0, FE_STR, slab == 1 ? FE_F_CANON : 0u};
    return alloc_expr(k, n, slab);
}

FExpr fk_mk_bytes(FastKernel *k, const uint8_t *data, size_t len, int slab) {
    uint32_t off;
    if (!push_bytes(k, (const char *)data, len, &off)) return 0;
    uint32_t h = hash2(FE_BYTES, (uint32_t)len, fnv1a_32((const char *)data, len));
    FastExpr n = {off, (uint32_t)len, h, 0, FE_BYTES, slab == 1 ? FE_F_CANON : 0u};
    return alloc_expr(k, n, slab);
}

FExpr fk_apply_spine(FastKernel *k, FExpr fn, const FExpr *args, uint32_t n, int slab) {
    for (uint32_t i = 0; fn && i < n; ++i) fn = fk_mk_app(k, fn, args[i], slab);
    return fn;
}

bool fk_decode_nat(const FastKernel *k, FExpr e, CettaBigInteger *out) {
    const FastExpr *n = fk_node(k, e);
    if (n->tag == FE_CONST && n->extra == 0 && n->a == k->n_nat_zero)
        return cetta_big_set_i64(out, 0);
    if (n->tag != FE_NAT) return false;
    if (n->flags & FE_F_SMALL_NAT) return cetta_big_set_i64(out, (int64_t)n->a);
    return cetta_big_abs(out, fk_big_ptr(k, n->a));
}

/* Promote a closed monomorphic ephemeral expression to the persistent interned pool.
 * Export and already-persistent handles are returned directly in O(1)!
 * DAG-memoized in k->walk_memo so shared diamonds promote in O(V) not O(2^D). */
/* Zero-allocation bounded count of ephemeral nodes in `e` before promoting to pers_exprs:
 * Prevents giant >limit expressions from leaking orphaned nodes into pers_exprs! */
static bool count_eph_rec(FastKernel *k, FExpr e, uint32_t stamp, uint32_t *rem) {
    if (!e || !fexpr_is_eph(e)) return true;
    uint32_t slot = hash_slot2(0x5043u, e, 0u) & k->walk_memo_mask;
    if (k->walk_memo[slot].stamp == stamp && k->walk_memo[slot].key == e) return true;
    if (!*rem) return false;
    --(*rem);
    k->walk_memo[slot] = (FastCache1){e, 1u, stamp, 0};
    const FastExpr *n = fk_node(k, e);
    switch ((FExprTag)n->tag) {
    case FE_APP: case FE_LAM: case FE_PI:
        return count_eph_rec(k, n->a, stamp, rem) && count_eph_rec(k, n->b, stamp, rem);
    case FE_LET:
        return count_eph_rec(k, n->a, stamp, rem) && count_eph_rec(k, n->b, stamp, rem) &&
               count_eph_rec(k, n->extra, stamp, rem);
    case FE_PROJ:
        return count_eph_rec(k, n->extra, stamp, rem);
    default:
        return true;
    }
}

static FExpr promote_closed_rec(FastKernel *k, FExpr e, uint32_t stamp) {
    if (!e || !fexpr_is_eph(e)) return e;
    uint32_t slot = hash2(0x5052u, e, 0u) & k->walk_memo_mask;
    if (k->walk_memo[slot].stamp == stamp && k->walk_memo[slot].key == e)
        return k->walk_memo[slot].val;
    FastExpr n = *fk_node(k, e);
    n.flags &= (uint8_t)(0x0Fu | FE_F_SHARED | FE_F_DAG); /* preserve DAG sharing hints; strip SEEN/CANON */
    FExpr out = 0;
    switch ((FExprTag)n.tag) {
    case FE_BVAR: case FE_SORT: case FE_CONST: case FE_NAT: case FE_STR: case FE_BYTES:
        out = alloc_expr(k, n, 2);
        break;
    case FE_APP: {
        FExpr f = promote_closed_rec(k, n.a, stamp);
        FExpr a = f ? promote_closed_rec(k, n.b, stamp) : 0;
        out = (f && a) ? fk_mk_app(k, f, a, 2) : 0;
        if (out && fexpr_is_pers(out) && (n.flags & (FE_F_SHARED | FE_F_DAG)))
            k->pers_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(n.flags & (FE_F_SHARED | FE_F_DAG));
        break;
    }
    case FE_LAM: {
        FExpr d = promote_closed_rec(k, n.a, stamp);
        FExpr b = d ? promote_closed_rec(k, n.b, stamp) : 0;
        out = (d && b) ? fk_mk_lam(k, d, b, 2) : 0;
        if (out && fexpr_is_pers(out) && (n.flags & FE_F_DAG))
            k->pers_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        break;
    }
    case FE_PI: {
        FExpr d = promote_closed_rec(k, n.a, stamp);
        FExpr b = d ? promote_closed_rec(k, n.b, stamp) : 0;
        out = (d && b) ? fk_mk_pi(k, d, b, 2) : 0;
        if (out && fexpr_is_pers(out) && (n.flags & FE_F_DAG))
            k->pers_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        break;
    }
    case FE_LET: {
        FExpr t = promote_closed_rec(k, n.a, stamp);
        FExpr v = t ? promote_closed_rec(k, n.b, stamp) : 0;
        FExpr b = v ? promote_closed_rec(k, n.extra, stamp) : 0;
        out = (t && v && b) ? fk_mk_let(k, t, v, b, 2) : 0;
        break;
    }
    case FE_PROJ: {
        FExpr o = promote_closed_rec(k, n.extra, stamp);
        out = o ? fk_mk_proj(k, n.a, n.b, o, 2) : 0;
        break;
    }
    default: return 0;
    }
    if (out) k->walk_memo[slot] = (FastCache1){e, out, stamp, 0};
    return out;
}

static FExpr promote_bounded(FastKernel *k, FExpr e, uint32_t max_nodes) {
    uint32_t cstamp = ++k->walk_stamp;
    if (!cstamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); cstamp = ++k->walk_stamp; }
    uint32_t rem = max_nodes;
    if (!count_eph_rec(k, e, cstamp, &rem)) return 0;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    return promote_closed_rec(k, e, stamp);
}

FExpr fk_promote_closed(FastKernel *k, FExpr e) {
    if (!e || !fexpr_is_eph(e)) return e;
    if (k->is_worker) return 0;
    if (!fk_is_closed_mono(k, e)) return 0;
    return promote_bounded(k, e, 128u);
}

/* Promote any fvar-free expression (including open or universe-polymorphic results of pure
 * syntactic fk_inst_levels on peeled lambda bodies) into pers_exprs; pers_infer/whnf/defeq
 * still guard on fk_is_closed_mono (lbb==0 && !HAS_FVAR && !HAS_PARAM). */
FExpr fk_promote_closed_any(FastKernel *k, FExpr e) {
    if (!e || !fexpr_is_eph(e)) return e;
    if (k->is_worker) return 0;
    if (fk_node(k, e)->flags & FE_F_HAS_FVAR) return 0;
    return promote_bounded(k, e, 128u);
}

/* =========================================================================
 * 7. Structural Equality, Locally-Nameless Instantiate/Abstract & Levels
 * ========================================================================= */

static bool decl_canon_grow(FastKernel *k) {
    size_t old_cap = (size_t)k->decl_canon_mask + 1u;
    size_t ncap = old_cap ? old_cap * 2u : 16384u;
    FastCanonSlot *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "canon hash");
    uint32_t mask = (uint32_t)(ncap - 1u);
    uint32_t st = k->decl_stamp;
    for (size_t i = 0; i < old_cap; ++i) {
        if (k->decl_canon[i].stamp != st) continue;
        uint32_t s = fast_hash2(0x4341u, k->decl_canon[i].key, 0u) & mask;
        while (nh[s].stamp == st) s = (s + 1u) & mask;
        nh[s] = k->decl_canon[i];
    }
    free(k->decl_canon);
    k->decl_canon = nh;
    k->decl_canon_mask = mask;
    return true;
}

/* O(1)-amortized lossless canonicalization into eph_dedup:
 * Every node in a declaration is canonicalized AT MOST ONCE.
 * Two expressions are structurally equal iff fk_canon(a) == fk_canon(b). */
static FExpr fk_canon(FastKernel *k, FExpr e) {
    if (!e) return 0;
    const FastExpr *nd = fk_node(k, e);
    if (nd->flags & FE_F_CANON) return e;
    uint32_t st = k->decl_stamp;
    uint32_t mask = k->decl_canon_mask;
    uint32_t slot = fast_hash2(0x4341u, e, 0u) & mask;
    while (k->decl_canon[slot].stamp == st) {
        if (k->decl_canon[slot].key == e) return k->decl_canon[slot].val;
        slot = (slot + 1u) & mask;
    }
    FastExpr copy = *nd;
    uint8_t dag_fl = (uint8_t)(copy.flags & (FE_F_SHARED | FE_F_DAG));
    copy.flags &= 0x0Fu; /* strip slab-local SEEN/SHARED/CANON bits */
    FExpr out = 0;
    switch ((FExprTag)copy.tag) {
    case FE_BVAR:
    case FE_FVAR:
    case FE_SORT:
    case FE_CONST:
    case FE_NAT:
    case FE_STR:
    case FE_BYTES:
        out = fexpr_is_eph(e) ? e : alloc_eph_fast(k, copy);
        break;
    case FE_APP: {
        FExpr f = fk_canon(k, copy.a);
        FExpr a = f ? fk_canon(k, copy.b) : 0;
        if (!f || !a) return 0;
        out = mk_eph_app(k, f, a);
        break;
    }
    case FE_LAM:
    case FE_PI: {
        FExpr d = fk_canon(k, copy.a);
        FExpr b = d ? fk_canon(k, copy.b) : 0;
        if (!d || !b) return 0;
        out = mk_eph_binop(k, (FExprTag)copy.tag, d, b);
        break;
    }
    case FE_LET: {
        FExpr t = fk_canon(k, copy.a);
        FExpr v = t ? fk_canon(k, copy.b) : 0;
        FExpr b = v ? fk_canon(k, copy.extra) : 0;
        if (!t || !v || !b) return 0;
        copy.a = t; copy.b = v; copy.extra = b;
        out = alloc_eph_fast(k, copy);
        break;
    }
    case FE_PROJ: {
        FExpr o = fk_canon(k, copy.extra);
        if (!o) return 0;
        copy.extra = o;
        out = alloc_eph_fast(k, copy);
        break;
    }
    default:
        return e;
    }
    if (!out) return 0;
    k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(FE_F_CANON | dag_fl);
    if (__builtin_expect(k->decl_canon_used * 2u >= k->decl_canon_mask + 1u, 0)) {
        if (!decl_canon_grow(k)) return out;
    }
    mask = k->decl_canon_mask;
    slot = fast_hash2(0x4341u, e, 0u) & mask;
    while (k->decl_canon[slot].stamp == st) {
        if (k->decl_canon[slot].key == e) return k->decl_canon[slot].val;
        slot = (slot + 1u) & mask;
    }
    k->decl_canon[slot] = (FastCanonSlot){e, out, st};
    ++k->decl_canon_used;
    return out;
}

/* Zero-allocation bounded structural check before falling back to fk_canon:
 * returns +1 (equal), -1 (definitely unequal), 0 (budget exhausted -> run fk_canon).
 * Right-to-left on FE_APP rejects differing trailing arguments before walking large prefixes! */
static int expr_eq_small(const FastKernel *k, FExpr a, FExpr b, uint32_t *budget) {
    for (;;) {
        if (a == b) return 1;
        const FastExpr *na = fk_node(k, a), *nb = fk_node(k, b);
        if (na->tag != nb->tag || na->lbb != nb->lbb) return -1;
        if ((na->flags & nb->flags & FE_F_CANON) != 0) return -1;
        switch ((FExprTag)na->tag) {
        case FE_BVAR: case FE_FVAR: case FE_SORT:
            return na->a == nb->a ? 1 : -1;
        case FE_CONST: {
            if (na->a != nb->a || na->extra != nb->extra) return -1;
            if (na->extra == 0) return 1;
            if (na->extra == 1) return na->b == nb->b ? 1 : -1;
            FLevel ia, ib; uint32_t ca = 0, cb = 0;
            const FLevel *ua = fk_const_levels(k, na, &ia, &ca);
            const FLevel *ub = fk_const_levels(k, nb, &ib, &cb);
            return !memcmp(ua, ub, (size_t)ca * sizeof(FLevel)) ? 1 : -1;
        }
        case FE_NAT:
            if ((na->flags & FE_F_SMALL_NAT) && (nb->flags & FE_F_SMALL_NAT)) return na->a == nb->a ? 1 : -1;
            if ((na->flags & FE_F_SMALL_NAT) != (nb->flags & FE_F_SMALL_NAT)) return -1;
            return cetta_big_cmp(fk_big_ptr(k, na->a), fk_big_ptr(k, nb->a)) == 0 ? 1 : -1;
        case FE_STR: case FE_BYTES:
            return (na->b == nb->b && !memcmp(fk_bytes_ptr(k, na->a), fk_bytes_ptr(k, nb->a), na->b)) ? 1 : -1;
        default: break;
        }
        if (node_hash_inline(k, na) != node_hash_inline(k, nb)) return -1;
        if (!*budget) return 0;
        --(*budget);
        switch ((FExprTag)na->tag) {
        case FE_APP: {
            int rb = expr_eq_small(k, na->b, nb->b, budget);
            if (rb <= 0) return rb;
            a = na->a; b = nb->a;
            continue;
        }
        case FE_LAM: case FE_PI: {
            int rd = expr_eq_small(k, na->a, nb->a, budget);
            if (rd <= 0) return rd;
            a = na->b; b = nb->b;
            continue;
        }
        case FE_LET: {
            int rt = expr_eq_small(k, na->a, nb->a, budget);
            if (rt <= 0) return rt;
            int rv = expr_eq_small(k, na->b, nb->b, budget);
            if (rv <= 0) return rv;
            a = na->extra; b = nb->extra;
            continue;
        }
        case FE_PROJ:
            if (na->a != nb->a || na->b != nb->b) return -1;
            a = na->extra; b = nb->extra;
            continue;
        default:
            return -1;
        }
    }
}

static inline FExpr decl_canon_probe(const FastKernel *k, FExpr e) {
    if (fk_node(k, e)->flags & FE_F_CANON) return e;
    uint32_t st = k->decl_stamp;
    uint32_t mask = k->decl_canon_mask;
    uint32_t slot = fast_hash2(0x4341u, e, 0u) & mask;
    while (k->decl_canon[slot].stamp == st) {
        if (k->decl_canon[slot].key == e) return k->decl_canon[slot].val;
        slot = (slot + 1u) & mask;
    }
    return 0;
}

bool fk_expr_eq_slow(FastKernel *k, FExpr a, FExpr b) {
    const FastExpr *na = fk_node(k, a), *nb = fk_node(k, b);
    switch ((FExprTag)na->tag) {
    case FE_CONST: {
        if (na->a != nb->a || na->extra != nb->extra) return false;
        if (na->extra == 0) return true;
        if (na->extra == 1) return na->b == nb->b;
        FLevel ia, ib; uint32_t ca = 0, cb = 0;
        const FLevel *ua = fk_const_levels(k, na, &ia, &ca);
        const FLevel *ub = fk_const_levels(k, nb, &ib, &cb);
        return !memcmp(ua, ub, (size_t)ca * sizeof(FLevel));
    }
    case FE_NAT:
        if ((na->flags & FE_F_SMALL_NAT) && (nb->flags & FE_F_SMALL_NAT)) return na->a == nb->a;
        if ((na->flags & FE_F_SMALL_NAT) != (nb->flags & FE_F_SMALL_NAT)) return false;
        return cetta_big_cmp(fk_big_ptr(k, na->a), fk_big_ptr(k, nb->a)) == 0;
    case FE_STR:
    case FE_BYTES:
        return na->b == nb->b && !memcmp(fk_bytes_ptr(k, na->a), fk_bytes_ptr(k, nb->a), na->b);
    default:
        break;
    }
    if (na->tag > FE_PI && node_hash_inline(k, na) != node_hash_inline(k, nb)) return false;
    if (k->decl_canon_used) {
        FExpr ca = decl_canon_probe(k, a);
        if (ca) {
            FExpr cb = decl_canon_probe(k, b);
            if (cb) return ca == cb;
        }
    }
    uint32_t budget = 48u;
    int quick = 0;
    switch ((FExprTag)na->tag) {
    case FE_APP:
        quick = expr_eq_small(k, na->b, nb->b, &budget);
        if (quick > 0) quick = expr_eq_small(k, na->a, nb->a, &budget);
        break;
    case FE_LAM: case FE_PI:
        quick = expr_eq_small(k, na->a, nb->a, &budget);
        if (quick > 0) quick = expr_eq_small(k, na->b, nb->b, &budget);
        break;
    case FE_LET:
        quick = expr_eq_small(k, na->a, nb->a, &budget);
        if (quick > 0) quick = expr_eq_small(k, na->b, nb->b, &budget);
        if (quick > 0) quick = expr_eq_small(k, na->extra, nb->extra, &budget);
        break;
    case FE_PROJ:
        if (na->a != nb->a || na->b != nb->b) return false;
        quick = expr_eq_small(k, na->extra, nb->extra, &budget);
        break;
    default:
        return false;
    }
    if (quick != 0) return quick > 0;
    FExpr ca = fk_canon(k, a);
    FExpr cb = ca ? fk_canon(k, b) : 0;
    return ca != 0 && ca == cb;
}

/* Multi-argument locally-nameless instantiation:
 * Replaces BVAR(depth + i) with vals[n - 1 - i] (for i = 0..n-1),
 * and shifts BVAR(j) with j >= depth + n down by n.
 * Crucially:
 * - vals[] are locally-nameless (no loose bvars!), so ZERO lifting of vals!
 * - Any subterm with n->lbb <= depth is skipped in ONE instruction!
 * - Dedicated slab-0 path (inst_rec_exp) eliminates all slab dispatch on export trees!
 * - DAG-memoized in k->walk_memo ONLY on genuinely shared (FE_F_SHARED) nodes! */
typedef struct {
    FastKernel     *k;
    const FastExpr *exp;
    const FExpr    *vals;
    uint32_t        n;
    uint32_t        stamp;
} InstCtx;

static __attribute__((noinline)) FExpr inst_rec_exp_slow(InstCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr inst_rec_exp_d0_slow(InstCtx *c, FExpr e);
static __attribute__((noinline)) FExpr inst_rec_slow(InstCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr inst_rec_d0_slow(InstCtx *c, FExpr e);

static inline __attribute__((always_inline)) FExpr inst_rec_exp(InstCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = &c->exp[e];
    if (nd->lbb <= depth && nd->lbb < 65535u) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->n) return c->vals[c->n - 1u - (idx - depth)];
        return fk_mk_bvar(k, idx - c->n, 1);
    }
    return inst_rec_exp_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr inst_rec_exp_d0(InstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = &c->exp[e];
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->n) return c->vals[c->n - 1u - idx];
        return fk_mk_bvar(k, idx - c->n, 1);
    }
    return inst_rec_exp_d0_slow(c, e);
}

static __attribute__((noinline)) FExpr inst_rec_exp_d0_other(InstCtx *c, FExpr e, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr copy = c->exp[e];
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rec_exp_d0(c, copy.a);
        FExpr b = inst_rec_exp(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rec_exp_d0(c, copy.a);
        FExpr b = inst_rec_exp(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rec_exp_d0(c, copy.a);
        FExpr v = inst_rec_exp_d0(c, copy.b);
        FExpr b = inst_rec_exp(c, copy.extra, 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rec_exp_d0(c, copy.extra);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, 0u, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_exp_d0_slow(InstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = &c->exp[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    if (use_memo) {
        FExpr hit;
        if (walk_memo_get(k, c->stamp, e, 0u, &hit)) return hit;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rec_exp_d0_other(c, e, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rec_exp_d0(c, ca);
    FExpr a = inst_rec_exp_d0(c, cb);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, 0u, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_exp_other(InstCtx *c, FExpr e, uint32_t depth, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr copy = c->exp[e];
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rec_exp(c, copy.a, depth);
        FExpr b = inst_rec_exp(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rec_exp(c, copy.a, depth);
        FExpr b = inst_rec_exp(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rec_exp(c, copy.a, depth);
        FExpr v = inst_rec_exp(c, copy.b, depth);
        FExpr b = inst_rec_exp(c, copy.extra, depth + 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rec_exp(c, copy.extra, depth);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, depth, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_exp_slow(InstCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = &c->exp[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    if (use_memo) {
        FExpr hit;
        if (walk_memo_get(k, c->stamp, e, depth, &hit)) return hit;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rec_exp_other(c, e, depth, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rec_exp(c, ca, depth);
    FExpr a = inst_rec_exp(c, cb, depth);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, depth, out);
    return out;
}

static inline __attribute__((always_inline)) FExpr inst_rec(InstCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb <= depth && nd->lbb < 65535u) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->n) return c->vals[c->n - 1u - (idx - depth)];
        return fk_mk_bvar(k, idx - c->n, 1);
    }
    return inst_rec_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr inst_rec_d0(InstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->n) return c->vals[c->n - 1u - idx];
        return fk_mk_bvar(k, idx - c->n, 1);
    }
    return inst_rec_d0_slow(c, e);
}

static __attribute__((noinline)) FExpr inst_rec_d0_other(InstCtx *c, FExpr e, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr copy = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rec_d0(c, copy.a);
        FExpr b = inst_rec(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rec_d0(c, copy.a);
        FExpr b = inst_rec(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rec_d0(c, copy.a);
        FExpr v = inst_rec_d0(c, copy.b);
        FExpr b = inst_rec(c, copy.extra, 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rec_d0(c, copy.extra);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, 0u, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_d0_slow(InstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    if (use_memo) {
        FExpr hit;
        if (walk_memo_get(k, c->stamp, e, 0u, &hit)) return hit;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rec_d0_other(c, e, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rec_d0(c, ca);
    FExpr a = inst_rec_d0(c, cb);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, 0u, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_other(InstCtx *c, FExpr e, uint32_t depth, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr copy = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rec(c, copy.a, depth);
        FExpr b = inst_rec(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rec(c, copy.a, depth);
        FExpr b = inst_rec(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rec(c, copy.a, depth);
        FExpr v = inst_rec(c, copy.b, depth);
        FExpr b = inst_rec(c, copy.extra, depth + 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rec(c, copy.extra, depth);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, depth, out);
    return out;
}

static __attribute__((noinline)) FExpr inst_rec_slow(InstCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    if (use_memo) {
        FExpr hit;
        if (walk_memo_get(k, c->stamp, e, depth, &hit)) return hit;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rec_other(c, e, depth, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rec(c, ca, depth);
    FExpr a = inst_rec(c, cb, depth);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) walk_memo_put(k, c->stamp, e, depth, out);
    return out;
}

FExpr fk_inst_rev(FastKernel *k, FExpr e, const FExpr *vals, uint32_t n) {
    if (!e || !n) return e;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb == 0) { ++k->stats.inst_lbb_skips; return e; }
    if (nd->tag == FE_BVAR) return nd->a < n ? vals[n - 1u - nd->a] : fk_mk_bvar(k, nd->a - n, 1);
    ++k->stats.inst_calls;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    InstCtx c = {k, k->exp_exprs, vals, n, stamp};
    return fexpr_is_exp(e) ? inst_rec_exp_d0_slow(&c, e) : inst_rec_d0_slow(&c, e);
}

FExpr fk_inst1(FastKernel *k, FExpr e, FExpr val) {
    return fk_inst_rev(k, e, &val, 1u);
}

/* Lazy on-demand Krivine closure materialization (fuses BOTH delayed BVAR scope AND
 * delayed universe-level lscope in ONE pass; single shared walk_stamp keyed by
 * (lscope << 23 | scope << 16 | depth) so nested scopes NEVER clobber walk_memo!) */
typedef struct {
    FastKernel         *k;
    const FDelayedBind *env;
    const FDelayedLvl  *lenvs;
    FExpr              *mat_env;
    const uint8_t      *chain;
    const FName        *lparams;
    const FLevel       *lvals;
    uint32_t            m;
    uint32_t            ln;
    uint32_t            scope;
    uint32_t            lscope;
    uint32_t            stamp;
} MatCtx;

static __attribute__((noinline)) FExpr inst_const_lvl_multi(
        FastKernel *k, FExpr e, FName name, uint32_t fl_off, uint32_t cnt,
        const FName *params, const FLevel *lvals, uint32_t ln) {
    FLevel local[16];
    FLevel *dst = cnt <= 16 ? local : malloc((size_t)cnt * sizeof(FLevel));
    if (!dst) { fk_fail(k, LEAN_RESOURCE, "level subst"); return 0; }
    bool changed = false;
    const FLevel *src = (fl_off & FK_WORKER_BIT) ? &k->w_fl_pool[fl_off & ~FK_WORKER_BIT] : &k->fl_pool[fl_off];
    for (uint32_t i = 0; i < cnt; ++i) {
        FLevel u = src[i];
        dst[i] = fk_lvl_subst(k, u, params, lvals, ln);
        if (dst[i] != u) changed = true;
    }
    FExpr out = changed ? fk_mk_const(k, name, dst, cnt, 1) : e;
    if (dst != local) free(dst);
    return out;
}

static FExpr materialize_delayed_stamped(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                                         FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope,
                                         uint32_t stamp);

static __attribute__((noinline)) FExpr mat_walk_exp_slow(MatCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr mat_walk_exp_d0_slow(MatCtx *c, FExpr e);
static __attribute__((noinline)) FExpr mat_walk_slow(MatCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr mat_walk_d0_slow(MatCtx *c, FExpr e);

static inline __attribute__((always_inline)) FExpr mat_bvar_lookup(MatCtx *c, uint32_t off) {
    uint8_t s = c->chain[off];
    FExpr mv = c->mat_env[s];
    if (__builtin_expect(mv != 0, 1)) return mv;
    if (c->env[s].arg.scope == 0 && c->env[s].arg.lscope == 0) {
        c->mat_env[s] = c->env[s].arg.code;
        return c->mat_env[s];
    }
    mv = materialize_delayed_stamped(c->k, c->env, c->lenvs, c->mat_env,
                                     c->env[s].arg.code, c->env[s].arg.scope,
                                     c->env[s].arg.lscope, c->stamp);
    c->mat_env[s] = mv;
    return mv;
}

static inline __attribute__((always_inline)) FExpr mat_walk_exp(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = &k->exp_exprs[e];
    if (nd->lbb <= depth && nd->lbb < 65535u) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->m) return mat_bvar_lookup(c, idx - depth);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    return mat_walk_exp_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr mat_walk_exp_d0(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = &k->exp_exprs[e];
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->m) return mat_bvar_lookup(c, idx);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    return mat_walk_exp_d0_slow(c, e);
}

static __attribute__((noinline)) FExpr mat_walk_exp_d0_other(MatCtx *c, FExpr e, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = k->exp_exprs[e];
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk_exp_d0(c, n.a);
        FExpr b = d ? mat_walk_exp(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk_exp_d0(c, n.a);
        FExpr b = d ? mat_walk_exp(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk_exp_d0(c, n.a);
        FExpr v = t ? mat_walk_exp_d0(c, n.b) : 0;
        FExpr b = v ? mat_walk_exp(c, n.extra, 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk_exp_d0(c, n.extra);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_exp_d0_slow(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = &k->exp_exprs[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t meta = c->scope << 16;
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_exp_d0_other(c, e, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk_exp_d0(c, ca);
    FExpr a = f ? mat_walk_exp_d0(c, cb) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_exp_other(MatCtx *c, FExpr e, uint32_t depth, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = k->exp_exprs[e];
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk_exp(c, n.a, depth);
        FExpr b = d ? mat_walk_exp(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk_exp(c, n.a, depth);
        FExpr b = d ? mat_walk_exp(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk_exp(c, n.a, depth);
        FExpr v = t ? mat_walk_exp(c, n.b, depth) : 0;
        FExpr b = v ? mat_walk_exp(c, n.extra, depth + 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk_exp(c, n.extra, depth);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_exp_slow(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = &k->exp_exprs[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0 && depth < 65536u;
    uint32_t meta = (c->scope << 16) | (depth & 0xffffu);
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_exp_other(c, e, depth, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk_exp(c, ca, depth);
    FExpr a = f ? mat_walk_exp(c, cb, depth) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static inline __attribute__((always_inline)) FExpr mat_walk(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb <= depth && nd->lbb < 65535u) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->m) return mat_bvar_lookup(c, idx - depth);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    return mat_walk_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr mat_walk_d0(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb == 0) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->m) return mat_bvar_lookup(c, idx);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    return mat_walk_d0_slow(c, e);
}

/* Fast zero-level-overhead mat_walk when lscope == 0 (95% of materializations!) */
static __attribute__((noinline)) FExpr mat_walk_d0_other(MatCtx *c, FExpr e, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk_d0(c, n.a);
        FExpr b = d ? mat_walk(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk_d0(c, n.a);
        FExpr b = d ? mat_walk(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk_d0(c, n.a);
        FExpr v = t ? mat_walk_d0(c, n.b) : 0;
        FExpr b = v ? mat_walk(c, n.extra, 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk_d0(c, n.extra);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_d0_slow(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t meta = c->scope << 16;
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_d0_other(c, e, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk_d0(c, ca);
    FExpr a = f ? mat_walk_d0(c, cb) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_other(MatCtx *c, FExpr e, uint32_t depth, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk(c, n.a, depth);
        FExpr b = d ? mat_walk(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk(c, n.a, depth);
        FExpr b = d ? mat_walk(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk(c, n.a, depth);
        FExpr v = t ? mat_walk(c, n.b, depth) : 0;
        FExpr b = v ? mat_walk(c, n.extra, depth + 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk(c, n.extra, depth);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_slow(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0 && depth < 65536u;
    uint32_t meta = (c->scope << 16) | (depth & 0xffffu);
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_other(c, e, depth, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk(c, ca, depth);
    FExpr a = f ? mat_walk(c, cb, depth) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_lvl_slow(MatCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr mat_walk_lvl_d0_slow(MatCtx *c, FExpr e);

static inline __attribute__((always_inline)) FExpr mat_walk_lvl(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    FastExpr ndv = *fk_node(k, e);
    const FastExpr *nd = &ndv;
    bool no_bvar = (!c->m || (nd->lbb <= depth && nd->lbb < 65535u));
    bool no_lvl  = !(nd->flags & FE_F_HAS_PARAM);
    if (no_bvar && no_lvl) return e;
    if (no_lvl) return mat_walk(c, e, depth);
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->m) return mat_bvar_lookup(c, idx - depth);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    if (nd->tag == FE_SORT) {
        FLevel u = fk_lvl_subst(k, nd->a, c->lparams, c->lvals, c->ln);
        if (u == nd->a) return e;
        uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
        return alloc_eph_fast(k, (FastExpr){u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl});
    }
    if (nd->tag == FE_CONST) {
        if (nd->extra == 0u) return e;
        if (nd->extra == 1u) {
            FLevel u = fk_lvl_subst(k, nd->b, c->lparams, c->lvals, c->ln);
            if (u == nd->b) return e;
            uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
            return alloc_eph_fast(k, (FastExpr){nd->a, u, 1u, 0, FE_CONST, fl});
        }
        return inst_const_lvl_multi(k, e, nd->a, nd->b, nd->extra, c->lparams, c->lvals, c->ln);
    }
    return mat_walk_lvl_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr mat_walk_lvl_d0(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    FastExpr ndv = *fk_node(k, e);
    const FastExpr *nd = &ndv;
    bool no_bvar = (!c->m || nd->lbb == 0);
    bool no_lvl  = !(nd->flags & FE_F_HAS_PARAM);
    if (no_bvar && no_lvl) return e;
    if (no_lvl) return mat_walk_d0(c, e);
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->m) return mat_bvar_lookup(c, idx);
        return fk_mk_bvar(k, idx - c->m, 1);
    }
    if (nd->tag == FE_SORT) {
        FLevel u = fk_lvl_subst(k, nd->a, c->lparams, c->lvals, c->ln);
        if (u == nd->a) return e;
        uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
        return alloc_eph_fast(k, (FastExpr){u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl});
    }
    if (nd->tag == FE_CONST) {
        if (nd->extra == 0u) return e;
        if (nd->extra == 1u) {
            FLevel u = fk_lvl_subst(k, nd->b, c->lparams, c->lvals, c->ln);
            if (u == nd->b) return e;
            uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
            return alloc_eph_fast(k, (FastExpr){nd->a, u, 1u, 0, FE_CONST, fl});
        }
        return inst_const_lvl_multi(k, e, nd->a, nd->b, nd->extra, c->lparams, c->lvals, c->ln);
    }
    return mat_walk_lvl_d0_slow(c, e);
}

static __attribute__((noinline)) FExpr mat_walk_lvl_d0_other(MatCtx *c, FExpr e, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk_lvl_d0(c, n.a);
        FExpr b = d ? mat_walk_lvl(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk_lvl_d0(c, n.a);
        FExpr b = d ? mat_walk_lvl(c, n.b, 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk_lvl_d0(c, n.a);
        FExpr v = t ? mat_walk_lvl_d0(c, n.b) : 0;
        FExpr b = v ? mat_walk_lvl(c, n.extra, 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk_lvl_d0(c, n.extra);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_lvl_d0_slow(MatCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t meta = (c->lscope << 23) | (c->scope << 16);
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_lvl_d0_other(c, e, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk_lvl_d0(c, ca);
    FExpr a = f ? mat_walk_lvl_d0(c, cb) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_lvl_other(MatCtx *c, FExpr e, uint32_t depth, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->k;
    FastExpr n = *fk_node(k, e);
    FExpr out = e;
    switch ((FExprTag)n.tag) {
    case FE_LAM: {
        FExpr d = mat_walk_lvl(c, n.a, depth);
        FExpr b = d ? mat_walk_lvl(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = mat_walk_lvl(c, n.a, depth);
        FExpr b = d ? mat_walk_lvl(c, n.b, depth + 1u) : 0;
        if (!d || !b) return 0;
        if (d != n.a || b != n.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = mat_walk_lvl(c, n.a, depth);
        FExpr v = t ? mat_walk_lvl(c, n.b, depth) : 0;
        FExpr b = v ? mat_walk_lvl(c, n.extra, depth + 1u) : 0;
        if (!t || !v || !b) return 0;
        if (t != n.a || v != n.b || b != n.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = mat_walk_lvl(c, n.extra, depth);
        if (!o) return 0;
        if (o != n.extra) {
            out = fk_mk_proj(k, n.a, n.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr mat_walk_lvl_slow(MatCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0 && depth < 65536u;
    uint32_t meta = (c->lscope << 23) | (c->scope << 16) | (depth & 0xffffu);
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return mat_walk_lvl_other(c, e, depth, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = mat_walk_lvl(c, ca, depth);
    FExpr a = f ? mat_walk_lvl(c, cb, depth) : 0;
    if (!f || !a) return 0;
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo && out) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, meta};
    return out;
}

static FExpr materialize_delayed_stamped(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                                         FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope,
                                         uint32_t stamp) {
    if (!code || (!scope && !lscope)) return code;
    const FastExpr *nc = fk_node(k, code);
    uint16_t lbb = nc->lbb;
    if (lbb == 0) scope = 0;
    if (!(nc->flags & FE_F_HAS_PARAM)) lscope = 0;
    if (!scope && !lscope) return code;
    if (!scope && lscope) {
        const FDelayedLvl *lv = &lenvs[lscope - 1u];
        return fk_inst_levels(k, code, &k->fn_pool[lv->params_off], lv->v, lv->n);
    }
    uint32_t lim = (lbb < 65535u && lbb < FKM_SCOPE) ? (uint32_t)lbb : (uint32_t)FKM_SCOPE;
    uint8_t chain[FKM_SCOPE];
    uint32_t m = 0;
    for (uint32_t s = scope; s && m < lim; s = env[s - 1u].outer)
        chain[m++] = (uint8_t)(s - 1u);
    const FDelayedLvl *lv = lscope ? &lenvs[lscope - 1u] : NULL;
    MatCtx c = {k, env, lenvs, mat_env, chain,
                lv ? &k->fn_pool[lv->params_off] : NULL, lv ? lv->v : NULL,
                m, lv ? (uint32_t)lv->n : 0u, scope, lscope, stamp};
    if (lscope) return mat_walk_lvl_d0(&c, code);
    return fexpr_is_exp(code) ? mat_walk_exp_d0(&c, code) : mat_walk_d0(&c, code);
}

FExpr fk_materialize_delayed_stamped(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                                     FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope,
                                     uint32_t *stamp_io) {
    if (!code || (!scope && !lscope)) return code;
    const FastExpr *nc = fk_node(k, code);
    uint16_t lbb = nc->lbb;
    if (lbb == 0) scope = 0;
    if (!(nc->flags & FE_F_HAS_PARAM)) lscope = 0;
    if (!scope && !lscope) return code;
    if (!scope && lscope) {
        const FDelayedLvl *lv = &lenvs[lscope - 1u];
        return fk_inst_levels(k, code, &k->fn_pool[lv->params_off], lv->v, lv->n);
    }
    uint32_t stamp = *stamp_io;
    if (!stamp) {
        stamp = ++k->walk_stamp;
        if (!stamp) {
            memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1));
            stamp = ++k->walk_stamp;
        }
        *stamp_io = stamp;
    }
    return materialize_delayed_stamped(k, env, lenvs, mat_env, code, scope, lscope, stamp);
}

FExpr fk_materialize_delayed(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                             FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope) {
    uint32_t stamp = 0;
    return fk_materialize_delayed_stamped(k, env, lenvs, mat_env, code, scope, lscope, &stamp);
}

/* Zero-allocation sound structural equality between two locally-nameless templates
 * `a_tmpl[a_args]` and `b_tmpl[b_args]` where all entries of `a_args[]` and `b_args[]`
 * are closed (lbb == 0). All 6 args fit in registers + iterative tail-loop on spines! */
typedef struct {
    FastKernel  *k;
    const FExpr *aa;
    const FExpr *ba;
    uint32_t     an;
    uint32_t     bn;
    uint32_t     budget;
} EqTmplCtx;

#define EQ_SUBST_BIT 0x80000000u

static bool eq_tmpl_rec(EqTmplCtx *c, FExpr a, FExpr b, uint32_t da_s, uint32_t db_s, uint32_t shared_d) {
    FastKernel *k = c->k;
    for (;;) {
        uint32_t da = da_s & 0x7fffffffu, db = db_s & 0x7fffffffu;
        bool sa = (da_s & EQ_SUBST_BIT) != 0, sb = (db_s & EQ_SUBST_BIT) != 0;
        if (a == b && da == db && shared_d == da &&
            ((!sa && !sb) || (sa && sb && c->an == c->bn && c->aa == c->ba)))
            return true;
        FastExpr va = *fk_node(k, a);
        const FastExpr *na = &va;
        if (sa) {
            if (na->tag == FE_BVAR && na->a >= da && na->a < da + c->an) {
                a = c->aa[c->an - 1u - (na->a - da)];
                da_s = 0; da = 0; sa = false; shared_d = 0;
                va = *fk_node(k, a);
            } else if (na->lbb <= da && na->lbb < 65535u) {
                da_s = da; sa = false;
            }
        }
        FastExpr vb = *fk_node(k, b);
        const FastExpr *nb = &vb;
        if (sb) {
            if (nb->tag == FE_BVAR && nb->a >= db && nb->a < db + c->bn) {
                b = c->ba[c->bn - 1u - (nb->a - db)];
                db_s = 0; db = 0; sb = false; shared_d = 0;
                vb = *fk_node(k, b);
            } else if (nb->lbb <= db && nb->lbb < 65535u) {
                db_s = db; sb = false;
            }
        }
        if (!sa && !sb) {
            if ((na->lbb == 0 && nb->lbb == 0) || (da == db && shared_d == da))
                return fk_expr_eq(k, a, b);
        }
        if (a == b && da == db && shared_d == da &&
            ((!sa && !sb) || (sa && sb && c->an == c->bn && c->aa == c->ba)))
            return true;
        if (!c->budget) return false;
        --c->budget;
        if (na->tag != nb->tag) return false;
        switch ((FExprTag)na->tag) {
        case FE_BVAR:
            return na->a < da && nb->a < db && na->a == nb->a && na->a < shared_d;
        case FE_FVAR:
        case FE_SORT:
            return na->a == nb->a;
        case FE_CONST:
        case FE_NAT:
        case FE_STR:
        case FE_BYTES:
            return fk_expr_eq(k, a, b);
        case FE_APP:
            /* Check trailing argument FIRST (distinguishing term), tail-loop down left spine! */
            if (!eq_tmpl_rec(c, na->b, nb->b, da_s, db_s, shared_d)) return false;
            a = na->a; b = nb->a;
            continue;
        case FE_LAM:
        case FE_PI:
            if (!eq_tmpl_rec(c, na->a, nb->a, da_s, db_s, shared_d)) return false;
            a = na->b; b = nb->b; ++da_s; ++db_s; ++shared_d;
            continue;
        case FE_LET:
            if (!eq_tmpl_rec(c, na->a, nb->a, da_s, db_s, shared_d) ||
                !eq_tmpl_rec(c, na->b, nb->b, da_s, db_s, shared_d))
                return false;
            a = na->extra; b = nb->extra; ++da_s; ++db_s; ++shared_d;
            continue;
        case FE_PROJ:
            if (na->a != nb->a || na->b != nb->b) return false;
            a = na->extra; b = nb->extra;
            continue;
        default:
            return false;
        }
    }
}

static bool eq_tmpl_d0(EqTmplCtx *c, FExpr a, FExpr b, uint32_t sab) {
    FastKernel *k = c->k;
    for (;;) {
        if (a == b && (sab == 0u || (sab == 3u && c->an == c->bn && c->aa == c->ba)))
            return true;
        FastExpr va = *fk_node(k, a);
        const FastExpr *na = &va;
        if (sab & 1u) {
            if (na->lbb == 0u) {
                sab &= ~1u;
            } else if (na->tag == FE_BVAR && na->a < c->an) {
                a = c->aa[c->an - 1u - na->a];
                sab &= ~1u;
                va = *fk_node(k, a);
            }
        }
        FastExpr vb = *fk_node(k, b);
        const FastExpr *nb = &vb;
        if (sab & 2u) {
            if (nb->lbb == 0u) {
                sab &= ~2u;
            } else if (nb->tag == FE_BVAR && nb->a < c->bn) {
                b = c->ba[c->bn - 1u - nb->a];
                sab &= ~2u;
                vb = *fk_node(k, b);
            }
        }
        if (sab == 0u) return fk_expr_eq(k, a, b);
        if (a == b && sab == 3u && c->an == c->bn && c->aa == c->ba) return true;
        if (!c->budget) return false;
        --c->budget;
        if (na->tag != nb->tag) return false;
        switch ((FExprTag)na->tag) {
        case FE_BVAR:
            return false;
        case FE_FVAR:
        case FE_SORT:
            return na->a == nb->a;
        case FE_CONST:
        case FE_NAT:
        case FE_STR:
        case FE_BYTES:
            return fk_expr_eq(k, a, b);
        case FE_APP: {
            FExpr ra = na->b, rb = nb->b;
            uint32_t rsab = sab;
            if (ra != rb || (rsab != 0u && !(rsab == 3u && c->an == c->bn && c->aa == c->ba))) {
                const FastExpr *nra = fk_node(k, ra);
                if (rsab & 1u) {
                    if (nra->lbb == 0u) rsab &= ~1u;
                    else if (nra->tag == FE_BVAR && nra->a < c->an) {
                        ra = c->aa[c->an - 1u - nra->a];
                        rsab &= ~1u;
                        nra = fk_node(k, ra);
                    }
                }
                const FastExpr *nrb = fk_node(k, rb);
                if (rsab & 2u) {
                    if (nrb->lbb == 0u) rsab &= ~2u;
                    else if (nrb->tag == FE_BVAR && nrb->a < c->bn) {
                        rb = c->ba[c->bn - 1u - nrb->a];
                        rsab &= ~2u;
                        nrb = fk_node(k, rb);
                    }
                }
                if (rsab == 0u) {
                    if (!fk_expr_eq(k, ra, rb)) return false;
                } else if (!(ra == rb && rsab == 3u && c->an == c->bn && c->aa == c->ba)) {
                    if (nra->tag != nrb->tag || !eq_tmpl_d0(c, ra, rb, rsab)) return false;
                }
            }
            a = na->a; b = nb->a;
            continue;
        }
        case FE_LAM:
        case FE_PI:
            if (!eq_tmpl_d0(c, na->a, nb->a, sab)) return false;
            return eq_tmpl_rec(c, na->b, nb->b,
                               1u | ((sab & 1u) ? EQ_SUBST_BIT : 0u),
                               1u | ((sab & 2u) ? EQ_SUBST_BIT : 0u), 1u);
        case FE_LET:
            if (!eq_tmpl_d0(c, na->a, nb->a, sab) ||
                !eq_tmpl_d0(c, na->b, nb->b, sab))
                return false;
            return eq_tmpl_rec(c, na->extra, nb->extra,
                               1u | ((sab & 1u) ? EQ_SUBST_BIT : 0u),
                               1u | ((sab & 2u) ? EQ_SUBST_BIT : 0u), 1u);
        case FE_PROJ:
            if (na->a != nb->a || na->b != nb->b) return false;
            a = na->extra; b = nb->extra;
            continue;
        default:
            return false;
        }
    }
}

bool fk_eq_tmpl_tmpl(FastKernel *k, FExpr a_tmpl, const FExpr *a_args, uint32_t a_n,
                     FExpr b_tmpl, const FExpr *b_args, uint32_t b_n) {
    if (!a_tmpl || !b_tmpl) return false;
    if (a_n == 0 && b_n == 0) return fk_expr_eq(k, a_tmpl, b_tmpl);
    EqTmplCtx ctx = {k, a_args, b_args, a_n, b_n, 48u};
    return eq_tmpl_d0(&ctx, a_tmpl, b_tmpl, (a_n ? 1u : 0u) | (b_n ? 2u : 0u));
}

/* Fused single-pass locally-nameless BVAR + universe-level instantiation:
 * Eliminates the intermediate AST allocation of inst_levels() -> inst_rev() on polymorphic calls! */
typedef struct {
    InstCtx       bvar;
    const FName  *params;
    const FLevel *lvals;
    uint32_t      ln;
} InstRevLvlCtx;

static __attribute__((noinline)) FExpr inst_rev_lvl_exp_slow(InstRevLvlCtx *c, FExpr e, uint32_t depth);
static __attribute__((noinline)) FExpr inst_rev_lvl_exp_d0_slow(InstRevLvlCtx *c, FExpr e);

static inline __attribute__((always_inline)) FExpr inst_rev_lvl_exp(InstRevLvlCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->bvar.k;
    const FastExpr *nd = &c->bvar.exp[e];
    bool no_bvar = (nd->lbb <= depth && nd->lbb < 65535u);
    bool no_lvl  = !(nd->flags & FE_F_HAS_PARAM);
    if (no_bvar && no_lvl) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < depth) return e;
        if (idx < depth + c->bvar.n) return c->bvar.vals[c->bvar.n - 1u - (idx - depth)];
        return fk_mk_bvar(k, idx - c->bvar.n, 1);
    }
    if (no_lvl) return inst_rec_exp_slow(&c->bvar, e, depth);
    if (nd->tag == FE_SORT) {
        FLevel u = fk_lvl_subst(k, nd->a, c->params, c->lvals, c->ln);
        if (u == nd->a) return e;
        uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
        return alloc_eph_fast(k, (FastExpr){u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl});
    }
    if (nd->tag == FE_CONST) {
        if (nd->extra == 0u) return e;
        if (nd->extra == 1u) {
            FLevel u = fk_lvl_subst(k, nd->b, c->params, c->lvals, c->ln);
            if (u == nd->b) return e;
            uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
            return alloc_eph_fast(k, (FastExpr){nd->a, u, 1u, 0, FE_CONST, fl});
        }
        return inst_const_lvl_multi(k, e, nd->a, nd->b, nd->extra, c->params, c->lvals, c->ln);
    }
    return inst_rev_lvl_exp_slow(c, e, depth);
}

static inline __attribute__((always_inline)) FExpr inst_rev_lvl_exp_d0(InstRevLvlCtx *c, FExpr e) {
    FastKernel *k = c->bvar.k;
    const FastExpr *nd = &c->bvar.exp[e];
    bool no_bvar = (nd->lbb == 0);
    bool no_lvl  = !(nd->flags & FE_F_HAS_PARAM);
    if (no_bvar && no_lvl) return e;
    if (nd->tag == FE_BVAR) {
        uint32_t idx = nd->a;
        if (idx < c->bvar.n) return c->bvar.vals[c->bvar.n - 1u - idx];
        return fk_mk_bvar(k, idx - c->bvar.n, 1);
    }
    if (no_lvl) return inst_rec_exp_d0_slow(&c->bvar, e);
    if (nd->tag == FE_SORT) {
        FLevel u = fk_lvl_subst(k, nd->a, c->params, c->lvals, c->ln);
        if (u == nd->a) return e;
        uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
        return alloc_eph_fast(k, (FastExpr){u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl});
    }
    if (nd->tag == FE_CONST) {
        if (nd->extra == 0u) return e;
        if (nd->extra == 1u) {
            FLevel u = fk_lvl_subst(k, nd->b, c->params, c->lvals, c->ln);
            if (u == nd->b) return e;
            uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
            return alloc_eph_fast(k, (FastExpr){nd->a, u, 1u, 0, FE_CONST, fl});
        }
        return inst_const_lvl_multi(k, e, nd->a, nd->b, nd->extra, c->params, c->lvals, c->ln);
    }
    return inst_rev_lvl_exp_d0_slow(c, e);
}

static __attribute__((noinline)) FExpr inst_rev_lvl_exp_d0_other(InstRevLvlCtx *c, FExpr e, uint32_t slot, bool use_memo) {
    FastKernel *k = c->bvar.k;
    FastExpr copy = c->bvar.exp[e];
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rev_lvl_exp_d0(c, copy.a);
        FExpr b = inst_rev_lvl_exp(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rev_lvl_exp_d0(c, copy.a);
        FExpr b = inst_rev_lvl_exp(c, copy.b, 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rev_lvl_exp_d0(c, copy.a);
        FExpr v = inst_rev_lvl_exp_d0(c, copy.b);
        FExpr b = inst_rev_lvl_exp(c, copy.extra, 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rev_lvl_exp_d0(c, copy.extra);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->bvar.stamp, 0u};
    return out;
}

static __attribute__((noinline)) FExpr inst_rev_lvl_exp_d0_slow(InstRevLvlCtx *c, FExpr e) {
    FastKernel *k = c->bvar.k;
    const FastExpr *nd = &c->bvar.exp[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, 0u);
        if (k->walk_memo[slot].stamp == c->bvar.stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == 0u)
            return k->walk_memo[slot].val;
        if (nd->lbb == 0 && (nd->flags & FE_F_SHARED)) {
            FExpr hit = fk_inst_levels_probe(k, e, c->params, c->lvals, c->ln, NULL);
            if (hit) {
                k->walk_memo[slot] = (FastCache1){e, hit, c->bvar.stamp, 0u};
                return hit;
            }
        }
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rev_lvl_exp_d0_other(c, e, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rev_lvl_exp_d0(c, ca);
    FExpr a = inst_rev_lvl_exp_d0(c, cb);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->bvar.stamp, 0u};
    return out;
}

static __attribute__((noinline)) FExpr inst_rev_lvl_exp_other(InstRevLvlCtx *c, FExpr e, uint32_t depth, uint32_t meta, uint32_t slot, bool use_memo) {
    FastKernel *k = c->bvar.k;
    FastExpr copy = c->bvar.exp[e];
    FExpr out = e;
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_rev_lvl_exp(c, copy.a, depth);
        FExpr b = inst_rev_lvl_exp(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_rev_lvl_exp(c, copy.a, depth);
        FExpr b = inst_rev_lvl_exp(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_rev_lvl_exp(c, copy.a, depth);
        FExpr v = inst_rev_lvl_exp(c, copy.b, depth);
        FExpr b = inst_rev_lvl_exp(c, copy.extra, depth + 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_rev_lvl_exp(c, copy.extra, depth);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->bvar.stamp, meta};
    return out;
}

static __attribute__((noinline)) FExpr inst_rev_lvl_exp_slow(InstRevLvlCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->bvar.k;
    const FastExpr *nd = &c->bvar.exp[e];
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t meta = (nd->lbb == 0) ? 0u : depth;
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, meta);
        if (k->walk_memo[slot].stamp == c->bvar.stamp && k->walk_memo[slot].key == e && k->walk_memo[slot].meta == meta)
            return k->walk_memo[slot].val;
        if (nd->lbb == 0 && (nd->flags & FE_F_SHARED)) {
            FExpr hit = fk_inst_levels_probe(k, e, c->params, c->lvals, c->ln, NULL);
            if (hit) {
                k->walk_memo[slot] = (FastCache1){e, hit, c->bvar.stamp, 0u};
                return hit;
            }
        }
    }
    if (__builtin_expect(nd->tag != FE_APP, 0))
        return inst_rev_lvl_exp_other(c, e, depth, meta, slot, use_memo);
    FExpr ca = nd->a, cb = nd->b;
    uint8_t cfl = nd->flags;
    FExpr f = inst_rev_lvl_exp(c, ca, depth);
    FExpr a = inst_rev_lvl_exp(c, cb, depth);
    FExpr out = e;
    if (f != ca || a != cb) {
        out = mk_eph_app(k, f, a);
        if (out && (cfl & (FE_F_SHARED | FE_F_DAG)))
            k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(cfl & (FE_F_SHARED | FE_F_DAG));
    }
    if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->bvar.stamp, meta};
    return out;
}

FExpr fk_inst_rev_lvl(FastKernel *k, FExpr e, const FExpr *vals, uint32_t n,
                      const FLevelSubst *ls) {
    if (!e) return 0;
    const FastExpr *nd = fk_node(k, e);
    bool has_bvar = (n > 0 && nd->lbb > 0);
    bool has_lvl  = (ls && ls->n > 0 && (nd->flags & FE_F_HAS_PARAM) != 0);
    if (!has_bvar && !has_lvl) return e;
    if (!has_lvl) return fk_inst_rev(k, e, vals, n);
    if (!has_bvar) return fk_inst_levels(k, e, ls->p, ls->v, ls->n);
    if (!fexpr_is_exp(e)) {
        FExpr t = fk_inst_levels(k, e, ls->p, ls->v, ls->n);
        return t ? fk_inst_rev(k, t, vals, n) : 0;
    }
    ++k->stats.inst_calls;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    InstRevLvlCtx c = {{k, k->exp_exprs, vals, n, stamp}, ls->p, ls->v, ls->n};
    return inst_rev_lvl_exp_d0(&c, e);
}

/* Zero-allocation sound structural equality between two locally-nameless + universe-parameterized
 * templates `a_tmpl[a_args, ap->av]` and `b_tmpl[b_args, bp->bv]`.
 * 6-register signature + iterative tail-loop on spines (zero stack arg spilling!). */
typedef struct {
    FastKernel   *k;
    const FExpr  *aa, *ba;
    uint32_t      an, bn;
    const FName  *ap, *bp;
    const FLevel *av, *bv;
    uint32_t      aln, bln;
    uint32_t      budget;
} EqTmplLvlCtx;

#define EQ_LVL_BIT    0x40000000u
#define EQ_DEPTH_MASK 0x3fffffffu

static __attribute__((noinline)) bool eq_tmpl_lvl_handoff(
        EqTmplLvlCtx *c, FExpr a, FExpr b, uint32_t da_s, uint32_t db_s, uint32_t shared_d) {
    EqTmplCtx ctx = {c->k, c->aa, c->ba, c->an, c->bn, c->budget};
    bool r = (((da_s | db_s) & 0x7fffffffu) == 0u && shared_d == 0u)
           ? eq_tmpl_d0(&ctx, a, b, ((da_s & EQ_SUBST_BIT) ? 1u : 0u) | ((db_s & EQ_SUBST_BIT) ? 2u : 0u))
           : eq_tmpl_rec(&ctx, a, b, da_s, db_s, shared_d);
    c->budget = ctx.budget;
    return r;
}

static bool eq_tmpl_lvl_rec(EqTmplLvlCtx *c, FExpr a, FExpr b, uint32_t da_s, uint32_t db_s, uint32_t shared_d) {
    FastKernel *k = c->k;
    for (;;) {
        uint32_t da = da_s & EQ_DEPTH_MASK, db = db_s & EQ_DEPTH_MASK;
        bool sa = (da_s & EQ_SUBST_BIT) != 0, sb = (db_s & EQ_SUBST_BIT) != 0;
        bool la_on = (da_s & EQ_LVL_BIT) != 0, lb_on = (db_s & EQ_LVL_BIT) != 0;
        if (a == b && da == db && shared_d == da &&
            ((!sa && !sb) || (sa && sb && c->an == c->bn && c->aa == c->ba)) &&
            ((!la_on && !lb_on) || (la_on && lb_on && c->aln == c->bln && c->ap == c->bp && c->av == c->bv)))
            return true;
        FastExpr va = *fk_node(k, a);
        const FastExpr *na = &va;
        if (sa) {
            if (na->tag == FE_BVAR && na->a >= da && na->a < da + c->an) {
                a = c->aa[c->an - 1u - (na->a - da)];
                da_s = 0; da = 0; sa = false; la_on = false; shared_d = 0;
                va = *fk_node(k, a);
            } else if (na->lbb <= da && na->lbb < 65535u) {
                da_s &= ~EQ_SUBST_BIT; sa = false;
            }
        }
        if (la_on && !(na->flags & FE_F_HAS_PARAM)) { da_s &= ~EQ_LVL_BIT; la_on = false; }

        FastExpr vb = *fk_node(k, b);
        const FastExpr *nb = &vb;
        if (sb) {
            if (nb->tag == FE_BVAR && nb->a >= db && nb->a < db + c->bn) {
                b = c->ba[c->bn - 1u - (nb->a - db)];
                db_s = 0; db = 0; sb = false; lb_on = false; shared_d = 0;
                vb = *fk_node(k, b);
            } else if (nb->lbb <= db && nb->lbb < 65535u) {
                db_s &= ~EQ_SUBST_BIT; sb = false;
            }
        }
        if (lb_on && !(nb->flags & FE_F_HAS_PARAM)) { db_s &= ~EQ_LVL_BIT; lb_on = false; }

        if (!la_on && !lb_on) {
            if (!sa && !sb) {
                if ((na->lbb == 0 && nb->lbb == 0) || (da == db && shared_d == da))
                    return fk_expr_eq(k, a, b);
            }
            return eq_tmpl_lvl_handoff(c, a, b, da | (sa ? EQ_SUBST_BIT : 0u), db | (sb ? EQ_SUBST_BIT : 0u), shared_d);
        }
        if (!c->budget) return false;
        --c->budget;
        if (na->tag != nb->tag) return false;
        switch ((FExprTag)na->tag) {
        case FE_BVAR:
            return na->a < da && nb->a < db && na->a == nb->a && na->a < shared_d;
        case FE_FVAR:
            return na->a == nb->a;
        case FE_SORT: {
            FLevel lv_a = la_on ? fk_lvl_subst(k, na->a, c->ap, c->av, c->aln) : na->a;
            FLevel lv_b = lb_on ? fk_lvl_subst(k, nb->a, c->bp, c->bv, c->bln) : nb->a;
            return lv_a == lv_b;
        }
        case FE_CONST: {
            if (na->a != nb->a || na->extra != nb->extra) return false;
            if (na->extra == 0) return true;
            if (na->extra == 1u) {
                FLevel lv_a = la_on ? fk_lvl_subst(k, na->b, c->ap, c->av, c->aln) : na->b;
                FLevel lv_b = lb_on ? fk_lvl_subst(k, nb->b, c->bp, c->bv, c->bln) : nb->b;
                return lv_a == lv_b;
            }
            FLevel ia, ib; uint32_t ca = 0, cb = 0;
            const FLevel *ua = fk_const_levels(k, na, &ia, &ca);
            const FLevel *ub = fk_const_levels(k, nb, &ib, &cb);
            for (uint32_t i = 0; i < ca; ++i) {
                FLevel lv_a = la_on ? fk_lvl_subst(k, ua[i], c->ap, c->av, c->aln) : ua[i];
                FLevel lv_b = lb_on ? fk_lvl_subst(k, ub[i], c->bp, c->bv, c->bln) : ub[i];
                if (lv_a != lv_b) return false;
            }
            return true;
        }
        case FE_NAT:
        case FE_STR:
        case FE_BYTES:
            return fk_expr_eq(k, a, b);
        case FE_APP: {
            FExpr ra = na->b, rb = nb->b;
            if (!(ra == rb && da == db && shared_d == da &&
                  ((!sa && !sb) || (sa && sb && c->an == c->bn && c->aa == c->ba)) &&
                  ((!la_on && !lb_on) || (la_on && lb_on && c->aln == c->bln && c->ap == c->bp && c->av == c->bv)))) {
                if (!eq_tmpl_lvl_rec(c, ra, rb, da_s, db_s, shared_d)) return false;
            }
            a = na->a; b = nb->a;
            continue;
        }
        case FE_LAM:
        case FE_PI:
            if (!eq_tmpl_lvl_rec(c, na->a, nb->a, da_s, db_s, shared_d)) return false;
            a = na->b; b = nb->b; ++da_s; ++db_s; ++shared_d;
            continue;
        case FE_LET:
            if (!eq_tmpl_lvl_rec(c, na->a, nb->a, da_s, db_s, shared_d) ||
                !eq_tmpl_lvl_rec(c, na->b, nb->b, da_s, db_s, shared_d))
                return false;
            a = na->extra; b = nb->extra; ++da_s; ++db_s; ++shared_d;
            continue;
        case FE_PROJ:
            if (na->a != nb->a || na->b != nb->b) return false;
            a = na->extra; b = nb->extra;
            continue;
        default:
            return false;
        }
    }
}

bool fk_eq_tmpl_lvl(FastKernel *k,
                    FExpr a_tmpl, const FExpr *a_args, uint32_t a_n, const FLevelSubst *als,
                    FExpr b_tmpl, const FExpr *b_args, uint32_t b_n, const FLevelSubst *bls) {
    if (!a_tmpl || !b_tmpl) return false;
    uint32_t an_l = als ? als->n : 0u;
    uint32_t bn_l = bls ? bls->n : 0u;
    if (an_l == 0 && bn_l == 0)
        return fk_eq_tmpl_tmpl(k, a_tmpl, a_args, a_n, b_tmpl, b_args, b_n);
    EqTmplLvlCtx ctx = {k, a_args, b_args, a_n, b_n,
                        an_l ? als->p : NULL, bn_l ? bls->p : NULL,
                        an_l ? als->v : NULL, bn_l ? bls->v : NULL,
                        an_l, bn_l, 48u};
    uint32_t da_s = (a_n ? EQ_SUBST_BIT : 0u) | (an_l ? EQ_LVL_BIT : 0u);
    uint32_t db_s = (b_n ? EQ_SUBST_BIT : 0u) | (bn_l ? EQ_LVL_BIT : 0u);
    return eq_tmpl_lvl_rec(&ctx, a_tmpl, b_tmpl, da_s, db_s, 0u);
}

/* Multi-fvar abstraction: replaces fvars[i] (i=0..n-1) with BVAR(depth + (n - 1 - i)) */
typedef struct {
    FastKernel     *k;
    const uint32_t *fvars;
    uint32_t        n;
    uint32_t        stamp;
} AbsCtx;

static FExpr abs_rec(AbsCtx *c, FExpr e, uint32_t depth) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    if (!(nd->flags & FE_F_HAS_FVAR)) return e;
    if (nd->tag == FE_FVAR) {
        uint32_t fv = nd->a;
        for (uint32_t i = c->n; i > 0; --i) {
            if (c->fvars[i - 1u] == fv)
                return fk_mk_bvar(k, depth + (c->n - i), 1);
        }
        return e;
    }
    FExpr hit;
    if (walk_memo_get(k, c->stamp, e, depth, &hit)) {
        if (hit && fexpr_is_eph(hit))
            k->eph_exprs[hit & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        return hit;
    }
    FastExpr copy = *nd;
    uint8_t dag_fl = (uint8_t)(copy.flags & (FE_F_SHARED | FE_F_DAG));
    FExpr out = e;
    if (__builtin_expect(copy.tag == FE_APP, 1)) {
        FExpr f = abs_rec(c, copy.a, depth), a = abs_rec(c, copy.b, depth);
        if (f != copy.a || a != copy.b) {
            out = mk_eph_app(k, f, a);
            if (out && dag_fl) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= dag_fl;
        }
        walk_memo_put(k, c->stamp, e, depth, out);
        return out;
    }
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = abs_rec(c, copy.a, depth), b = abs_rec(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && dag_fl) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= dag_fl;
        }
        break;
    }
    case FE_PI: {
        FExpr d = abs_rec(c, copy.a, depth), b = abs_rec(c, copy.b, depth + 1u);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && dag_fl) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= dag_fl;
        }
        break;
    }
    case FE_LET: {
        FExpr t = abs_rec(c, copy.a, depth), v = abs_rec(c, copy.b, depth), b = abs_rec(c, copy.extra, depth + 1u);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && dag_fl) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= dag_fl;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = abs_rec(c, copy.extra, depth);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && dag_fl) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= dag_fl;
        }
        break;
    }
    default: break;
    }
    walk_memo_put(k, c->stamp, e, depth, out);
    return out;
}

FExpr fk_abstract(FastKernel *k, FExpr e, const uint32_t *fvars, uint32_t n) {
    if (!e || !n || !(fk_node(k, e)->flags & FE_F_HAS_FVAR)) return e;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    AbsCtx c = {k, fvars, n, stamp};
    return abs_rec(&c, e, 0);
}

/* DAG-memoized universe parameter substitution */
typedef struct {
    FastKernel   *k;
    const FName  *params;
    const FLevel *vals;
    uint32_t      n;
    uint32_t      stamp;
    bool          exp_only;
} LvlInstCtx;

static __attribute__((noinline)) FExpr inst_lvl_slow(LvlInstCtx *c, FExpr e);

static inline __attribute__((always_inline)) FExpr inst_lvl_rec(LvlInstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    FastExpr ndv = *fk_node(k, e);
    const FastExpr *nd = &ndv;
    if (!(nd->flags & FE_F_HAS_PARAM)) return e;
    if (nd->tag == FE_SORT) {
        FLevel u = fk_lvl_subst(k, nd->a, c->params, c->vals, c->n);
        if (u == nd->a) return e;
        uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
        return alloc_eph_fast(k, (FastExpr){u, 0, fast_hash2(FE_SORT, u, 0), 0, FE_SORT, fl});
    }
    if (nd->tag == FE_CONST) {
        if (nd->extra == 0u) return e;
        if (nd->extra == 1u) {
            FLevel u = fk_lvl_subst(k, nd->b, c->params, c->vals, c->n);
            if (u == nd->b) return e;
            uint8_t fl = (uint8_t)(((k->levels[u].flags & 1u) ? FE_F_HAS_PARAM : 0u) | FE_F_CANON);
            return alloc_eph_fast(k, (FastExpr){nd->a, u, 1u, 0, FE_CONST, fl});
        }
        return inst_const_lvl_multi(k, e, nd->a, nd->b, nd->extra, c->params, c->vals, c->n);
    }
    return inst_lvl_slow(c, e);
}

static __attribute__((noinline)) FExpr inst_lvl_slow(LvlInstCtx *c, FExpr e) {
    FastKernel *k = c->k;
    const FastExpr *nd = fk_node(k, e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    uint32_t slot = 0;
    if (use_memo) {
        slot = walk_slot(e, 0u);
        if (k->walk_memo[slot].stamp == c->stamp && k->walk_memo[slot].key == e)
            return k->walk_memo[slot].val;
    }
    FastExpr copy = *nd;
    FExpr out = e;
    if (__builtin_expect(copy.tag == FE_APP, 1)) {
        FExpr f = inst_lvl_rec(c, copy.a), a = inst_lvl_rec(c, copy.b);
        if (f != copy.a || a != copy.b) {
            out = mk_eph_app(k, f, a);
            if (out && (copy.flags & (FE_F_SHARED | FE_F_DAG)))
                k->eph_exprs[out & FEXPR_IDX_MASK].flags |= (uint8_t)(copy.flags & (FE_F_SHARED | FE_F_DAG));
        }
        if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, 0};
        return out;
    }
    switch ((FExprTag)copy.tag) {
    case FE_LAM: {
        FExpr d = inst_lvl_rec(c, copy.a), b = inst_lvl_rec(c, copy.b);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_LAM, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PI: {
        FExpr d = inst_lvl_rec(c, copy.a), b = inst_lvl_rec(c, copy.b);
        if (d != copy.a || b != copy.b) {
            out = mk_eph_binop(k, FE_PI, d, b);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_LET: {
        FExpr t = inst_lvl_rec(c, copy.a), v = inst_lvl_rec(c, copy.b), b = inst_lvl_rec(c, copy.extra);
        if (t != copy.a || v != copy.b || b != copy.extra) {
            out = fk_mk_let(k, t, v, b, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    case FE_PROJ: {
        FExpr o = inst_lvl_rec(c, copy.extra);
        if (o != copy.extra) {
            out = fk_mk_proj(k, copy.a, copy.b, o, 1);
            if (out && use_memo) k->eph_exprs[out & FEXPR_IDX_MASK].flags |= FE_F_DAG;
        }
        break;
    }
    default: break;
    }
    if (use_memo) k->walk_memo[slot] = (FastCache1){e, out, c->stamp, 0};
    return out;
}

static inline __attribute__((always_inline)) bool lvl_cache_match(
        const FastLvlCache *c, uint32_t stamp, uint32_t key_hash,
        FExpr e, uint32_t n, const FName *params_in, const FLevel *vals_in,
        const FName *ov_fn, const FLevel *ov_fl) {
    if (c->stamp != stamp || c->key_hash != key_hash || c->expr != e || c->count != n) return false;
    if (__builtin_expect(n <= FAST_LVL_INLINE, 1)) {
        for (uint32_t i = 0; i < n; ++i)
            if (c->p[i] != params_in[i] || c->v[i] != vals_in[i]) return false;
        return true;
    }
    const FName *cp = &ov_fn[c->p[0]];
    const FLevel *cv = &ov_fl[c->v[0]];
    for (uint32_t i = 0; i < n; ++i)
        if (cp[i] != params_in[i] || cv[i] != vals_in[i]) return false;
    return true;
}

static void lvl_cache_store(FastKernel *k, FastLvlCache *slot, uint32_t stamp, uint32_t key_hash,
                            FExpr e, FExpr out, uint32_t n, const FName *params, const FLevel *vals,
                            FName **ov_fn, uint32_t *ov_fn_len, uint32_t *ov_fn_cap,
                            FLevel **ov_fl, uint32_t *ov_fl_len, uint32_t *ov_fl_cap) {
    if (n <= FAST_LVL_INLINE) {
        slot->expr = e;
        slot->result = out;
        slot->stamp = stamp;
        slot->count = n;
        slot->key_hash = key_hash;
        for (uint32_t i = 0; i < n; ++i) { slot->p[i] = params[i]; slot->v[i] = vals[i]; }
    } else {
        if (!grow_buf(k, (void **)ov_fn, ov_fn_cap, *ov_fn_len + n, sizeof(FName), 256u)) return;
        if (!grow_buf(k, (void **)ov_fl, ov_fl_cap, *ov_fl_len + n, sizeof(FLevel), 256u)) return;
        uint32_t po = *ov_fn_len, vo = *ov_fl_len;
        memcpy(*ov_fn + po, params, (size_t)n * sizeof(FName));
        memcpy(*ov_fl + vo, vals,   (size_t)n * sizeof(FLevel));
        *ov_fn_len += n;
        *ov_fl_len += n;
        slot->expr = e;
        slot->result = out;
        slot->stamp = stamp;
        slot->count = n;
        slot->key_hash = key_hash;
        slot->p[0] = po;
        slot->v[0] = vo;
    }
}

FExpr fk_inst_levels_probe(FastKernel *k, FExpr e, const FName *params_in, const FLevel *vals_in, uint32_t n, bool *out_hot) {
    if (out_hot) *out_hot = false;
    if (!e || !n || !(fk_node(k, e)->flags & FE_F_HAS_PARAM)) return e;
    bool ident = true;
    uint32_t kh = fast_hash2(0x4C43u, e, n);
    for (uint32_t i = 0; i < n; ++i) {
        const FastLevel *lv = &k->levels[vals_in[i]];
        if (lv->tag != FL_PARAM || lv->a != params_in[i]) ident = false;
        kh = fast_hash2(kh, params_in[i], vals_in[i]);
    }
    if (ident) return e;
    if (k->lvl_rebuild) return 0;
    if (!fexpr_is_eph(e) && !(fk_node(k, e)->flags & FE_F_HAS_FVAR) && k->pers_inst_lvl != NULL) {
        uint32_t pslot = kh & k->pers_inst_lvl_mask;
        if (lvl_cache_match(&k->pers_inst_lvl[pslot], k->cache_epoch, kh, e, n, params_in, vals_in, k->pers_lvl_fn, k->pers_lvl_fl))
            return k->pers_inst_lvl[pslot].result;
        if (lvl_cache_match(&k->pers_inst_lvl[pslot ^ 1u], k->cache_epoch, kh, e, n, params_in, vals_in, k->pers_lvl_fn, k->pers_lvl_fl))
            return k->pers_inst_lvl[pslot ^ 1u].result;
    }
    if (k->decl_inst_lvl != NULL) {
        uint32_t dslot = kh & k->decl_inst_lvl_mask;
        if (lvl_cache_match(&k->decl_inst_lvl[dslot], k->decl_stamp, kh, e, n, params_in, vals_in, k->decl_lvl_fn, k->decl_lvl_fl))
            return k->decl_inst_lvl[dslot].result;
        if (lvl_cache_match(&k->decl_inst_lvl[dslot ^ 1u], k->decl_stamp, kh, e, n, params_in, vals_in, k->decl_lvl_fn, k->decl_lvl_fl))
            return k->decl_inst_lvl[dslot ^ 1u].result;
    }
    if (out_hot && k->lvl_seen && !k->is_worker) {
        uint32_t tag = kh & ~3u;
        uint32_t ss = kh & k->lvl_seen_mask;
        uint32_t prev = k->lvl_seen[ss];
        if (prev == (tag | 1u)) *out_hot = true;
        else if (prev != (tag | 2u)) k->lvl_seen[ss] = tag | 1u;
    }
    return 0;
}

FExpr fk_inst_levels(FastKernel *k, FExpr e, const FName *params_in, const FLevel *vals_in, uint32_t n) {
    if (!e || !n || !(fk_node(k, e)->flags & FE_F_HAS_PARAM)) return e;

    /* Identity substitution fast path (zero traversal, zero allocations!) */
    bool ident = true;
    uint32_t kh = fast_hash2(0x4C43u, e, n);
    for (uint32_t i = 0; i < n; ++i) {
        const FastLevel *lv = &k->levels[vals_in[i]];
        if (lv->tag != FL_PARAM || lv->a != params_in[i]) ident = false;
        kh = fast_hash2(kh, params_in[i], vals_in[i]);
    }
    if (ident) return e;

    /* Pure syntactic universe instantiation: cache BOTH monomorphic and polymorphic closed results
     * in 2-way persistent pers_inst_lvl across declarations (invalidated on rollback via cache_epoch++). */
    bool use_lvl_cache = !k->lvl_rebuild;
    bool pers_ok = use_lvl_cache && !fexpr_is_eph(e) && !(fk_node(k, e)->flags & FE_F_HAS_FVAR) && k->pers_inst_lvl != NULL;
    uint32_t pslot = 0;
    if (pers_ok) {
        pslot = kh & k->pers_inst_lvl_mask;
        if (lvl_cache_match(&k->pers_inst_lvl[pslot], k->cache_epoch, kh, e, n, params_in, vals_in, k->pers_lvl_fn, k->pers_lvl_fl))
            return k->pers_inst_lvl[pslot].result;
        if (lvl_cache_match(&k->pers_inst_lvl[pslot ^ 1u], k->cache_epoch, kh, e, n, params_in, vals_in, k->pers_lvl_fn, k->pers_lvl_fl))
            return k->pers_inst_lvl[pslot ^ 1u].result;
    }

    uint32_t dslot = 0;
    if (use_lvl_cache && k->decl_inst_lvl != NULL) {
        dslot = kh & k->decl_inst_lvl_mask;
        if (lvl_cache_match(&k->decl_inst_lvl[dslot], k->decl_stamp, kh, e, n, params_in, vals_in, k->decl_lvl_fn, k->decl_lvl_fl))
            return k->decl_inst_lvl[dslot].result;
        if (lvl_cache_match(&k->decl_inst_lvl[dslot ^ 1u], k->decl_stamp, kh, e, n, params_in, vals_in, k->decl_lvl_fn, k->decl_lvl_fl))
            return k->decl_inst_lvl[dslot ^ 1u].result;
    }

    /* Copy params/vals off fn_pool/fl_pool before inst_lvl_rec can realloc either pool! */
    FName  ploc[16], *params = n <= 16u ? ploc : malloc((size_t)n * sizeof(FName));
    FLevel vloc[16], *vals   = n <= 16u ? vloc : malloc((size_t)n * sizeof(FLevel));
    if (!params || !vals) {
        if (params != ploc) free(params);
        if (vals != vloc) free(vals);
        fk_fail(k, LEAN_RESOURCE, "inst levels copy");
        return 0;
    }
    memcpy(params, params_in, (size_t)n * sizeof(FName));
    memcpy(vals, vals_in, (size_t)n * sizeof(FLevel));
    uint32_t eph_before = k->eph_len;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    LvlInstCtx c = {k, params, vals, n, stamp, fexpr_is_exp(e)};
    FExpr out = inst_lvl_rec(&c, e);
    if (out && !k->status) {
        if (!k->is_worker) {
            uint32_t delta = k->eph_len - eph_before;
            uint32_t tag = kh & ~3u;
            uint32_t seen_slot = kh & k->lvl_seen_mask;
            uint32_t prev = k->lvl_seen ? k->lvl_seen[seen_slot] : 0u;
            bool blacklisted = (prev == (tag | 2u));
            bool hot = (!blacklisted && delta <= 256u && prev == (tag | 1u));
            if (k->lvl_seen && !blacklisted) k->lvl_seen[seen_slot] = tag | 1u;
            if (pers_ok && hot && k->pers_len < 12000000u && !(fk_node(k, out)->flags & FE_F_HAS_FVAR)) {
                FExpr pout = fk_promote_closed_any(k, out);
                if (pout && !fexpr_is_eph(pout)) {
                    out = pout;
                    if (k->pers_inst_lvl[pslot].stamp == k->cache_epoch &&
                        (k->pers_inst_lvl[pslot].expr != e || k->pers_inst_lvl[pslot].key_hash != kh))
                        k->pers_inst_lvl[pslot ^ 1u] = k->pers_inst_lvl[pslot];
                    lvl_cache_store(k, &k->pers_inst_lvl[pslot], k->cache_epoch, kh, e, pout, n, params, vals,
                                    &k->pers_lvl_fn, &k->pers_lvl_fn_len, &k->pers_lvl_fn_cap,
                                    &k->pers_lvl_fl, &k->pers_lvl_fl_len, &k->pers_lvl_fl_cap);
                } else if (k->lvl_seen) {
                    k->lvl_seen[seen_slot] = tag | 2u;
                }
            } else if (hot && delta > 256u && k->lvl_seen) {
                k->lvl_seen[seen_slot] = tag | 2u;
            }
        }
        if (use_lvl_cache && k->decl_inst_lvl != NULL) {
            if (k->decl_inst_lvl[dslot].stamp == k->decl_stamp &&
                (k->decl_inst_lvl[dslot].expr != e || k->decl_inst_lvl[dslot].key_hash != kh))
                k->decl_inst_lvl[dslot ^ 1u] = k->decl_inst_lvl[dslot];
            lvl_cache_store(k, &k->decl_inst_lvl[dslot], k->decl_stamp, kh, e, out, n, params, vals,
                            &k->decl_lvl_fn, &k->decl_lvl_fn_len, &k->decl_lvl_fn_cap,
                            &k->decl_lvl_fl, &k->decl_lvl_fl_len, &k->decl_lvl_fl_cap);
        }
    }
    if (params != ploc) free(params);
    if (vals != vloc) free(vals);
    return out;
}

/* Per-declaration universe parameter scoping check (re-validates reused expr IDs;
 * skips scope_memo on non-shared tree nodes, direct exp_exprs path for export slab!) */
static inline bool lvl_well_scoped_inline(FastKernel *k, FLevel u) {
    if (!(k->levels[u].flags & 1u)) return true;
    if (u < k->lvl_scope_cap && k->lvl_scope_mark[u] == k->param_epoch) return true;
    return fk_lvl_well_scoped(k, u);
}

static bool well_scoped_exp(FastKernel *k, FExpr e) {
    const FastExpr *exp = k->exp_exprs;
    for (;;) {
        const FastExpr *nd = &exp[e];
        if (!(nd->flags & FE_F_HAS_PARAM)) return true;
        bool use_memo = (nd->flags & FE_F_DAG) != 0;
        if (!use_memo) {
            if (__builtin_expect(nd->tag == FE_APP || nd->tag == FE_LAM || nd->tag == FE_PI, 1)) {
                const FastExpr *na = &exp[nd->a], *nb = &exp[nd->b];
                bool ha = (na->flags & FE_F_HAS_PARAM) != 0;
                bool hb = (nb->flags & FE_F_HAS_PARAM) != 0;
                if (ha && hb) {
                    if (nb->tag == FE_SORT) {
                        if (!lvl_well_scoped_inline(k, nb->a)) return false;
                    } else if (nb->tag == FE_CONST && nb->extra == 1u) {
                        if (!lvl_well_scoped_inline(k, nb->b)) return false;
                    } else if (!well_scoped_exp(k, nd->b)) {
                        return false;
                    }
                    e = nd->a;
                } else {
                    e = hb ? nd->b : nd->a;
                }
                continue;
            }
            switch ((FExprTag)nd->tag) {
            case FE_SORT:
                return lvl_well_scoped_inline(k, nd->a);
            case FE_CONST: {
                if (nd->extra == 0u) return true;
                if (nd->extra == 1u) return lvl_well_scoped_inline(k, nd->b);
                FLevel ibuf; uint32_t cnt = 0;
                const FLevel *us = fk_const_levels(k, nd, &ibuf, &cnt);
                for (uint32_t i = 0; i < cnt; ++i)
                    if (!lvl_well_scoped_inline(k, us[i])) return false;
                return true;
            }
            case FE_LET:
                if ((exp[nd->a].flags & FE_F_HAS_PARAM) && !well_scoped_exp(k, nd->a)) return false;
                if ((exp[nd->b].flags & FE_F_HAS_PARAM) && !well_scoped_exp(k, nd->b)) return false;
                e = nd->extra;
                continue;
            case FE_PROJ:
                e = nd->extra;
                continue;
            default:
                return true;
            }
        }
        uint32_t sslot = hash_slot2(0x5753u, e, 0u) & k->scope_memo_mask;
        if (k->scope_memo[sslot].stamp == k->param_epoch && k->scope_memo[sslot].key == e)
            return true;
        bool ok = true;
        switch ((FExprTag)nd->tag) {
        case FE_SORT:
            ok = lvl_well_scoped_inline(k, nd->a);
            break;
        case FE_CONST: {
            if (nd->extra == 0u) ok = true;
            else if (nd->extra == 1u) ok = lvl_well_scoped_inline(k, nd->b);
            else {
                FLevel ibuf; uint32_t cnt = 0;
                const FLevel *us = fk_const_levels(k, nd, &ibuf, &cnt);
                for (uint32_t i = 0; ok && i < cnt; ++i) ok = lvl_well_scoped_inline(k, us[i]);
            }
            break;
        }
        case FE_APP: case FE_LAM: case FE_PI:
            ok = (!(exp[nd->b].flags & FE_F_HAS_PARAM) || well_scoped_exp(k, nd->b)) &&
                 (!(exp[nd->a].flags & FE_F_HAS_PARAM) || well_scoped_exp(k, nd->a));
            break;
        case FE_LET:
            ok = (!(exp[nd->a].flags & FE_F_HAS_PARAM) || well_scoped_exp(k, nd->a)) &&
                 (!(exp[nd->b].flags & FE_F_HAS_PARAM) || well_scoped_exp(k, nd->b)) &&
                 (!(exp[nd->extra].flags & FE_F_HAS_PARAM) || well_scoped_exp(k, nd->extra));
            break;
        case FE_PROJ:
            ok = well_scoped_exp(k, nd->extra);
            break;
        default: break;
        }
        if (ok) k->scope_memo[sslot] = (FastCache1){e, 1u, k->param_epoch, 0u};
        return ok;
    }
}

static bool well_scoped_rec(FastKernel *k, FExpr e, uint32_t stamp) {
    const FastExpr *nd = fk_node(k, e);
    if (!(nd->flags & FE_F_HAS_PARAM)) return true;
    uint32_t sslot = 0;
    bool persistent_e = !fexpr_is_eph(e);
    bool use_memo = (nd->flags & FE_F_DAG) != 0;
    if (use_memo) {
        if (persistent_e) {
            sslot = hash_slot2(0x5753u, e, 0u) & k->scope_memo_mask;
            if (k->scope_memo[sslot].stamp == k->param_epoch && k->scope_memo[sslot].key == e)
                return true;
        } else {
            uint32_t slot = hash_slot2(0x5753u, e, 0u) & k->walk_memo_mask;
            if (k->walk_memo[slot].stamp == stamp && k->walk_memo[slot].key == e) return true;
        }
    }
    bool ok = true;
    switch ((FExprTag)nd->tag) {
    case FE_SORT:
        ok = fk_lvl_well_scoped(k, nd->a);
        break;
    case FE_CONST: {
        FLevel ibuf; uint32_t cnt = 0;
        const FLevel *us = fk_const_levels(k, nd, &ibuf, &cnt);
        for (uint32_t i = 0; ok && i < cnt; ++i) ok = fk_lvl_well_scoped(k, us[i]);
        break;
    }
    case FE_APP: case FE_LAM: case FE_PI:
        ok = well_scoped_rec(k, nd->a, stamp) && well_scoped_rec(k, nd->b, stamp);
        break;
    case FE_LET:
        ok = well_scoped_rec(k, nd->a, stamp) && well_scoped_rec(k, nd->b, stamp) &&
             well_scoped_rec(k, nd->extra, stamp);
        break;
    case FE_PROJ:
        ok = well_scoped_rec(k, nd->extra, stamp);
        break;
    default: break;
    }
    if (ok && use_memo) {
        if (persistent_e) k->scope_memo[sslot] = (FastCache1){e, 1u, k->param_epoch, 0u};
        else k->walk_memo[hash_slot2(0x5753u, e, 0u) & k->walk_memo_mask] = (FastCache1){e, 1u, stamp, 0u};
    }
    return ok;
}

bool fk_well_scoped(FastKernel *k, FExpr e) {
    if (!e) return false;
    if (!(fk_node(k, e)->flags & FE_F_HAS_PARAM)) return true;
    if (k->cur_params_count == 0) return fk_fail(k, LEAN_REFUSE, "unbound universe parameter");
    if (fexpr_is_exp(e)) return well_scoped_exp(k, e);
    uint32_t stamp = 0;
    if (fexpr_is_eph(e)) {
        stamp = ++k->walk_stamp;
        if (!stamp) { memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1)); stamp = ++k->walk_stamp; }
    }
    return well_scoped_rec(k, e, stamp);
}

/* Exact iterative, DAG-memoized uint32_t loose_bvar_bound for saturated nodes (lbb == 65535).
 * Fast path: O(1) when nd->lbb < 65535u. Never touches k->walk_memo; handles arbitrary depth
 * (>= 65536 nested lets/lambdas) with zero C-stack overflow and O(|DAG|) worst-case time. */
typedef struct { FExpr e; uint8_t state; } LbbFrame;
typedef struct { FExpr key; uint32_t val; } LbbSlot;

static bool lbb_map_put(LbbSlot **tab_p, uint32_t *mask_p, uint32_t *used_p, FExpr key, uint32_t val) {
    if ((*used_p + 1u) * 2u > *mask_p + 1u) {
        uint32_t ncap = (*mask_p + 1u) * 2u;
        LbbSlot *nt = calloc(ncap, sizeof(*nt));
        if (!nt) return false;
        uint32_t nmask = ncap - 1u;
        for (uint32_t i = 0; i <= *mask_p; ++i) {
            if ((*tab_p)[i].key) {
                uint32_t s = fast_hash2(0x4C42u, (*tab_p)[i].key, 0u) & nmask;
                while (nt[s].key) s = (s + 1u) & nmask;
                nt[s] = (*tab_p)[i];
            }
        }
        free(*tab_p);
        *tab_p = nt;
        *mask_p = nmask;
    }
    uint32_t mask = *mask_p;
    uint32_t s = fast_hash2(0x4C42u, key, 0u) & mask;
    while ((*tab_p)[s].key && (*tab_p)[s].key != key) s = (s + 1u) & mask;
    if (!(*tab_p)[s].key) ++(*used_p);
    (*tab_p)[s] = (LbbSlot){key, val};
    return true;
}

static bool lbb_map_get(const LbbSlot *tab, uint32_t mask, FExpr key, uint32_t *out) {
    uint32_t s = fast_hash2(0x4C42u, key, 0u) & mask;
    while (tab[s].key) {
        if (tab[s].key == key) { *out = tab[s].val; return true; }
        s = (s + 1u) & mask;
    }
    return false;
}

uint32_t fk_exact_lbb(FastKernel *k, FExpr root) {
    if (!root) return 0u;
    const FastExpr *rnd = fk_node(k, root);
    if (__builtin_expect(rnd->lbb < 65535u, 1)) return rnd->lbb;

    uint32_t mcap = 1024u, mmask = mcap - 1u, mused = 0u;
    LbbSlot *map = calloc(mcap, sizeof(*map));
    uint32_t scap = 1024u, sp = 0u;
    LbbFrame *stk = malloc((size_t)scap * sizeof(*stk));
    if (!map || !stk) {
        free(map); free(stk);
        fk_fail(k, LEAN_RESOURCE, "exact lbb");
        return UINT32_MAX;
    }
    stk[sp++] = (LbbFrame){root, 0u};

    while (sp > 0u) {
        LbbFrame fr = stk[--sp];
        const FastExpr *nd = fk_node(k, fr.e);
        if (nd->lbb < 65535u) continue;
        uint32_t cached = 0u;
        if (fr.state == 0u && lbb_map_get(map, mmask, fr.e, &cached)) continue;

        if (fr.state == 0u) {
            FExpr ch[3];
            uint32_t nc = 0u;
            switch ((FExprTag)nd->tag) {
            case FE_BVAR: {
                uint32_t v = (nd->a == UINT32_MAX) ? UINT32_MAX : (nd->a + 1u);
                if (!lbb_map_put(&map, &mmask, &mused, fr.e, v)) { fk_fail(k, LEAN_RESOURCE, "exact lbb"); goto fail; }
                continue;
            }
            case FE_APP: case FE_LAM: case FE_PI:
                ch[0] = nd->a; ch[1] = nd->b; nc = 2u; break;
            case FE_LET:
                ch[0] = nd->a; ch[1] = nd->b; ch[2] = nd->extra; nc = 3u; break;
            case FE_PROJ:
                ch[0] = nd->extra; nc = 1u; break;
            default:
                if (!lbb_map_put(&map, &mmask, &mused, fr.e, 0u)) { fk_fail(k, LEAN_RESOURCE, "exact lbb"); goto fail; }
                continue;
            }
            if (sp + 4u > scap) {
                uint32_t ncap = scap * 2u;
                LbbFrame *ns = realloc(stk, (size_t)ncap * sizeof(*ns));
                if (!ns) { fk_fail(k, LEAN_RESOURCE, "exact lbb stack"); goto fail; }
                stk = ns; scap = ncap;
            }
            stk[sp++] = (LbbFrame){fr.e, 1u};
            for (uint32_t i = 0; i < nc; ++i) {
                if (fk_node(k, ch[i])->lbb == 65535u && !lbb_map_get(map, mmask, ch[i], &cached))
                    stk[sp++] = (LbbFrame){ch[i], 0u};
            }
        } else {
            uint32_t v0 = 0u, v1 = 0u, v2 = 0u, res = 0u;
            switch ((FExprTag)nd->tag) {
            case FE_APP:
                v0 = fk_node(k, nd->a)->lbb;
                if (v0 == 65535u) lbb_map_get(map, mmask, nd->a, &v0);
                v1 = fk_node(k, nd->b)->lbb;
                if (v1 == 65535u) lbb_map_get(map, mmask, nd->b, &v1);
                res = v0 > v1 ? v0 : v1;
                break;
            case FE_LAM: case FE_PI:
                v0 = fk_node(k, nd->a)->lbb;
                if (v0 == 65535u) lbb_map_get(map, mmask, nd->a, &v0);
                v1 = fk_node(k, nd->b)->lbb;
                if (v1 == 65535u) lbb_map_get(map, mmask, nd->b, &v1);
                if (v1 > 0u) --v1;
                res = v0 > v1 ? v0 : v1;
                break;
            case FE_LET:
                v0 = fk_node(k, nd->a)->lbb;
                if (v0 == 65535u) lbb_map_get(map, mmask, nd->a, &v0);
                v1 = fk_node(k, nd->b)->lbb;
                if (v1 == 65535u) lbb_map_get(map, mmask, nd->b, &v1);
                v2 = fk_node(k, nd->extra)->lbb;
                if (v2 == 65535u) lbb_map_get(map, mmask, nd->extra, &v2);
                if (v2 > 0u) --v2;
                res = v0 > v1 ? v0 : v1;
                if (v2 > res) res = v2;
                break;
            case FE_PROJ:
                v0 = fk_node(k, nd->extra)->lbb;
                if (v0 == 65535u) lbb_map_get(map, mmask, nd->extra, &v0);
                res = v0;
                break;
            default:
                res = 0u;
                break;
            }
            if (!lbb_map_put(&map, &mmask, &mused, fr.e, res)) { fk_fail(k, LEAN_RESOURCE, "exact lbb"); goto fail; }
        }
    }
    uint32_t ans = 0u;
    lbb_map_get(map, mmask, root, &ans);
    free(map);
    free(stk);
    return ans;

fail:
    free(map);
    free(stk);
    return UINT32_MAX;
}

bool fk_closed_check(FastKernel *k, FExpr e) {
    if (!e || !fk_well_scoped(k, e)) return false;
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb != 0) {
        if (nd->lbb < 65535u) return fk_fail(k, LEAN_REFUSE, "loose variable");
        uint32_t exact = fk_exact_lbb(k, e);
        if (k->status) return false;
        if (exact != 0u) return fk_fail(k, LEAN_REFUSE, "loose variable");
    }
    if (nd->flags & FE_F_HAS_FVAR) return fk_fail(k, LEAN_REFUSE, "free variable");
    return true;
}

/* =========================================================================
 * 8. Local Context Stack (Depth-Type-Value Canonical Interning + Safe Reuse)
 * ========================================================================= */

static bool decl_fvar_grow(FastKernel *k) {
    size_t old_cap = (size_t)k->decl_fvar_mask + 1u;
    size_t ncap = old_cap ? old_cap * 2u : 4096u;
    while (ncap < (size_t)k->next_fvar * 2u + 2u) ncap *= 2u;
    FastFVarCache *nh = calloc(ncap, sizeof(*nh));
    if (!nh) return fk_fail(k, LEAN_RESOURCE, "fvar hash");
    uint32_t mask = (uint32_t)(ncap - 1u);
    uint32_t st = k->decl_stamp;
    for (uint32_t id = 0; id < k->next_fvar; ++id) {
        FastLocal fl = k->lctx[id];
        uint32_t s = fast_hash3(0x4656u, fl.depth, fl.type, fl.val) & mask;
        while (nh[s].stamp == st) s = (s + 1u) & mask;
        nh[s] = (FastFVarCache){fl.depth, fl.type, fl.val, id, st};
    }
    free(k->decl_fvar);
    k->decl_fvar = nh;
    k->decl_fvar_mask = mask;
    return true;
}

uint32_t fk_push_local(FastKernel *k, FExpr type, FExpr val) {
    uint32_t depth = k->lctx_depth;
    uint32_t fslot = 0;
    if (k->decl_fvar) {
        if (__builtin_expect(k->next_fvar * 2u >= k->decl_fvar_mask + 1u, 0)) {
            if (!decl_fvar_grow(k)) return UINT32_MAX;
        }
        uint32_t mask = k->decl_fvar_mask;
        uint32_t st = k->decl_stamp;
        fslot = fast_hash3(0x4656u, depth, type, val) & mask;
        while (k->decl_fvar[fslot].stamp == st) {
            FastFVarCache c = k->decl_fvar[fslot];
            if (c.depth == depth && c.type == type && c.val == val) {
                uint32_t id = c.fvar_id;
                if (id < k->next_fvar && !k->lctx[id].active) {
                    if (!grow_buf(k, (void **)&k->lctx_stack, &k->lctx_stack_cap, depth + 1u, sizeof(uint32_t), 256u))
                        return UINT32_MAX;
                    k->lctx[id].active = true;
                    k->lctx_stack[k->lctx_depth++] = id;
                    return id;
                }
            }
            fslot = (fslot + 1u) & mask;
        }
    }
    uint32_t id = k->next_fvar++;
    if (!grow_buf(k, (void **)&k->lctx, &k->lctx_cap, id + 1u, sizeof(FastLocal), 256u))
        return UINT32_MAX;
    if (!grow_buf(k, (void **)&k->lctx_stack, &k->lctx_stack_cap, depth + 1u, sizeof(uint32_t), 256u))
        return UINT32_MAX;
    k->lctx[id] = (FastLocal){type, val, 0u, depth, true};
    k->lctx_stack[k->lctx_depth++] = id;
    if (k->decl_fvar) {
        k->decl_fvar[fslot] = (FastFVarCache){depth, type, val, id, k->decl_stamp};
    }
    return id;
}

void fk_pop_local(FastKernel *k, uint32_t fvar_id) {
    if (fvar_id < k->next_fvar) k->lctx[fvar_id].active = false;
    if (k->lctx_depth > 0) --k->lctx_depth;
}

/* =========================================================================
 * 9. Lifecycle, Declaration Reset & Rollback
 * ========================================================================= */

static void *alloc_cache_zero(FastKernel *k, uint32_t bits, size_t elem, uint32_t *out_mask) {
    void *p = cetta_mam_alloc_zero_pow2(bits, elem, k->strat.use_hugepages, out_mask);
    if (!p) { fk_fail(k, LEAN_RESOURCE, "cache allocation"); return NULL; }
    return p;
}

bool fk_init(FastKernel *k, const CettaLeanStrategy *strat) {
    memset(k, 0, sizeof(*k));
    k->strat = strat ? *strat : fk_default_strategy();
    k->version = lean_version("3.1.0");
    k->decl_limit = UINT32_MAX;
    k->remaining = k->strat.max_work ? k->strat.max_work : UINT64_MAX;
    k->attempt = LEAN_ATTEMPT;
    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    size_t large = cetta_deep_call_stack();
    k->stack_anchor = stack.anchor;
    k->stack_budget = large ? large - (large >> 4) : stack.budget_bytes;
    k->cache_epoch = 1u;
    k->decl_stamp = 1u;
    k->param_epoch = 1u;
    k->next_param_epoch = 1u;
    k->walk_stamp = 1u;
    k->next_decl_epoch = 1u;

    /* Reserve index 0 as FNAME_NONE and index 1 as FNAME_ANON; level 0 = zero; expr 0 = none */
    if (!name_tables_grow(k, 16u)) return false;
    k->names[0] = (FastName){0, 0, 0, 0u, FN_ANON, {0}};
    k->names[1] = (FastName){0, 0, 0, 1u, FN_ANON, {0}};
    k->names_len = 2u;

    if (!grow_buf(k, (void **)&k->levels, &k->levels_cap, 16u, sizeof(FastLevel), 1024u)) return false;
    k->levels[0] = (FastLevel){0, 0, 1u, 1u, 0, FL_ZERO, 4u}; /* is_pos_known=1, is_pos=0, has_param=0 */
    k->levels_len = 1u;

    if (!grow_buf(k, (void **)&k->exp_exprs, &k->exp_cap, 65536u, sizeof(FastExpr), 65536u)) return false;
    k->slabs[0] = k->exp_exprs;
    k->exp_exprs[0] = (FastExpr){0};
    k->exp_len = 1u;

    if (!grow_buf(k, (void **)&k->pers_exprs, &k->pers_cap, 16384u, sizeof(FastExpr), 16384u)) return false;
    k->slabs[1] = k->pers_exprs;
    k->pers_exprs[0] = (FastExpr){0};
    k->pers_len = 1u;

    if (!grow_buf(k, (void **)&k->eph_exprs, &k->eph_cap, 65536u, sizeof(FastExpr), 65536u)) return false;
    k->slabs[2] = k->slabs[3] = k->eph_exprs;
    k->eph_exprs[0] = (FastExpr){0};
    k->eph_len = 1u;

    /* Allocate caches */
    k->decl_infer    = alloc_cache_zero(k, k->strat.decl_infer_bits,  sizeof(FastCache1), &k->decl_infer_mask);
    k->decl_whnf     = alloc_cache_zero(k, k->strat.decl_whnf_bits,   sizeof(FastCache1), &k->decl_whnf_mask);
    k->decl_defeq      = alloc_cache_zero(k, k->strat.decl_defeq_bits,  sizeof(FastCache2), &k->decl_defeq_mask);
    k->decl_canon      = alloc_cache_zero(k, 14u, sizeof(FastCanonSlot), &k->decl_canon_mask);
    k->decl_unfinished = alloc_cache_zero(k, 17u, sizeof(FastCache2), &k->decl_unfinished_mask);
    k->decl_head       = alloc_cache_zero(k, 17u, sizeof(FastCache1), &k->decl_head_mask);
    k->decl_unfold     = alloc_cache_zero(k, 16u, sizeof(FastCache1), &k->decl_unfold_mask);
    k->decl_unit       = alloc_cache_zero(k, 12u, sizeof(FastCache1), &k->decl_unit_mask);
    k->decl_fvar       = alloc_cache_zero(k, 12u, sizeof(FastFVarCache), &k->decl_fvar_mask);
    k->decl_inst_lvl   = alloc_cache_zero(k, 15u, sizeof(FastLvlCache), &k->decl_inst_lvl_mask);
    k->eph_dedup       = alloc_cache_zero(k, 14u, sizeof(FastEphSlot), &k->eph_dedup_mask);
    k->eph_dedup_limit = (k->eph_dedup_mask + 1u) >> 1;
    k->eph_epoch       = 1u;
    k->eph_stamp_hi    = k->eph_epoch << 8;
    k->pers_infer      = alloc_cache_zero(k, k->strat.pers_infer_bits,  sizeof(FastCache1), &k->pers_infer_mask);
    k->pers_whnf       = alloc_cache_zero(k, k->strat.pers_whnf_bits,   sizeof(FastCache1), &k->pers_whnf_mask);
    k->pers_defeq      = alloc_cache_zero(k, k->strat.pers_defeq_bits,  sizeof(FastCache2), &k->pers_defeq_mask);
    k->pers_unfold     = alloc_cache_zero(k, k->strat.pers_unfold_bits, sizeof(FastCache1), &k->pers_unfold_mask);
    k->pers_head       = alloc_cache_zero(k, 16u, sizeof(FastCache1), &k->pers_head_mask);
    k->pers_inst_lvl   = alloc_cache_zero(k, 19u, sizeof(FastLvlCache), &k->pers_inst_lvl_mask);
    k->lvl_seen        = alloc_cache_zero(k, 19u, sizeof(uint32_t), &k->lvl_seen_mask);
    k->pers_seen       = alloc_cache_zero(k, 18u, sizeof(uint32_t), &k->pers_seen_mask);
    k->scope_memo      = alloc_cache_zero(k, 17u, sizeof(FastCache1), &k->scope_memo_mask);
    k->walk_memo       = alloc_cache_zero(k, WALK_MEMO_BITS, sizeof(FastCache1), &k->walk_memo_mask);
    k->env_infer       = alloc_cache_zero(k, 16u, sizeof(FastCache1), &k->env_infer_mask);
    if (k->status) return false;

    /* Pre-intern well-known names */
    k->n_nat            = fk_name_cstr(k, "Nat");
    k->n_nat_zero       = fk_name_cstr(k, "Nat.zero");
    k->n_nat_succ       = fk_name_cstr(k, "Nat.succ");
    k->n_bool           = fk_name_cstr(k, "Bool");
    k->n_true           = fk_name_cstr(k, "Bool.true");
    k->n_false          = fk_name_cstr(k, "Bool.false");
    k->n_string         = fk_name_cstr(k, "String");
    k->n_string_of_list = fk_name_cstr(k, "String.ofList");
    k->n_list           = fk_name_cstr(k, "List");
    k->n_cons           = fk_name_cstr(k, "List.cons");
    k->n_nil            = fk_name_cstr(k, "List.nil");
    k->n_char           = fk_name_cstr(k, "Char");
    k->n_char_of_nat    = fk_name_cstr(k, "Char.ofNat");
    k->n_eq             = fk_name_cstr(k, "Eq");
    k->n_quot[0]        = fk_name_cstr(k, "Quot");
    k->n_quot[1]        = fk_name_cstr(k, "Quot.mk");
    k->n_quot[2]        = fk_name_cstr(k, "Quot.lift");
    k->n_quot[3]        = fk_name_cstr(k, "Quot.ind");
    k->n_byte_array     = fk_name_cstr(k, "ByteArray");
    k->n_byte_size      = fk_name_cstr(k, "ByteArray.size");
    k->n_byte_get       = fk_name_cstr(k, "ByteArray.getAsNat!");
    k->n_byte           = fk_name_cstr(k, "UInt8");
    k->n_byte_of_nat    = fk_name_cstr(k, "UInt8.ofNat");
    k->n_array_of_list  = fk_name_cstr(k, "Array.mk");
    k->n_nested         = fk_name_cstr(k, "_nested");
    k->n_opt_param      = fk_name_cstr(k, "optParam");
    k->n_auto_param     = fk_name_cstr(k, "autoParam");
    k->n_out_param      = fk_name_cstr(k, "outParam");
    k->n_semi_out_param = fk_name_cstr(k, "semiOutParam");
    k->n_propext        = fk_name_cstr(k, "propext");
    k->n_iff            = fk_name_cstr(k, "Iff");
    k->n_classical_choice = fk_name_cstr(k, "Classical.choice");
    k->n_nonempty       = fk_name_cstr(k, "Nonempty");
    k->n_quot_sound     = fk_name_cstr(k, "Quot.sound");
    k->n_intro          = fk_name_cstr(k, "intro");

    k->e_prop  = fk_mk_sort(k, 0, 2);
    k->e_type0 = fk_mk_sort(k, fk_lvl_succ(k, 0), 2);
    return k->status == LEAN_ACCEPT;
}

static void bump_param_epoch(FastKernel *k);

/* Generational L3-resident working-set reset of pers_exprs between declarations:
 * Preserves only pers_exprs[1..2] (k->e_prop, k->e_type0), clears pers_hash,
 * and O(1)-invalidates all 6 epoch-stamped pers_* caches + scope_memo so long
 * multi-module streams (e.g. 721K-decl Mathlib) stay 100% L3-resident and NEVER starve! */
void fk_reset_pers_working_set(FastKernel *k) {
    k->pers_len = 3u;
    k->pers_lvl_fn_len = 0;
    k->pers_lvl_fl_len = 0;
    if (k->pers_hash_cap > (1u << 19)) {
        uint32_t ncap = 1u << 18;
        uint32_t *nh = calloc(ncap, sizeof(*nh));
        if (nh) { free(k->pers_hash); k->pers_hash = nh; k->pers_hash_cap = ncap; }
        else memset(k->pers_hash, 0, (size_t)k->pers_hash_cap * sizeof(*k->pers_hash));
    } else if (k->pers_hash) {
        memset(k->pers_hash, 0, (size_t)k->pers_hash_cap * sizeof(*k->pers_hash));
    }
    if (k->pers_hash && k->pers_hash_cap) {
        uint32_t mask = k->pers_hash_cap - 1u;
        for (uint32_t i = 1u; i < 3u; ++i) {
            uint32_t s = fk_expr_hash(k, FEXPR_PERS_BIT | i) & mask;
            while (k->pers_hash[s]) s = (s + 1u) & mask;
            k->pers_hash[s] = i;
        }
    }
    if (++k->cache_epoch == 0) {
        memset(k->pers_infer,    0, ((size_t)k->pers_infer_mask    + 1u) * sizeof(FastCache1));
        memset(k->pers_whnf,     0, ((size_t)k->pers_whnf_mask     + 1u) * sizeof(FastCache1));
        memset(k->pers_defeq,    0, ((size_t)k->pers_defeq_mask    + 1u) * sizeof(FastCache2));
        memset(k->pers_unfold,   0, ((size_t)k->pers_unfold_mask   + 1u) * sizeof(FastCache1));
        memset(k->pers_head,     0, ((size_t)k->pers_head_mask     + 1u) * sizeof(FastCache1));
        memset(k->pers_inst_lvl, 0, ((size_t)k->pers_inst_lvl_mask + 1u) * sizeof(FastLvlCache));
        k->cache_epoch = 1u;
    }
    if (k->lvl_seen) memset(k->lvl_seen, 0, ((size_t)k->lvl_seen_mask + 1u) * sizeof(uint32_t));
    if (k->pers_seen) memset(k->pers_seen, 0, ((size_t)k->pers_seen_mask + 1u) * sizeof(uint32_t));
    k->nat_ok_epoch = k->str_ok_epoch = k->bytes_ok_epoch = 0;
    k->e_nat_pers = k->e_str_pers = k->e_bytes_pers = 0;
    memset(k->scope_cache, 0, sizeof(k->scope_cache));
    bump_param_epoch(k);
}

void fk_bump_decl_stamp(FastKernel *k) {
    if ((++k->decl_stamp & 0x00ffffffu) == 0u) {
        memset(k->decl_infer,      0, ((size_t)k->decl_infer_mask      + 1u) * sizeof(FastCache1));
        memset(k->decl_whnf,       0, ((size_t)k->decl_whnf_mask       + 1u) * sizeof(FastCache1));
        memset(k->decl_defeq,      0, ((size_t)k->decl_defeq_mask      + 1u) * sizeof(FastCache2));
        memset(k->decl_canon,      0, ((size_t)k->decl_canon_mask      + 1u) * sizeof(FastCanonSlot));
        memset(k->decl_unfinished, 0, ((size_t)k->decl_unfinished_mask + 1u) * sizeof(FastCache2));
        memset(k->decl_head,       0, ((size_t)k->decl_head_mask       + 1u) * sizeof(FastCache1));
        memset(k->decl_unfold,     0, ((size_t)k->decl_unfold_mask     + 1u) * sizeof(FastCache1));
        memset(k->decl_unit,       0, ((size_t)k->decl_unit_mask       + 1u) * sizeof(FastCache1));
        memset(k->decl_fvar,       0, ((size_t)k->decl_fvar_mask       + 1u) * sizeof(FastFVarCache));
        memset(k->decl_inst_lvl,   0, ((size_t)k->decl_inst_lvl_mask   + 1u) * sizeof(FastLvlCache));
        k->decl_stamp = 1u;
    }
}

void fk_reset_eph(FastKernel *k) {
    fk_end_eval(k);
    if (k->eph_len > 1u) {
        k->stats.eph_total_alloc += k->eph_len - 1u;
        if (k->eph_len > k->stats.eph_peak) k->stats.eph_peak = k->eph_len;
    }
    k->eph_len = 1u; /* O(1) ephemeral arena reset! */
    k->decl_canon_used = 0;
    k->decl_unfinished_used = 0;
    k->decl_lvl_fn_len = 0;
    k->decl_lvl_fl_len = 0;
    k->next_fvar = 0;
    k->lctx_depth = 0;
    k->benv_len = 0;
    k->decl_benv_inst_eph = 0;
    k->last_form_expr = 0;
    k->last_form_prop_mask = 0;
    k->hidden = false;
    if (k->is_worker) {
        k->w_fl_len = 0;
        k->w_bytes_len = 0;
        for (uint32_t i = 0; i < k->w_bigs_len; ++i) cetta_big_free(&k->w_bigs[i]);
        k->w_bigs_len = 0;
    } else if (__builtin_expect(k->pers_len >= 12000000u, 0)) {
        fk_reset_pers_working_set(k);
    }
    /* Keep eph_dedup L2-compact (128 KiB = 16K slots, holds ~10.9K nodes without growing);
     * only shrink back after outlier giant declarations (> 512 KiB). */
    if (__builtin_expect(k->eph_dedup_mask > (1u << 16) - 1u, 0)) {
        FastEphSlot *nh = calloc(1u << 14, sizeof(*nh));
        if (nh) {
            free(k->eph_dedup);
            k->eph_dedup = nh;
            k->eph_dedup_mask = (1u << 14) - 1u;
            k->eph_dedup_limit = (1u << 14) >> 1;
        }
    }
    if (__builtin_expect(k->decl_fvar_mask > (1u << 13) - 1u, 0)) {
        FastFVarCache *nh = calloc(1u << 12, sizeof(*nh));
        if (nh) { free(k->decl_fvar); k->decl_fvar = nh; k->decl_fvar_mask = (1u << 12) - 1u; }
    }
    if (__builtin_expect(k->decl_canon_mask > (1u << 15) - 1u, 0)) {
        FastCanonSlot *nh = calloc(1u << 14, sizeof(*nh));
        if (nh) { free(k->decl_canon); k->decl_canon = nh; k->decl_canon_mask = (1u << 14) - 1u; }
    }
    fk_bump_decl_stamp(k);
    if ((++k->eph_epoch & 0x00ffffffu) == 0u) {
        memset(k->eph_dedup, 0, ((size_t)k->eph_dedup_mask + 1u) * sizeof(FastEphSlot));
        k->eph_epoch = 1u;
    }
    k->eph_stamp_hi = k->eph_epoch << 8;
    if (k->status == LEAN_ACCEPT) k->eph_dedup_limit = (k->eph_dedup_mask + 1u) >> 1;
    k->trace_type.len = 0;
    k->trace_val.len = 0;
}

static void bump_param_epoch(FastKernel *k) {
    if (++k->next_param_epoch == 0) {
        uint32_t pmap_cap = k->is_worker ? k->w_param_cap : k->names_cap;
        if (k->param_mark && pmap_cap) memset(k->param_mark, 0, (size_t)pmap_cap * sizeof(uint32_t));
        if (k->lvl_scope_mark) memset(k->lvl_scope_mark, 0, (size_t)k->lvl_scope_cap * sizeof(uint32_t));
        if (k->scope_memo) memset(k->scope_memo, 0, ((size_t)k->scope_memo_mask + 1u) * sizeof(FastCache1));
        memset(k->scope_cache, 0, sizeof(k->scope_cache));
        k->next_param_epoch = 1u;
    }
    k->param_epoch = k->next_param_epoch;
}

void fk_set_params(FastKernel *k, uint32_t params_off, uint32_t params_count) {
    k->cur_params_off = params_off;
    k->cur_params_count = params_count;
    if (params_count == 0) return;
    const FName *ps = &k->fn_pool[params_off];
    if (params_count <= 8u) {
        for (uint32_t s = 0; s < 16u; ++s) {
            if (k->scope_cache[s].epoch && k->scope_cache[s].count == params_count &&
                !memcmp(ps, k->scope_cache[s].params, (size_t)params_count * sizeof(FName))) {
                uint32_t ep = k->scope_cache[s].epoch;
                if (k->param_epoch != ep) {
                    k->param_epoch = ep;
                    for (uint32_t i = 0; i < params_count; ++i) {
                        k->param_mark[ps[i]] = ep;
                        k->param_slot[ps[i]] = i;
                    }
                }
                return;
            }
        }
    }
    bump_param_epoch(k);
    for (uint32_t i = 0; i < params_count; ++i) {
        k->param_mark[ps[i]] = k->param_epoch;
        k->param_slot[ps[i]] = i;
    }
    if (params_count <= 8u) {
        uint32_t dst = k->scope_cache_next++ & 15u;
        memcpy(k->scope_cache[dst].params, ps, (size_t)params_count * sizeof(FName));
        k->scope_cache[dst].count = params_count;
        k->scope_cache[dst].epoch = k->param_epoch;
    }
}

void fk_begin_decl(FastKernel *k, uint32_t params_off, uint32_t params_count) {
    fk_reset_eph(k);
    fk_set_params(k, params_off, params_count);
}

void fk_restore(FastKernel *k, uint32_t before_count, uint8_t before_quot) {
    while (k->decl_count > before_count) {
        FastDecl *d = &k->decls[--k->decl_count];
        if (d->name < k->names_len) k->name_to_decl[d->name] = 0;
        free(d->rules);
        free(d->field_uses_ext);
    }
    k->quot_seen = before_quot;
    /* Invalidate ALL persistent cross-declaration caches in O(1) so a
     * redeclaration with the same name or expression ID never sees stale data! */
    if (++k->cache_epoch == 0) {
        memset(k->pers_infer,    0, ((size_t)k->pers_infer_mask    + 1u) * sizeof(FastCache1));
        memset(k->pers_whnf,     0, ((size_t)k->pers_whnf_mask     + 1u) * sizeof(FastCache1));
        memset(k->pers_defeq,    0, ((size_t)k->pers_defeq_mask    + 1u) * sizeof(FastCache2));
        memset(k->pers_unfold,   0, ((size_t)k->pers_unfold_mask   + 1u) * sizeof(FastCache1));
        memset(k->pers_head,     0, ((size_t)k->pers_head_mask     + 1u) * sizeof(FastCache1));
        memset(k->pers_inst_lvl, 0, ((size_t)k->pers_inst_lvl_mask + 1u) * sizeof(FastLvlCache));
        k->cache_epoch = 1u;
    }
    memset(k->scope_cache, 0, sizeof(k->scope_cache));
    k->nat_ok_epoch = k->str_ok_epoch = k->bytes_ok_epoch = 0;
    k->e_nat_pers = k->e_str_pers = k->e_bytes_pers = 0;
    bump_param_epoch(k);
    fk_begin_decl(k, 0, 0);
}

void fk_destroy(FastKernel *k) {
    fk_end_eval(k);
    for (uint32_t i = 0; i < k->decl_count; ++i) {
        free(k->decls[i].rules);
        free(k->decls[i].field_uses_ext);
    }
    for (uint32_t i = 0; i < k->bigs_len; ++i) cetta_big_free(&k->bigs[i]);
    free(k->bigs);
    free(k->decls);
    free(k->roots);
    free(k->bytes);
    free(k->names);
    free(k->name_hash);
    free(k->name_to_decl);
    free(k->param_mark);
    free(k->param_slot);
    free(k->fn_pool);
    free(k->levels);
    free(k->level_hash);
    free(k->fl_pool);
    free(k->nf_pool);
    free(k->guard_pool);
    free(k->lvl_scope_mark);
    free(k->scope_memo);
    free(k->exp_exprs);
    free(k->pers_exprs);
    free(k->pers_hash);
    free(k->eph_exprs);
    free(k->lctx);
    free(k->lctx_stack);
    free(k->benv);
    free(k->env_infer);
    free(k->decl_infer);
    free(k->decl_whnf);
    free(k->decl_defeq);
    free(k->decl_canon);
    free(k->decl_unfinished);
    free(k->decl_head);
    free(k->decl_unfold);
    free(k->decl_unit);
    free(k->decl_fvar);
    free(k->decl_inst_lvl);
    free(k->decl_lvl_fn);
    free(k->decl_lvl_fl);
    free(k->eph_dedup);
    free(k->pers_infer);
    free(k->pers_whnf);
    free(k->pers_defeq);
    free(k->pers_unfold);
    free(k->pers_head);
    free(k->pers_inst_lvl);
    free(k->lvl_seen);
    free(k->pers_seen);
    free(k->pers_lvl_fn);
    free(k->pers_lvl_fl);
    free(k->walk_memo);
    fk_trace_free(&k->trace_type);
    fk_trace_free(&k->trace_val);
    memset(k, 0, sizeof(*k));
}

/* =========================================================================
 * 10. Worker Lifecycle for Parallel Read-Only-Prefix Theorem Waves
 * ========================================================================= */

bool fk_worker_init(FastKernel *w, const FastKernel *master) {
    memset(w, 0, sizeof(*w));
    w->is_worker = true;
    w->strat = master->strat;
    w->strat.emit_trace = false;
    w->attempt = LEAN_ATTEMPT;
    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    w->stack_anchor = stack.anchor;
    w->stack_budget = master->stack_budget ? master->stack_budget : stack.budget_bytes;
    w->decl_stamp = 1u;
    w->param_epoch = 1u;
    w->next_param_epoch = 1u;
    w->walk_stamp = 1u;

    w->n_nat            = master->n_nat;
    w->n_nat_zero       = master->n_nat_zero;
    w->n_nat_succ       = master->n_nat_succ;
    w->n_bool           = master->n_bool;
    w->n_true           = master->n_true;
    w->n_false          = master->n_false;
    w->n_string         = master->n_string;
    w->n_string_of_list = master->n_string_of_list;
    w->n_list           = master->n_list;
    w->n_cons           = master->n_cons;
    w->n_nil            = master->n_nil;
    w->n_char           = master->n_char;
    w->n_char_of_nat    = master->n_char_of_nat;
    w->n_eq             = master->n_eq;
    memcpy(w->n_quot, master->n_quot, sizeof(w->n_quot));
    w->n_byte_array     = master->n_byte_array;
    w->n_byte_size      = master->n_byte_size;
    w->n_byte_get       = master->n_byte_get;
    w->n_byte           = master->n_byte;
    w->n_byte_of_nat    = master->n_byte_of_nat;
    w->n_array_of_list  = master->n_array_of_list;
    w->n_nested         = master->n_nested;
    w->n_opt_param      = master->n_opt_param;
    w->n_auto_param     = master->n_auto_param;
    w->n_out_param      = master->n_out_param;
    w->n_semi_out_param = master->n_semi_out_param;
    w->n_propext        = master->n_propext;
    w->n_iff            = master->n_iff;
    w->n_classical_choice = master->n_classical_choice;
    w->n_nonempty       = master->n_nonempty;
    w->n_quot_sound     = master->n_quot_sound;
    w->n_intro          = master->n_intro;
    w->e_prop           = master->e_prop;
    w->e_type0          = master->e_type0;

    if (!grow_buf(w, (void **)&w->eph_exprs, &w->eph_cap, 32768u, sizeof(FastExpr), 32768u)) return false;
    w->slabs[2] = w->slabs[3] = w->eph_exprs;
    w->eph_exprs[0] = (FastExpr){0};
    w->eph_len = 1u;

    uint32_t inf_bits = w->strat.decl_infer_bits > 16u ? 16u : w->strat.decl_infer_bits;
    uint32_t whnf_bits = w->strat.decl_whnf_bits > 16u ? 16u : w->strat.decl_whnf_bits;
    uint32_t deq_bits = w->strat.decl_defeq_bits > 17u ? 17u : w->strat.decl_defeq_bits;
    w->decl_infer      = alloc_cache_zero(w, inf_bits,  sizeof(FastCache1), &w->decl_infer_mask);
    w->decl_whnf       = alloc_cache_zero(w, whnf_bits, sizeof(FastCache1), &w->decl_whnf_mask);
    w->decl_defeq      = alloc_cache_zero(w, deq_bits,  sizeof(FastCache2), &w->decl_defeq_mask);
    w->decl_canon      = alloc_cache_zero(w, 14u, sizeof(FastCanonSlot), &w->decl_canon_mask);
    w->decl_unfinished = alloc_cache_zero(w, 15u, sizeof(FastCache2), &w->decl_unfinished_mask);
    w->decl_head       = alloc_cache_zero(w, 15u, sizeof(FastCache1), &w->decl_head_mask);
    w->decl_unfold     = alloc_cache_zero(w, 15u, sizeof(FastCache1), &w->decl_unfold_mask);
    w->decl_unit       = alloc_cache_zero(w, 12u, sizeof(FastCache1), &w->decl_unit_mask);
    w->decl_fvar       = alloc_cache_zero(w, 12u, sizeof(FastFVarCache), &w->decl_fvar_mask);
    w->decl_inst_lvl   = alloc_cache_zero(w, 14u, sizeof(FastLvlCache), &w->decl_inst_lvl_mask);
    w->eph_dedup       = alloc_cache_zero(w, 14u, sizeof(FastEphSlot), &w->eph_dedup_mask);
    w->eph_dedup_limit = (w->eph_dedup_mask + 1u) >> 1;
    w->eph_epoch       = 1u;
    w->eph_stamp_hi    = w->eph_epoch << 8;
    w->scope_memo      = alloc_cache_zero(w, 15u, sizeof(FastCache1), &w->scope_memo_mask);
    w->walk_memo       = alloc_cache_zero(w, WALK_MEMO_BITS, sizeof(FastCache1), &w->walk_memo_mask);
    w->env_infer       = alloc_cache_zero(w, 15u, sizeof(FastCache1), &w->env_infer_mask);
    w->w_pers_infer    = alloc_cache_zero(w, 16u, sizeof(FastCache1), &w->w_pers_infer_mask);
    w->w_pers_whnf     = alloc_cache_zero(w, 15u, sizeof(FastCache1), &w->w_pers_whnf_mask);
    w->w_pers_unfold   = alloc_cache_zero(w, 14u, sizeof(FastCache1), &w->w_pers_unfold_mask);
    w->w_pers_defeq    = alloc_cache_zero(w, 16u, sizeof(FastCache2), &w->w_pers_defeq_mask);
    return w->status == LEAN_ACCEPT;
}

bool fk_worker_sync_wave(FastKernel *w, const FastKernel *master) {
    fk_end_eval(w);
    w->status = LEAN_ACCEPT;
    w->limit = LEAN_NO_LIMIT;
    w->reason = NULL;
    w->version = master->version;
    w->quot_seen = master->quot_seen;
    w->skipped_literals = master->skipped_literals;

    w->exp_exprs    = master->exp_exprs;
    w->exp_len      = master->exp_len;
    w->exp_cap      = master->exp_cap;
    w->pers_exprs   = master->pers_exprs;
    w->pers_len     = master->pers_len;
    w->pers_cap     = master->pers_cap;
    w->slabs[0]     = master->exp_exprs;
    w->slabs[1]     = master->pers_exprs;
    w->slabs[2]     = w->slabs[3] = w->eph_exprs;
    w->bytes        = master->bytes;
    w->bytes_len    = master->bytes_len;
    w->bytes_cap    = master->bytes_cap;
    w->names        = master->names;
    w->names_len    = master->names_len;
    w->names_cap    = master->names_cap;
    w->name_to_decl = master->name_to_decl;
    w->fn_pool      = master->fn_pool;
    w->fn_pool_len  = master->fn_pool_len;
    w->fn_pool_cap  = master->fn_pool_cap;
    w->fl_pool      = master->fl_pool;
    w->fl_pool_len  = master->fl_pool_len;
    w->fl_pool_cap  = master->fl_pool_cap;
    w->bigs         = master->bigs;
    w->bigs_len     = master->bigs_len;
    w->bigs_cap     = master->bigs_cap;
    w->decls        = master->decls;
    w->decl_count   = master->decl_count;
    w->decl_cap     = master->decl_cap;

    w->cache_epoch       = master->cache_epoch;
    w->pers_infer        = master->pers_infer;
    w->pers_infer_mask   = master->pers_infer_mask;
    w->pers_whnf         = master->pers_whnf;
    w->pers_whnf_mask    = master->pers_whnf_mask;
    w->pers_defeq        = master->pers_defeq;
    w->pers_defeq_mask   = master->pers_defeq_mask;
    w->pers_unfold       = master->pers_unfold;
    w->pers_unfold_mask  = master->pers_unfold_mask;
    w->pers_head         = master->pers_head;
    w->pers_head_mask    = master->pers_head_mask;
    w->pers_inst_lvl     = master->pers_inst_lvl;
    w->pers_inst_lvl_mask = master->pers_inst_lvl_mask;
    w->pers_lvl_fn       = master->pers_lvl_fn;
    w->pers_lvl_fl       = master->pers_lvl_fl;
    w->nat_ok_epoch      = 0u;
    w->str_ok_epoch      = 0u;
    w->bytes_ok_epoch    = 0u;
    w->e_nat_pers        = master->e_nat_pers;
    w->e_str_pers        = master->e_str_pers;
    w->e_bytes_pers      = master->e_bytes_pers;

    if (master->names_len > w->w_param_cap) {
        uint32_t old = w->w_param_cap;
        uint32_t ncap = old ? old * 2u : 4096u;
        while (ncap < master->names_len) ncap *= 2u;
        uint32_t *pm = realloc(w->param_mark, (size_t)ncap * sizeof(uint32_t));
        uint32_t *ps = realloc(w->param_slot, (size_t)ncap * sizeof(uint32_t));
        if (!pm || !ps) {
            if (pm) w->param_mark = pm;
            if (ps) w->param_slot = ps;
            return fk_fail(w, LEAN_RESOURCE, "worker param map");
        }
        memset(pm + old, 0, (size_t)(ncap - old) * sizeof(uint32_t));
        memset(ps + old, 0, (size_t)(ncap - old) * sizeof(uint32_t));
        w->param_mark = pm;
        w->param_slot = ps;
        w->w_param_cap = ncap;
    }

    if (master->levels_len > w->levels_cap) {
        FastLevel *nl = realloc(w->levels, (size_t)master->levels_len * sizeof(FastLevel));
        if (!nl) return fk_fail(w, LEAN_RESOURCE, "worker levels");
        w->levels = nl;
        w->levels_cap = master->levels_len;
    }
    memcpy(w->levels, master->levels, (size_t)master->levels_len * sizeof(FastLevel));
    w->levels_len = master->levels_len;

    if (master->level_hash_cap > 0u) {
        if (w->level_hash_cap < master->level_hash_cap) {
            uint32_t *nh = malloc((size_t)master->level_hash_cap * sizeof(uint32_t));
            if (!nh) return fk_fail(w, LEAN_RESOURCE, "worker level hash");
            free(w->level_hash);
            w->level_hash = nh;
            w->level_hash_cap = master->level_hash_cap;
        }
        if (w->level_hash_cap == master->level_hash_cap) {
            memcpy(w->level_hash, master->level_hash, (size_t)master->level_hash_cap * sizeof(uint32_t));
        } else {
            memset(w->level_hash, 0, (size_t)w->level_hash_cap * sizeof(uint32_t));
            uint32_t mask = w->level_hash_cap - 1u;
            for (uint32_t i = 1u; i < w->levels_len; ++i) {
                uint32_t s = w->levels[i].hash & mask;
                while (w->level_hash[s]) s = (s + 1u) & mask;
                w->level_hash[s] = i;
            }
        }
    }

    if (master->nf_pool_len > w->nf_pool_cap) {
        FLSummand *nf = realloc(w->nf_pool, (size_t)master->nf_pool_len * sizeof(FLSummand));
        if (!nf) return fk_fail(w, LEAN_RESOURCE, "worker nf_pool");
        w->nf_pool = nf;
        w->nf_pool_cap = master->nf_pool_len;
    }
    if (master->nf_pool_len)
        memcpy(w->nf_pool, master->nf_pool, (size_t)master->nf_pool_len * sizeof(FLSummand));
    w->nf_pool_len = master->nf_pool_len;

    if (master->guard_pool_len > w->guard_pool_cap) {
        FName *gp = realloc(w->guard_pool, (size_t)master->guard_pool_len * sizeof(FName));
        if (!gp) return fk_fail(w, LEAN_RESOURCE, "worker guard_pool");
        w->guard_pool = gp;
        w->guard_pool_cap = master->guard_pool_len;
    }
    if (master->guard_pool_len)
        memcpy(w->guard_pool, master->guard_pool, (size_t)master->guard_pool_len * sizeof(FName));
    w->guard_pool_len = master->guard_pool_len;

    memset(w->scope_cache, 0, sizeof(w->scope_cache));
    bump_param_epoch(w);
    return true;
}

void fk_worker_destroy(FastKernel *w) {
    fk_end_eval(w);
    for (uint32_t i = 0; i < w->w_bigs_len; ++i) cetta_big_free(&w->w_bigs[i]);
    free(w->w_bigs);
    free(w->w_fl_pool);
    free(w->w_bytes);
    free(w->param_mark);
    free(w->param_slot);
    free(w->levels);
    free(w->level_hash);
    free(w->nf_pool);
    free(w->guard_pool);
    free(w->lvl_scope_mark);
    free(w->scope_memo);
    free(w->eph_exprs);
    free(w->lctx);
    free(w->lctx_stack);
    free(w->benv);
    free(w->env_infer);
    free(w->decl_infer);
    free(w->decl_whnf);
    free(w->decl_defeq);
    free(w->decl_canon);
    free(w->decl_unfinished);
    free(w->decl_head);
    free(w->decl_unfold);
    free(w->decl_unit);
    free(w->decl_fvar);
    free(w->decl_inst_lvl);
    free(w->decl_lvl_fn);
    free(w->decl_lvl_fl);
    free(w->eph_dedup);
    free(w->walk_memo);
    free(w->w_pers_infer);
    free(w->w_pers_whnf);
    free(w->w_pers_unfold);
    free(w->w_pers_defeq);
    memset(w, 0, sizeof(*w));
}
