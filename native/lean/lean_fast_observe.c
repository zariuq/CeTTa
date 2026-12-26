/* Call-by-Need Closure Evaluator (lean_fast_observe.c)
 * Exact computational-fragment observation evaluator over 16-byte FastExpr
 * and locally-nameless FE_FVAR (exact semantics of native/lean/lean_observe.c).
 *
 * Design highlights:
 * - Zero syntax reconstruction (closure-to-closure evaluation).
 * - Uses FastExpr's precomputed lbb==0 for O(1) closed-term mention masks.
 * - Direct O(1) lazy forcing of locally-nameless FE_FVAR let bindings (no ctx walk).
 * - Demand sharing (Place/Demand hash table) + O(1) indexed list/cons spine cache.
 * - Diagonal K on Eq for homogeneous equalities with opaque proofs. */
#include "lean_fast.h"
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct FCell FCell;
typedef enum {
    FC_PAIR, FC_DELAYED, FC_BUSY, FC_READY, FC_FUNCTION,
    FC_HEAD, FC_SMALL_NUM, FC_NUMBER, FC_PROPOSITION, FC_UNKNOWN
} FCellKind;

struct FCell {
    unsigned  refs;
    FCellKind kind;
    union {
        struct {
            union { FExpr term; uint32_t length; };
            uint32_t cell_id;
        };
        FCell *link;
    };
    union {
        struct { FCell *arg, *rest; };
        CettaBigInteger number;
        uint64_t        small_num; /* Canonical invariant: [0, INT64_MAX] -> FC_SMALL_NUM; > INT64_MAX -> FC_NUMBER */
    };
};

enum {
    OBS_MENTIONED = 6,
    OBS_SMALL_EVAL = 512,
    OBS_PLACES = 65536,
    OBS_FIRST_CALLS = 1024,
    OBS_LARGEST_CALLS = 65536,
    OBS_MARKS = 65536,
    OBS_TRIES = 256,
    OBS_RETURN = 16,
    OBS_HEAD_SLOTS = 4096
};

typedef struct {
    FExpr    code;
    uint32_t n;
    uint64_t key[OBS_MENTIONED];
    FCell   *value;
} FDemand;

typedef struct {
    FDemand  last;
    uint32_t tries;
} FPlace;

typedef struct {
    FExpr    code;
    uint32_t place;
    uint64_t mentions;
} FReach;

static const uint64_t OBS_MANY = UINT64_C(1) << 63;

/* Simple open-addressed uint32->uint32 and uint64->uint32 maps */
typedef struct {
    uint32_t *keys, *vals;
    uint32_t  cap, used;
} U32Map;

typedef struct {
    uint64_t *keys;
    uint32_t *vals;
    uint32_t  cap, used;
} U64Map;

typedef struct {
    FCell **blocks;
    size_t  block_count, block_cap;
    size_t  block_pos, block_len;
} CellPool;

typedef struct FastEval {
    FastKernel *k;
    CellPool    pool;
    FCell      *available;
    U32Map      demanded, mentions_map, places_map;
    U64Map      positions;
    FCell     **definitions;
    size_t      def_cap;
    FCell     **fvar_cells;
    size_t      fvar_cap;
    uint64_t   *masks;
    size_t      mask_count, mask_cap;
    FPlace     *place;
    size_t      place_count, place_cap;
    FDemand    *calls;
    uint32_t   *marks;
    size_t      call_cap, call_count;
    uint32_t    cells;
    FCell      *zero, *neutral;
    FCell      *c_true, *c_false;
    FCell      *small_cache[256];
    FReach     *reach_cache;
    bool        naturals;
    bool        equality;
    uint64_t    reductions;
} FastEval;

/* =========================================================================
 * Hash Maps & Cell Allocator
 * ========================================================================= */

static inline uint32_t hash32_o(uint32_t x) {
    x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
    return x;
}

static inline uint64_t hash64_o(uint64_t x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static void u32map_free(U32Map *m) {
    free(m->keys); free(m->vals);
    *m = (U32Map){0};
}

static uint32_t u32map_get(const U32Map *m, uint32_t key) {
    if (!m->cap || !key) return 0;
    uint32_t mask = m->cap - 1u, i = hash32_o(key) & mask;
    while (m->keys[i]) {
        if (m->keys[i] == key) return m->vals[i];
        i = (i + 1u) & mask;
    }
    return 0;
}

static bool u32map_put(FastKernel *k, U32Map *m, uint32_t key, uint32_t val) {
    if (!key) return false;
    if (m->used * 2u >= m->cap) {
        uint32_t ncap = m->cap ? m->cap * 2u : 1024u;
        uint32_t *nk = calloc(ncap, sizeof(uint32_t));
        uint32_t *nv = calloc(ncap, sizeof(uint32_t));
        if (!nk || !nv) { free(nk); free(nv); return fk_fail(k, LEAN_RESOURCE, "eval map"); }
        uint32_t mask = ncap - 1u;
        for (uint32_t j = 0; j < m->cap; ++j) {
            if (!m->keys[j]) continue;
            uint32_t s = hash32_o(m->keys[j]) & mask;
            while (nk[s]) s = (s + 1u) & mask;
            nk[s] = m->keys[j]; nv[s] = m->vals[j];
        }
        free(m->keys); free(m->vals);
        m->keys = nk; m->vals = nv; m->cap = ncap;
    }
    uint32_t mask = m->cap - 1u, i = hash32_o(key) & mask;
    while (m->keys[i] && m->keys[i] != key) i = (i + 1u) & mask;
    if (!m->keys[i]) ++m->used;
    m->keys[i] = key; m->vals[i] = val;
    return true;
}

static void u64map_free(U64Map *m) {
    free(m->keys); free(m->vals);
    *m = (U64Map){0};
}

static uint32_t u64map_get(const U64Map *m, uint64_t key) {
    if (!m->cap || !key) return 0;
    uint32_t mask = m->cap - 1u, i = (uint32_t)hash64_o(key) & mask;
    while (m->keys[i]) {
        if (m->keys[i] == key) return m->vals[i];
        i = (i + 1u) & mask;
    }
    return 0;
}

static bool u64map_put(FastKernel *k, U64Map *m, uint64_t key, uint32_t val) {
    if (!key) return false;
    if (m->used * 2u >= m->cap) {
        uint32_t ncap = m->cap ? m->cap * 2u : 1024u;
        uint64_t *nk = calloc(ncap, sizeof(uint64_t));
        uint32_t *nv = calloc(ncap, sizeof(uint32_t));
        if (!nk || !nv) { free(nk); free(nv); return fk_fail(k, LEAN_RESOURCE, "pos map"); }
        uint32_t mask = ncap - 1u;
        for (uint32_t j = 0; j < m->cap; ++j) {
            if (!m->keys[j]) continue;
            uint32_t s = (uint32_t)hash64_o(m->keys[j]) & mask;
            while (nk[s]) s = (s + 1u) & mask;
            nk[s] = m->keys[j]; nv[s] = m->vals[j];
        }
        free(m->keys); free(m->vals);
        m->keys = nk; m->vals = nv; m->cap = ncap;
    }
    uint32_t mask = m->cap - 1u, i = (uint32_t)hash64_o(key) & mask;
    while (m->keys[i] && m->keys[i] != key) i = (i + 1u) & mask;
    if (!m->keys[i]) ++m->used;
    m->keys[i] = key; m->vals[i] = val;
    return true;
}

static FCell *pool_alloc(FastEval *o) {
    if (o->pool.block_pos == o->pool.block_len) {
        if (o->pool.block_count == o->pool.block_cap) {
            size_t ncap = o->pool.block_cap ? o->pool.block_cap * 2u : 16u;
            FCell **nb = realloc(o->pool.blocks, ncap * sizeof(FCell *));
            if (!nb) return NULL;
            o->pool.blocks = nb; o->pool.block_cap = ncap;
        }
        size_t chunk = o->pool.block_len ? o->pool.block_len * 2u : 4096u;
        if (chunk > 262144u) chunk = 262144u;
        FCell *blk = malloc(chunk * sizeof(FCell));
        if (!blk) return NULL;
        o->pool.blocks[o->pool.block_count++] = blk;
        o->pool.block_pos = 0;
        o->pool.block_len = chunk;
    }
    return &o->pool.blocks[o->pool.block_count - 1u][o->pool.block_pos++];
}

static void pool_free(CellPool *p) {
    for (size_t i = 0; i < p->block_count; ++i) free(p->blocks[i]);
    free(p->blocks);
    *p = (CellPool){0};
}

static bool obs_reserve(FastKernel *k, void **ptr, size_t *cap, size_t need, size_t elem) {
    if (need <= *cap) return true;
    size_t n = *cap ? *cap * 2u : 64u;
    while (n < need) n *= 2u;
    void *p = realloc(*ptr, n * elem);
    if (!p) return fk_fail(k, LEAN_RESOURCE, "eval reserve");
    *ptr = p; *cap = n;
    return true;
}

static inline FCell *keep(FCell *v) { if (v) ++v->refs; return v; }

static __attribute__((noinline)) void release_slow(FastEval *o, FCell *v) {
    v->link = NULL;
    while (v) {
        FCell *next = v->link;
        if (v->kind == FC_NUMBER) cetta_big_free(&v->number);
        else if (v->kind != FC_SMALL_NUM) {
            if (v->arg && !--v->arg->refs) { v->arg->link = next; next = v->arg; }
            if (v->rest && !--v->rest->refs) { v->rest->link = next; next = v->rest; }
        }
        v->link = o->available;
        o->available = v;
        v = next;
    }
}

static inline __attribute__((always_inline)) void release(FastEval *o, FCell *v) {
    if (__builtin_expect(!v || --v->refs, 1)) return;
    release_slow(o, v);
}

static inline FCell *make_cell(FastEval *o, FCellKind kind, FExpr term, FCell *arg, FCell *rest) {
    FCell *v = o->available;
    if (v) o->available = v->link;
    else if (fk_tick(o->k)) v = pool_alloc(o);
    if (!v) {
        fk_fail(o->k, LEAN_RESOURCE, "closure");
        release(o, arg);
        release(o, rest);
        return NULL;
    }
    *v = (FCell){.refs = 1, .kind = kind, .term = term, .cell_id = ++o->cells, .arg = arg, .rest = rest};
    return v;
}

static FCell *make_number(FastEval *o) {
    FCell *v = make_cell(o, FC_NUMBER, 0, NULL, NULL);
    if (v) cetta_big_init(&v->number);
    return v;
}

static inline FCell *make_small_num(FastEval *o, uint64_t val) {
    if (val < 256u) {
        if (!o->small_cache[val]) {
            FCell *c = make_cell(o, FC_SMALL_NUM, 0, NULL, NULL);
            if (!c) return NULL;
            c->small_num = val;
            o->small_cache[val] = c;
        }
        return keep(o->small_cache[val]);
    }
    FCell *v = make_cell(o, FC_SMALL_NUM, 0, NULL, NULL);
    if (v) v->small_num = val;
    return v;
}

static inline FCell *make_bool_cell(FastEval *o, bool b) {
    FCell **slot = b ? &o->c_true : &o->c_false;
    if (!*slot) {
        FExpr ce = fk_mk_const(o->k, b ? o->k->n_true : o->k->n_false, NULL, 0, 1);
        *slot = make_cell(o, FC_HEAD, ce, NULL, NULL);
    }
    return keep(*slot);
}

static inline bool is_num_cell(const FCell *v) {
    return v && (v->kind == FC_SMALL_NUM || v->kind == FC_NUMBER);
}

static inline uint32_t list_len(const FCell *list) { return list ? list->length : 0u; }

static inline FCell *cons_c(FastEval *o, FCell *v, FCell *list) {
    FCell *c = make_cell(o, FC_PAIR, 0, v, list);
    if (c) c->length = 1u + list_len(list);
    return c;
}

static inline FCell *skip_c(FCell *list, uint32_t n) {
    while (list && n--) list = list->rest;
    return list;
}

static inline FCell *get_c(FCell *list, uint32_t n) {
    FCell *p = skip_c(list, n);
    return p ? p->arg : NULL;
}

static FCell *prepend_c(FastEval *o, FCell *xs, uint32_t n, FCell *ys) {
    FCell *local[16];
    FCell **items = n <= 16 ? local : malloc((size_t)n * sizeof(FCell *));
    if (!items) { fk_fail(o->k, LEAN_RESOURCE, "arg spine"); release(o, ys); return NULL; }
    for (uint32_t i = 0; i < n; ++i, xs = xs->rest) items[i] = xs->arg;
    while (n && !o->k->status) ys = cons_c(o, keep(items[--n]), ys);
    if (items != local) free(items);
    return ys;
}

/* =========================================================================
 * Mentions & Demand Sharing
 * ========================================================================= */

static bool always_stuck(const FastKernel *k, FExpr t) {
    const FastExpr *nd = fk_node(k, t);
    while (nd->tag == FE_APP) { t = nd->a; nd = fk_node(k, t); }
    if (nd->tag != FE_CONST) return false;
    const FastDecl *d = fk_find_decl(k, nd->a);
    return d && (d->kind == LD_THM || d->kind == LD_OPAQUE || d->kind == LD_AXIOM);
}

static uint64_t mentions_rec(FastEval *o, FExpr t, unsigned depth) {
    FastKernel *k = o->k;
    const FastExpr *nd = fk_node(k, t);
    if (nd->lbb == 0) return 0; /* O(1) fast path via precomputed lbb! */
    if (nd->tag == FE_BVAR) return nd->a < 63 ? (UINT64_C(1) << nd->a) : OBS_MANY;
    uint32_t known = u32map_get(&o->mentions_map, t);
    if (known) return o->masks[known - 1u];
    if (depth == 64 || !fk_tick(k)) return OBS_MANY;
    FastExpr c = *nd;
    uint64_t m = OBS_MANY;
    if (c.tag == FE_APP) {
        m = always_stuck(k, t) ? 0 : (mentions_rec(o, c.a, depth + 1u) | mentions_rec(o, c.b, depth + 1u));
    } else if (c.tag == FE_PROJ) {
        m = mentions_rec(o, c.extra, depth + 1u);
    } else if (c.tag == FE_LAM) {
        m = mentions_rec(o, c.b, depth + 1u);
        m = (m & OBS_MANY) | ((m & ~OBS_MANY) >> 1);
    } else if (c.tag == FE_LET) {
        m = mentions_rec(o, c.extra, depth + 1u);
        m = (m & OBS_MANY) | ((m & ~OBS_MANY) >> 1);
        m |= mentions_rec(o, c.b, depth + 1u);
    }
    if (!obs_reserve(k, (void **)&o->masks, &o->mask_cap, o->mask_count + 1u, sizeof(uint64_t))) return OBS_MANY;
    o->masks[o->mask_count++] = m;
    return u32map_put(k, &o->mentions_map, t, (uint32_t)o->mask_count) ? m : OBS_MANY;
}

static uint64_t cell_identity(FCell *v) {
    int64_t n;
    while (v && v->kind == FC_READY) v = v->arg;
    if (!v || v->kind == FC_UNKNOWN) return 0;
    if (v->kind == FC_SMALL_NUM)
        return v->small_num <= (uint64_t)(INT64_MAX / 4) ? ((v->small_num << 2) | 1u) : (uint64_t)(uintptr_t)v;
    if (v->kind == FC_NUMBER && cetta_big_fits_i64(&v->number, &n) && n >= 0 && n <= INT64_MAX / 4)
        return ((uint64_t)n << 2) | 1u;
    if (v->kind == FC_HEAD && !v->arg) return ((uint64_t)v->term << 2) | 2u;
    return (uint64_t)(uintptr_t)v;
}

static FCell *owned_cell(uint64_t key) { return (key & 3u) ? NULL : (FCell *)(uintptr_t)key; }

static void forget_demand(FastEval *o, FDemand *d) {
    for (uint32_t i = 0; i < d->n; ++i) release(o, owned_cell(d->key[i]));
    release(o, d->value);
    d->code = 0; d->n = 0; d->value = NULL;
}

static void remember_demand(FastEval *o, FDemand *d, const FDemand *other) {
    for (uint32_t i = 0; i < other->n; ++i) keep(owned_cell(other->key[i]));
    keep(other->value);
    forget_demand(o, d);
    d->code = other->code;
    d->n = other->n;
    d->value = other->value;
    for (uint32_t i = 0; i < other->n; ++i) d->key[i] = other->key[i];
}

static inline bool same_demand(const FDemand *d, const FDemand *e) {
    if (!d->value || d->code != e->code || d->n != e->n) return false;
    for (uint32_t i = 0; i < d->n; ++i)
        if (d->key[i] != e->key[i]) return false;
    return true;
}

static void forget_all_demands(FastEval *o) {
    while (o->place_count) forget_demand(o, &o->place[--o->place_count].last);
    for (size_t i = 0; i < o->call_cap; ++i) forget_demand(o, &o->calls[i]);
    free(o->calls); o->calls = NULL;
    free(o->marks); o->marks = NULL;
    o->call_cap = o->call_count = 0;
    u32map_free(&o->places_map);
    if (o->reach_cache) memset(o->reach_cache, 0, OBS_HEAD_SLOTS * sizeof(FReach));
}

static bool find_place(FastEval *o, FReach *r, FExpr code) {
    uint64_t m = mentions_rec(o, code, 0);
    *r = (FReach){.code = code, .place = 0, .mentions = __builtin_popcountll(m) > OBS_MENTIONED ? OBS_MANY : m};
    if (r->mentions & OBS_MANY) return true;
    r->place = u32map_get(&o->places_map, code);
    if (r->place) return true;
    if (o->place_count == OBS_PLACES) {
        FReach same = *r;
        forget_all_demands(o);
        *r = same;
    }
    if (!obs_reserve(o->k, (void **)&o->place, &o->place_cap, o->place_count + 1u, sizeof(FPlace)) ||
        !u32map_put(o->k, &o->places_map, code, (uint32_t)o->place_count + 1u)) return false;
    o->place[o->place_count] = (FPlace){0};
    r->place = (uint32_t)++o->place_count;
    return true;
}

static uint64_t call_hash(const FDemand *d) {
    uint64_t h = d->code;
    for (uint32_t i = 0; i < d->n; ++i) {
        FCell *v = owned_cell(d->key[i]);
        h = (h ^ (v ? ((uint64_t)v->cell_id << 2) : d->key[i])) * UINT64_C(0x9e3779b97f4a7c15);
        h ^= h >> 29;
    }
    return h ^ (h >> 32);
}

static bool is_marked(FastEval *o, uint64_t h) {
    if (!o->marks) o->marks = calloc(OBS_MARKS, sizeof(uint32_t));
    if (!o->marks) return false;
    uint32_t *mark = &o->marks[h % OBS_MARKS], sign = (uint32_t)(h >> 32) | 1u;
    if (*mark == sign) return true;
    *mark = sign;
    return false;
}

static void remember_call(FastEval *o, const FDemand *d, uint64_t h) {
    if (o->call_count >= o->call_cap / 2u && o->call_cap < OBS_LARGEST_CALLS) {
        size_t cap = o->call_cap ? o->call_cap * 2u : OBS_FIRST_CALLS;
        FDemand *nc = calloc(cap, sizeof(FDemand));
        if (nc) {
            o->call_count = 0;
            for (size_t i = 0; i < o->call_cap; ++i) {
                FDemand *old = &o->calls[i];
                if (!old->value) continue;
                FDemand *slot = &nc[call_hash(old) & (cap - 1u)];
                if (slot->value) forget_demand(o, slot);
                else ++o->call_count;
                *slot = *old;
            }
            free(o->calls);
            o->calls = nc; o->call_cap = cap;
        }
    }
    if (!o->calls) return;
    FDemand *slot = &o->calls[h & (o->call_cap - 1u)];
    o->call_count += !slot->value;
    remember_demand(o, slot, d);
}

static __attribute__((noinline)) FCell *shared_cell_env(FastEval *o, FPlace *p, FExpr code, FCell *env, uint64_t m) {
    FDemand d;
    d.code = code;
    uint32_t n = 0;
    FCell *cur = env;
    uint32_t cur_i = 0;
    for (; m; m &= m - 1u) {
        uint32_t bit = (uint32_t)__builtin_ctzll(m);
        while (cur && cur_i < bit) { cur = cur->rest; ++cur_i; }
        d.key[n++] = cell_identity(cur ? cur->arg : NULL);
    }
    d.n = n;
    if (same_demand(&p->last, &d)) return keep(p->last.value);
    bool search = p->tries < OBS_TRIES;
    uint64_t h = search ? call_hash(&d) : 0;
    if (search) {
        FDemand *call = o->calls ? &o->calls[h & (o->call_cap - 1u)] : NULL;
        if (call && same_demand(call, &d)) {
            p->tries -= p->tries < OBS_RETURN ? p->tries : OBS_RETURN;
            remember_demand(o, &p->last, call);
            return keep(call->value);
        }
        ++p->tries;
    }
    d.value = always_stuck(o->k, code) ? keep(o->neutral)
            : make_cell(o, fk_node(o->k, code)->tag == FE_LAM ? FC_FUNCTION : FC_DELAYED,
                        code, keep(env), NULL);
    if (!d.value) return NULL;
    if (search && is_marked(o, h)) remember_call(o, &d, h);
    remember_demand(o, &p->last, &d);
    return d.value;
}

static FCell *shared_cell(FastEval *o, FExpr code, FCell *env) {
    FReach *r = &o->reach_cache[code & (OBS_HEAD_SLOTS - 1u)];
    if (r->code != code && !find_place(o, r, code)) { *r = (FReach){0}; return NULL; }
    uint64_t m = r->mentions;
    if (m & OBS_MANY) return NULL;
    FPlace *p = &o->place[r->place - 1u];
    if (!m) {
        if (p->last.value && p->last.code == code && p->last.n == 0u)
            return keep(p->last.value);
        FCell *v = always_stuck(o->k, code) ? keep(o->neutral)
                 : make_cell(o, fk_node(o->k, code)->tag == FE_LAM ? FC_FUNCTION : FC_DELAYED,
                             code, NULL, NULL);
        if (!v) return NULL;
        forget_demand(o, &p->last);
        p->last.code = code;
        p->last.n = 0u;
        p->last.value = keep(v);
        return v;
    }
    return shared_cell_env(o, p, code, env, m);
}

/* =========================================================================
 * Core Lazy Evaluator
 * ========================================================================= */

static FCell *evaluate(FastEval *o, FExpr code, FCell *scope, FCell *args);

static FCell *fvar_cell(FastEval *o, uint32_t fv) {
    FastKernel *k = o->k;
    if (fv >= k->next_fvar || !k->lctx[fv].val) return keep(o->neutral);
    if (fv >= o->fvar_cap) {
        size_t old_cap = o->fvar_cap;
        if (!obs_reserve(k, (void **)&o->fvar_cells, &o->fvar_cap, (size_t)fv + 1u, sizeof(FCell *)))
            return NULL;
        memset(o->fvar_cells + old_cap, 0, (o->fvar_cap - old_cap) * sizeof(FCell *));
    }
    if (!o->fvar_cells[fv]) {
        o->fvar_cells[fv] = make_cell(o, FC_DELAYED, k->lctx[fv].val, NULL, NULL);
    }
    return keep(o->fvar_cells[fv]);
}

static inline FCell *delay_c(FastEval *o, FExpr code, FCell *env) {
    const FastExpr *nd = fk_node(o->k, code);
    switch ((FExprTag)nd->tag) {
    case FE_BVAR: {
        FCell *v = get_c(env, nd->a);
        return keep(v ? v : o->neutral);
    }
    case FE_FVAR:
        return fvar_cell(o, nd->a);
    case FE_SORT:
    case FE_PI:
        return keep(o->neutral);
    case FE_APP:
        if (o->reach_cache) { FCell *v = shared_cell(o, code, env); if (v) return v; }
        break;
    case FE_LAM:
        if (o->reach_cache) { FCell *v = shared_cell(o, code, env); if (v) return v; }
        return make_cell(o, FC_FUNCTION, code, keep(env), NULL);
    case FE_NAT:
        if (o->naturals && (nd->flags & FE_F_SMALL_NAT))
            return make_small_num(o, nd->a);
        env = NULL;
        if (o->reach_cache) { FCell *v = shared_cell(o, code, NULL); if (v) return v; }
        break;
    case FE_CONST:
        if (nd->extra == 0u) {
            if (o->naturals && nd->a == o->k->n_nat_zero) return keep(o->zero);
            if (nd->a == o->k->n_true) return make_bool_cell(o, true);
            if (nd->a == o->k->n_false) return make_bool_cell(o, false);
        }
        env = NULL;
        if (o->reach_cache) { FCell *v = shared_cell(o, code, NULL); if (v) return v; }
        break;
    case FE_STR:
    case FE_BYTES:
        env = NULL;
        if (o->reach_cache) { FCell *v = shared_cell(o, code, NULL); if (v) return v; }
        break;
    default:
        break;
    }
    return make_cell(o, FC_DELAYED, code, keep(env), NULL);
}

static FCell *force_c(FastEval *o, FCell *v) {
    if (!v || o->k->status || v->kind == FC_UNKNOWN || v->kind == FC_BUSY) return NULL;
    if (v->kind == FC_READY) return keep(v->arg);
    if (v->kind != FC_DELAYED) return keep(v);
    if (!fk_tick(o->k)) return NULL;
    v->kind = FC_BUSY;
    FCell *scope = v->arg;
    v->arg = NULL;
    v->arg = evaluate(o, v->term, scope, NULL);
    v->kind = FC_READY;
    return keep(v->arg);
}

static FCell *global_value(FastEval *o, uint32_t key, FExpr body) {
    uint32_t i = u32map_get(&o->demanded, key);
    if (!i) {
        size_t count = o->demanded.used;
        if (!obs_reserve(o->k, (void **)&o->definitions, &o->def_cap, count + 1u, sizeof(FCell *)))
            return NULL;
        i = (uint32_t)count + 1u;
        if (!u32map_put(o->k, &o->demanded, key, i)) return NULL;
        o->definitions[count] = delay_c(o, body, NULL);
    }
    return force_c(o, o->definitions[i - 1u]);
}

static FCell *compact_num(FastEval *o, FCell *v) {
    FastKernel *k = o->k;
    if (!v || v->kind != FC_HEAD || !o->naturals) return v;
    int64_t extra = 0;
    while (v && v->kind == FC_HEAD && list_len(v->arg) == 1) {
        const FastExpr *nh = fk_node(k, v->term);
        if (nh->tag != FE_CONST || nh->extra != 0 || nh->a != k->n_nat_succ) break;
        if (extra == INT64_MAX || !fk_tick(k)) {
            release(o, v);
            fk_fail(k, LEAN_RESOURCE, "successor chain");
            return NULL;
        }
        ++extra;
        FCell *prev = force_c(o, v->arg->arg);
        release(o, v);
        v = prev;
    }
    if (!extra || !v) return v;
    if (v->kind == FC_SMALL_NUM) {
        uint64_t cur = v->small_num;
        release(o, v);
        if ((uint64_t)extra <= (uint64_t)INT64_MAX - cur)
            return make_small_num(o, cur + (uint64_t)extra);
        FCell *sum = make_number(o);
        CettaBigInteger tmp; cetta_big_init(&tmp);
        if (!sum || !cetta_big_set_i64(&sum->number, (int64_t)cur) ||
            !cetta_big_set_i64(&tmp, extra) ||
            !cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &sum->number, &sum->number, &tmp)) {
            cetta_big_free(&tmp);
            release(o, sum);
            fk_fail(k, LEAN_RESOURCE, "successor sum");
            return NULL;
        }
        cetta_big_free(&tmp);
        return sum;
    }
    FCell *sum = v->kind == FC_NUMBER ? make_number(o) : NULL;
    if (sum && (!cetta_big_set_i64(&sum->number, extra) ||
                !cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &sum->number, &sum->number, &v->number))) {
        release(o, sum);
        sum = NULL;
        fk_fail(k, LEAN_RESOURCE, "successor sum");
    }
    release(o, v);
    return sum;
}

static bool try_small_pow(uint64_t base, uint64_t exp, uint64_t *out) {
    if (exp == 0) { *out = 1u; return true; }
    if (base <= 1u) { *out = base; return true; }
    uint64_t acc = 1u, b = base;
    while (exp) {
        if (exp & 1u) {
            if (acc > (uint64_t)INT64_MAX / b) return false;
            acc *= b;
        }
        exp >>= 1u;
        if (exp) {
            if (b > (uint64_t)INT64_MAX / b) return false;
            b *= b;
        }
    }
    *out = acc;
    return true;
}

static FCell *calculate_op(FastEval *o, const FastDecl *d, FCell *args) {
    FastKernel *k = o->k;
    FCell *rhs = args->rest ? compact_num(o, force_c(o, args->rest->arg)) : keep(o->zero);
    if (args->rest && rhs && rhs->kind == FC_SMALL_NUM && rhs->small_num == 0) {
        if (d->arithmetic == MUL || d->arithmetic == DIV) return rhs;
        if (d->arithmetic == POW) { release(o, rhs); return make_small_num(o, 1u); }
    }
    FCell *lhs = is_num_cell(rhs) ? compact_num(o, force_c(o, args->arg)) : NULL;
    FCell *res = NULL;
    if (!d->radix_kind && lhs && lhs->kind == FC_SMALL_NUM && rhs->kind == FC_SMALL_NUM) {
        uint64_t a = lhs->small_num, b = rhs->small_num, out = 0;
        bool fast_ok = true;
        switch (d->arithmetic) {
        case PRED: out = a ? a - 1u : 0u; break;
        case ADD:  if (a <= (uint64_t)INT64_MAX - b) out = a + b; else fast_ok = false; break;
        case SUB:  out = a > b ? a - b : 0u; break;
        case MUL:  if (a == 0 || b == 0) out = 0; else if (a <= (uint64_t)INT64_MAX / b) out = a * b; else fast_ok = false; break;
        case DIV:  out = b ? a / b : 0u; break;
        case MOD:
        case MOD_CORE: out = b ? a % b : a; break;
        case BEQ:  res = make_bool_cell(o, a == b); release(o, lhs); release(o, rhs); return res;
        case BLE:  res = make_bool_cell(o, a <= b); release(o, lhs); release(o, rhs); return res;
        case LAND: out = a & b; break;
        case LOR:  out = a | b; break;
        case XOR:  out = a ^ b; break;
        case SHR:  out = (b >= 63u) ? 0u : (a >> b); break;
        case SHL:  if (a == 0) out = 0; else if (b < 63u && a <= ((uint64_t)INT64_MAX >> b)) out = a << b; else fast_ok = false; break;
        case LOG2: out = a <= 1u ? 0u : (uint64_t)(63 - __builtin_clzll(a)); break;
        case GCD:  { uint64_t x = a, y = b; while (y) { uint64_t t = x % y; x = y; y = t; } out = x; break; }
        case POW:  fast_ok = try_small_pow(a, b, &out); break;
        default:   fast_ok = false; break;
        }
        if (fast_ok) {
            release(o, lhs);
            release(o, rhs);
            return make_small_num(o, out);
        }
    }
    if (is_num_cell(lhs) && is_num_cell(rhs)) {
        CettaBigInteger la_tmp, rb_tmp;
        const CettaBigInteger *la = &lhs->number, *rb = &rhs->number;
        bool init_la = (lhs->kind == FC_SMALL_NUM), init_rb = (rhs->kind == FC_SMALL_NUM);
        if (init_la) { cetta_big_init(&la_tmp); cetta_big_set_i64(&la_tmp, (int64_t)lhs->small_num); la = &la_tmp; }
        if (init_rb) { cetta_big_init(&rb_tmp); cetta_big_set_i64(&rb_tmp, (int64_t)rhs->small_num); rb = &rb_tmp; }
        res = make_number(o);
        FName bnm = 0;
        if (res && !fk_compute_nat(k, d->arithmetic, d->radix_kind, d->radix_val, la, rb, &res->number, &bnm)) {
            release(o, res);
            res = NULL;
        } else if (res && bnm) {
            release(o, res);
            res = make_bool_cell(o, bnm == k->n_true);
        } else if (res) {
            int64_t iv;
            if (cetta_big_fits_i64(&res->number, &iv) && iv >= 0) {
                release(o, res);
                res = make_small_num(o, (uint64_t)iv);
            }
        }
        if (init_la) cetta_big_free(&la_tmp);
        if (init_rb) cetta_big_free(&rb_tmp);
    }
    release(o, lhs);
    release(o, rhs);
    return res;
}

static bool cons_cell_e(const FastKernel *k, FExpr x, FName ctor) {
    for (unsigned j = 0; j < 3; ++j) {
        const FastExpr *nx = fk_node(k, x);
        if (nx->tag != FE_APP) return false;
        x = nx->a;
    }
    const FastExpr *nh = fk_node(k, x);
    return nh->tag == FE_CONST && nh->a == ctor;
}

static FExpr at_position(FastEval *o, FExpr root, FName ctor, uint32_t n) {
    FastKernel *k = o->k;
    if (!cons_cell_e(k, root, ctor)) return 0;
    FExpr node = root;
    if (n) {
        uint64_t frontier = ((uint64_t)root << 32) | UINT32_MAX;
        uint32_t i = u64map_get(&o->positions, frontier);
        if (i) node = u64map_get(&o->positions, ((uint64_t)root << 32) | (i < n ? i : n));
        if (i < n) {
            while (i < n) {
                if (!fk_tick(k)) return 0;
                node = fk_node(k, node)->b;
                if (!cons_cell_e(k, node, ctor)) return 0;
                if (!u64map_put(k, &o->positions, ((uint64_t)root << 32) | ++i, node)) return 0;
            }
            if (!u64map_put(k, &o->positions, frontier, i)) return 0;
        }
    }
    return fk_node(k, fk_node(k, node)->a)->b;
}

static FCell *lookup_op(FastEval *o, const FastDecl *d, FCell *args) {
    FCell *root = get_c(args, d->lookup_arity - 2u);
    if (!root || root->kind != FC_DELAYED || !cons_cell_e(o->k, root->term, d->lookup_ctor)) return NULL;
    FCell *idx = compact_num(o, force_c(o, get_c(args, d->lookup_arity - 1u)));
    int64_t n = 0;
    bool known = false;
    if (idx && idx->kind == FC_SMALL_NUM) {
        known = idx->small_num < UINT32_MAX;
        n = (int64_t)idx->small_num;
    } else if (idx && idx->kind == FC_NUMBER) {
        known = cetta_big_fits_i64(&idx->number, &n);
    }
    release(o, idx);
    if (!known || n < 0 || n >= UINT32_MAX || root->kind != FC_DELAYED) return NULL;
    FExpr item = at_position(o, root->term, d->lookup_ctor, (uint32_t)n);
    if (!item) return NULL;
    FCell *v = delay_c(o, item, root->arg);
    FCell *res = force_c(o, v);
    release(o, v);
    return res;
}

static bool same_data(FastEval *o, FCell *a, FCell *b);

static bool diagonal_eq(FastEval *o, const FastDecl *rec, FCell *args) {
    FastKernel *k = o->k;
    if (k->status || rec->family != k->n_eq || !rec->singleton || rec->num_params != 2 ||
        rec->indices != 1 || rec->motives != 1 || rec->minors != 1 ||
        rec->rule_count != 1 || rec->rules[0].fields) return false;
    if (!o->equality) o->equality = fk_equality_installed(k);
    if (!o->equality) return false;
    FCell *ty = force_c(o, get_c(args, 0));
    bool proofs = ty && ty->kind == FC_PROPOSITION;
    release(o, ty);
    return proofs || same_data(o, get_c(args, 1), get_c(args, 4));
}

static __attribute__((noinline)) FExpr body_at_raw(FastKernel *k, const FastDecl *d, uint32_t lv_b, uint32_t uc, FExpr body) {
    if (k->version->evaluates_proof_major || !uc || !(fk_node(k, body)->flags & FE_F_HAS_PARAM)) return body;
    FLevel ibuf = lv_b;
    const FLevel *us_in = (uc == 1u) ? &ibuf : fk_fl_ptr(k, lv_b);
    FLevel uloc[16];
    FLevel *us = uc <= 16 ? uloc : malloc((size_t)uc * sizeof(FLevel));
    if (uc > 16 && !us) { fk_fail(k, LEAN_RESOURCE, "obs levels"); return 0; }
    memcpy(us, us_in, (size_t)uc * sizeof(FLevel));
    FExpr out = fk_inst_levels(k, body, &k->fn_pool[d->params_off], us, uc);
    if (us != uloc) free(us);
    return out;
}

typedef struct { FExpr code; FCell *args; } ElimRes;

static __attribute__((noinline)) ElimRes eliminate_rec(FastEval *o, const FastDecl *d, uint32_t lv_b, uint32_t uc, FCell *args) {
    FastKernel *k = o->k;
    if (!fk_rec_computes(k, d)) return (ElimRes){0, args};
    FLevel ibuf = lv_b;
    const FLevel *us = (uc == 0u) ? NULL : ((uc == 1u) ? &ibuf : fk_fl_ptr(k, lv_b));
    uint32_t fixed = d->num_params + d->motives + d->minors;
    uint32_t major = fixed + d->indices;
    bool demand = k->version->evaluates_proof_major ||
                  fk_data_family(k, fk_find_decl(k, k->fn_pool[d->members_off]));
    if (!demand) {
        FLevel ml = fk_major_level(k, d, us, uc);
        demand = (ml != UINT32_MAX) && fk_lvl_is_pos(k, ml);
    }
    FCell *v = demand ? force_c(o, get_c(args, major)) : NULL, *fields = NULL;
    FExpr code = 0;
    const FastEquation *eq = NULL;
    if (!v) {
        if (!diagonal_eq(o, d, args)) return (ElimRes){0, args};
        eq = d->rules;
    } else if (v->kind == FC_HEAD) {
        const FastExpr *nv = fk_node(k, v->term);
        eq = (nv->tag == FE_CONST) ? fk_find_rec_rule(d, nv->a) : NULL;
        uint32_t n = list_len(v->arg);
        if (!eq || n < eq->fields) goto done;
        fields = keep(skip_c(v->arg, n - eq->fields));
    } else if (v->kind == FC_SMALL_NUM && d->family == k->n_nat) {
        FName ctor = k->n_nat_zero;
        if (v->small_num) {
            ctor = k->n_nat_succ;
            FCell *prev = make_small_num(o, v->small_num - 1u);
            if (!prev) goto done;
            fields = cons_c(o, prev, NULL);
        }
        eq = fk_find_rec_rule(d, ctor);
    } else if (v->kind == FC_NUMBER && d->family == k->n_nat) {
        FName ctor = k->n_nat_zero;
        if (cetta_big_sign(&v->number)) {
            ctor = k->n_nat_succ;
            FCell *prev = make_number(o);
            CettaBigInteger z; cetta_big_init(&z);
            FName bnm = 0;
            bool ok_p = prev && fk_compute_nat(k, PRED, 0, 0, &v->number, &z, &prev->number, &bnm);
            cetta_big_free(&z);
            if (!ok_p) { release(o, prev); goto done; }
            int64_t iv;
            if (cetta_big_fits_i64(&prev->number, &iv) && iv >= 0) {
                release(o, prev);
                prev = make_small_num(o, (uint64_t)iv);
                if (!prev) goto done;
            }
            fields = cons_c(o, prev, NULL);
        }
        eq = fk_find_rec_rule(d, ctor);
    } else goto done;
    if (eq && eq->fields == list_len(fields)) {
        FCell *tail = keep(skip_c(args, major + 1u));
        if (fields) tail = prepend_c(o, fields, eq->fields, tail);
        FCell *nargs = prepend_c(o, args, fixed, tail);
        release(o, args);
        args = nargs;
        code = body_at_raw(k, d, lv_b, uc, eq->value);
    }
done:
    release(o, fields);
    release(o, v);
    return (ElimRes){code, args};
}

static __attribute__((noinline)) FCell *eval_big_nat(FastEval *o, FExpr code, uint32_t big_idx) {
    FastKernel *k = o->k;
    int64_t iv;
    if (cetta_big_fits_i64(fk_big_ptr(k, big_idx), &iv) && iv >= 0)
        return make_small_num(o, (uint64_t)iv);
    FCell *v = make_number(o);
    if (v && !fk_decode_nat(k, code, &v->number)) { release(o, v); return NULL; }
    return v;
}

static FCell *evaluate(FastEval *o, FExpr code, FCell *scope, FCell *args) {
    FastKernel *k = o->k;
    FCell *v = NULL;
    while (code && !k->status) {
        if (!(++o->reductions & 63u) && !fk_tick(k)) break;
        if (o->reductions == OBS_SMALL_EVAL && !o->reach_cache)
            o->reach_cache = calloc(OBS_HEAD_SLOTS, sizeof(FReach));
        const FastExpr *np = fk_node(k, code);
        if (np->tag == FE_APP) {
            do {
                FExpr fn = np->a;
                args = cons_c(o, delay_c(o, np->b, scope), args);
                code = fn;
                np = fk_node(k, code);
            } while (np->tag == FE_APP && !k->status);
            if (k->status) break;
        }
        FastExpr nd = *np;
        switch ((FExprTag)nd.tag) {
        case FE_APP:
            continue;
        case FE_LAM: {
            while (args && !k->status) {
                FCell *rest = args->rest;
                if (args->refs == 1) {
                    args->rest = scope;
                    args->length = 1u + list_len(scope);
                    scope = args;
                } else {
                    scope = cons_c(o, keep(args->arg), scope);
                    keep(rest);
                    release(o, args);
                }
                args = rest;
                code = nd.b;
                const FastExpr *next = fk_node(k, code);
                if (next->tag != FE_LAM) goto next_eval;
                nd = *next;
            }
            if (!args && !k->status) {
                v = make_cell(o, FC_FUNCTION, code, scope, NULL);
                scope = NULL;
                goto done;
            }
            next_eval:
            continue;
        }
        case FE_LET:
            scope = cons_c(o, delay_c(o, nd.b, scope), scope);
            code = nd.extra;
            continue;
        case FE_BVAR:
            v = force_c(o, get_c(scope, nd.a));
            break;
        case FE_FVAR: {
            FCell *fv = fvar_cell(o, nd.a);
            v = force_c(o, fv);
            release(o, fv);
            break;
        }
        case FE_PROJ: {
            FCell *obj = delay_c(o, nd.extra, scope);
            FCell *val = force_c(o, obj);
            release(o, obj);
            const FastDecl *ctor = (val && val->kind == FC_HEAD && fk_node(k, val->term)->tag == FE_CONST)
                                 ? fk_find_decl(k, fk_node(k, val->term)->a) : NULL;
            uint32_t i = nd.b;
            if (ctor && ctor->kind == LD_CTOR && ctor->family == nd.a && i < ctor->fields &&
                list_len(val->arg) == ctor->num_params + ctor->fields)
                v = force_c(o, get_c(val->arg, ctor->num_params + i));
            release(o, val);
            break;
        }
        case FE_STR:
        case FE_BYTES:
            if (args) goto done;
            code = fk_natural_reduce(k, code, true);
            continue;
        case FE_NAT:
            if (args || !o->naturals) goto done;
            v = (nd.flags & FE_F_SMALL_NAT) ? make_small_num(o, nd.a) : eval_big_nat(o, code, nd.a);
            goto done;
        case FE_CONST: {
            const FastDecl *d = fk_find_decl(k, nd.a);
            if (!d || nd.extra != d->params_count) goto done;
            FName a = d->name;
            release(o, scope);
            scope = NULL;
            uint32_t n = list_len(args);
            if (o->naturals && a == k->n_nat_zero && !args) {
                v = keep(o->zero);
                goto done;
            }
            if (d->arithmetic && fk_natural_operation(k, d, n)) {
                v = calculate_op(o, d, args);
                goto done;
            }
            if (d->kind == LD_DEF) {
                uint32_t arity = d->arithmetic ? lean_arithmetic_arity(d->arithmetic) : d->lookup_arity;
                if (n < arity) {
                    v = make_cell(o, FC_HEAD, code, args, NULL);
                    args = NULL;
                    goto done;
                }
                if (d->lookup_ctor && n == d->lookup_arity) {
                    v = lookup_op(o, d, args);
                    if (v) goto done;
                }
                FExpr body = (nd.extra == 0u || k->version->evaluates_proof_major ||
                              !(fk_node(k, d->value)->flags & FE_F_HAS_PARAM))
                           ? d->value
                           : body_at_raw(k, d, nd.b, nd.extra, d->value);
                if (!body) goto done;
                if (args || fk_node(k, body)->tag == FE_LAM) {
                    code = body;
                    continue;
                }
                uint32_t gkey = k->version->evaluates_proof_major ? (d->name | 0x80000000u) : code;
                v = global_value(o, gkey, body);
                break;
            }
            if (d->kind == LD_REC && n > d->num_params + d->motives + d->minors + d->indices) {
                ElimRes er = eliminate_rec(o, d, nd.b, nd.extra, args);
                code = er.code;
                args = er.args;
                continue;
            }
            if (!k->strat.emit_trace && d->kind == LD_QUOT && ((d->ordinal == 2 && n >= 6) || (d->ordinal == 3 && n >= 5))) {
                uint32_t qarity = (d->ordinal == 2) ? 6u : 5u;
                FCell *qv = force_c(o, get_c(args, qarity - 1u));
                if (qv && qv->kind == FC_HEAD && list_len(qv->arg) == 3 &&
                    fk_node(k, qv->term)->tag == FE_CONST && fk_node(k, qv->term)->a == k->n_quot[1]) {
                    FCell *fn = keep(get_c(args, 3));
                    FCell *x = keep(get_c(qv->arg, 2));
                    FCell *tail = keep(skip_c(args, qarity));
                    release(o, qv);
                    release(o, args);
                    args = cons_c(o, x, tail);
                    v = force_c(o, fn);
                    release(o, fn);
                    break;
                }
                release(o, qv);
                goto done;
            }
            if (d->kind == LD_FAMILY && n == d->num_params + d->indices) {
                if (fk_lvl_eq(k, d->level, 0)) v = make_cell(o, FC_PROPOSITION, code, NULL, NULL);
                goto done;
            }
            if (d->kind != LD_CTOR && d->kind != LD_REC && (k->strat.emit_trace || !(d->kind == LD_QUOT && d->ordinal == 1))) goto done;
            v = make_cell(o, FC_HEAD, code, args, NULL);
            args = NULL;
            goto done;
        }
        default:
            goto done;
        }
        if (!v || !args) break;
        release(o, scope);
        scope = NULL;
        code = v->term;
        if (v->kind == FC_FUNCTION) scope = keep(v->arg);
        else if (v->kind == FC_HEAD) args = prepend_c(o, v->arg, list_len(v->arg), args);
        else code = 0;
        release(o, v);
        v = NULL;
    }
done:
    release(o, scope);
    release(o, args);
    return v;
}

static bool same_data(FastEval *o, FCell *a, FCell *b) {
    FastKernel *k = o->k;
    if (!fk_tick(k)) return false;
    FCell *x = compact_num(o, force_c(o, a)), *y = x ? compact_num(o, force_c(o, b)) : NULL;
    bool eq = false;
    if (!x || !y || x->kind != y->kind) goto done;
    if (x->kind == FC_SMALL_NUM) { eq = (x->small_num == y->small_num); goto done; }
    if (x->kind == FC_NUMBER) { eq = (cetta_big_cmp(&x->number, &y->number) == 0); goto done; }
    if (x->kind != FC_HEAD) goto done;
    const FastExpr *nx = fk_node(k, x->term), *ny = fk_node(k, y->term);
    if (nx->tag != FE_CONST || ny->tag != FE_CONST || nx->a != ny->a) goto done;
    const FastDecl *ctor = fk_find_decl(k, nx->a);
    if (!k->strat.emit_trace && ctor && ctor->kind == LD_QUOT && ctor->ordinal == 1 &&
        list_len(x->arg) == 3 && list_len(y->arg) == 3) {
        eq = same_data(o, get_c(x->arg, 2), get_c(y->arg, 2));
        goto done;
    }
    if (!ctor || ctor->kind != LD_CTOR || list_len(x->arg) != ctor->num_params + ctor->fields ||
        list_len(x->arg) != list_len(y->arg) || ctor->field_lvls_count != ctor->fields ||
        !fk_data_family(k, fk_find_decl(k, ctor->family))) goto done;
    FCell *l = skip_c(x->arg, ctor->num_params), *r = skip_c(y->arg, ctor->num_params);
    for (uint32_t i = 0; i < ctor->fields; ++i, l = l->rest, r = r->rest) {
        if (k->fl_pool[ctor->field_lvls_off + i] != 0 && !same_data(o, l->arg, r->arg)) goto done;
    }
    eq = true;
done:
    release(o, x);
    release(o, y);
    return eq;
}

static FastEval *get_eval(FastKernel *k) {
    if (k->status) return NULL;
    if (k->eval) return k->eval;
    FastEval *o = calloc(1, sizeof(FastEval));
    if (!o) { fk_fail(k, LEAN_RESOURCE, "eval state"); return NULL; }
    k->eval = o;
    o->k = k;
    o->zero = make_small_num(o, 0);
    o->neutral = make_cell(o, FC_UNKNOWN, 0, NULL, NULL);
    o->naturals = fk_literal_type(k, fk_mk_nat_u32(k, 0, 1)) != 0;
    if (!k->status) return o;
    fk_end_eval(k);
    return NULL;
}

void fk_end_eval(FastKernel *k) {
    FastEval *o = k->eval;
    if (!o) return;
    k->eval = NULL;
    forget_all_demands(o);
    free(o->reach_cache);
    release(o, o->neutral);
    release(o, o->zero);
    release(o, o->c_true);
    release(o, o->c_false);
    for (unsigned i = 0; i < 256u; ++i) release(o, o->small_cache[i]);
    for (size_t i = 0; i < o->demanded.used; ++i) release(o, o->definitions[i]);
    for (size_t i = 0; i < o->fvar_cap; ++i) release(o, o->fvar_cells[i]);
    u32map_free(&o->demanded);
    u32map_free(&o->mentions_map);
    u32map_free(&o->places_map);
    u64map_free(&o->positions);
    free(o->masks);
    free(o->place);
    free(o->definitions);
    free(o->fvar_cells);
    pool_free(&o->pool);
    free(o);
}

static FExpr small_num_to_fexpr(FastKernel *k, uint64_t val) {
    if (val <= UINT32_MAX) return fk_mk_nat_u32(k, (uint32_t)val, 1);
    CettaBigInteger tmp; cetta_big_init(&tmp);
    FExpr out = cetta_big_set_i64(&tmp, (int64_t)val) ? fk_mk_nat_big(k, &tmp, 1) : 0;
    cetta_big_free(&tmp);
    return out;
}

static FExpr observe_eval(FastKernel *k, FExpr expr, bool numeric, FExpr literal) {
    FastEval *o = get_eval(k);
    if (!o) return 0;
    FCell *v = evaluate(o, expr, NULL, NULL);
    if (numeric) v = compact_num(o, v);
    FExpr ans = 0;
    if (v && numeric && v->kind == FC_SMALL_NUM && !literal) {
        ans = small_num_to_fexpr(k, v->small_num);
    } else if (v && literal && v->kind == FC_SMALL_NUM) {
        const FastExpr *nl = fk_node(k, literal);
        if (nl->tag == FE_NAT && (nl->flags & FE_F_SMALL_NAT)) {
            ans = (v->small_num == (uint64_t)nl->a) ? literal : small_num_to_fexpr(k, v->small_num);
        } else {
            CettaBigInteger target; cetta_big_init(&target);
            int64_t iv;
            if (fk_decode_nat(k, literal, &target)) {
                bool eq = cetta_big_fits_i64(&target, &iv) && iv >= 0 && (uint64_t)iv == v->small_num;
                ans = eq ? literal : small_num_to_fexpr(k, v->small_num);
            }
            cetta_big_free(&target);
        }
    } else if (v && numeric && v->kind == FC_NUMBER && !literal) {
        ans = fk_mk_nat_big(k, &v->number, 1);
    } else if (v && literal && v->kind == FC_NUMBER) {
        CettaBigInteger target;
        cetta_big_init(&target);
        if (fk_decode_nat(k, literal, &target))
            ans = cetta_big_cmp(&v->number, &target) ? fk_mk_nat_big(k, &v->number, 1) : literal;
        cetta_big_free(&target);
    } else if (v && !numeric && v->kind == FC_HEAD && !v->arg) {
        const FastExpr *nv = fk_node(k, v->term);
        if (nv->tag == FE_CONST && nv->extra == 0 && (nv->a == k->n_true || nv->a == k->n_false))
            ans = fk_mk_const(k, nv->a, NULL, 0, 1);
    }
    release(o, v);
    if (!k->status) return ans;
    fk_end_eval(k);
    return 0;
}

bool fk_observe(FastKernel *k, FExpr expr, FExpr expected) {
    const FastExpr *nx = fk_node(k, expected);
    bool is_lit = (nx->tag == FE_NAT);
    bool is_bool = (nx->tag == FE_CONST && nx->extra == 0 && (nx->a == k->n_true || nx->a == k->n_false));
    k->observed = 0;
    if (!expected || (!is_lit && !is_bool)) return false;
    k->observed = observe_eval(k, expr, is_lit, is_lit ? expected : 0);
    return k->observed && fk_expr_eq(k, k->observed, expected);
}

FExpr fk_observed_number(FastKernel *k, FExpr expr) {
    return observe_eval(k, expr, true, 0);
}

FExpr fk_observed_bool(FastKernel *k, FExpr expr) {
    return observe_eval(k, expr, false, 0);
}

bool fk_decides_bool(FastKernel *k, FExpr expr) {
    return observe_eval(k, expr, false, 0) != 0;
}
