/* rc_tcalc_binder.h - generic hash-consed nameless binder term store,
 * zero-allocation substitution, append-only indexed store tables, epoch-stamped
 * selective memo caches, and optional independent instance-reconstruction check
 * (-DRC_CHECK_BINDERS) for rulec --tcalc-binder generated C.
 *
 * Nothing in this header depends on a particular object logic or module name.
 *
 * Term encoding (uint32_t TbTerm, TB_NONE = 0):
 *   bit 31 = 0, id >= 1 : index into contiguous TbNode arena (24 bytes/node)
 *   bits 31..29 = 100   : 29-bit unsigned immediate integer (levels, ranks, unary nats)
 *   bits 31..29 = 101   : 29-bit de Bruijn bound variable index (^k)
 *   bits 31..29 = 110   : 29-bit interned symbol / string / nullary constructor ID
 *
 * Binder invariant:
 *   Every term carries an exact locally-nameless bound-variable bound:
 *     bvar_bound(INT | SYM)     = 0
 *     bvar_bound(BVAR(k))       = min(k + 1, 0xFFFF)
 *     bvar_bound(LAM(body))     = body_bb ? (body_bb == 0xFFFF ? 0xFFFF : body_bb - 1) : 0
 *     bvar_bound(APP(c, a...))  = max_i bvar_bound(a_i)
 *   A term is locally closed iff bvar_bound(t) == 0 (when saturated at 0xFFFF,
 *   tb_is_closed falls back to a linear structural scan).
 *
 * Checked binder mode (-DRC_CHECK_BINDERS):
 *   Every opening (instantiateBVarAt), lifting (liftBVars), and lambda match is
 *   independently verified against structural scope bounds and naive lifting
 *   and instantiation. These checks ignore bvar_bound and the open cache.
 */
#ifndef RC_TCALC_BINDER_H
#define RC_TCALC_BINDER_H

#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define TB_FN static __attribute__((unused))
#else
#define TB_FN static
#endif

typedef uint32_t TbTerm;

typedef struct {
    const char *name;
    uint16_t tag;
    uint8_t arity;
} TbConstructor;

#define TB_NONE        ((TbTerm)0u)
#define TB_IMM_BIT     UINT32_C(0x80000000)
#define TB_IMM_MASK    UINT32_C(0xE0000000)
#define TB_IMM_PAY     UINT32_C(0x1FFFFFFF)
#define TB_TAG_INT_PFX UINT32_C(0x80000000)
#define TB_TAG_BV_PFX  UINT32_C(0xA0000000)
#define TB_TAG_SYM_PFX UINT32_C(0xC0000000)

#define TB_IS_IMM(x)   (((x) & TB_IMM_BIT) != 0u)
#define TB_IS_NODE(x)  ((x) != 0u && !TB_IS_IMM(x))
#define TB_IS_INT(x)   (((x) & TB_IMM_MASK) == TB_TAG_INT_PFX)
#define TB_IS_BVAR(x)  (((x) & TB_IMM_MASK) == TB_TAG_BV_PFX)
#define TB_IS_SYM(x)   (((x) & TB_IMM_MASK) == TB_TAG_SYM_PFX)

#define TB_INT_VAL(x)  ((uint32_t)((x) & TB_IMM_PAY))
#define TB_BVAR_VAL(x) ((uint32_t)((x) & TB_IMM_PAY))
#define TB_SYM_VAL(x)  ((uint32_t)((x) & TB_IMM_PAY))

#define TB_INT(v)      ((TbTerm)(TB_TAG_INT_PFX | ((uint32_t)(v) & TB_IMM_PAY)))
#define TB_BVAR(k)     ((TbTerm)(TB_TAG_BV_PFX  | ((uint32_t)(k) & TB_IMM_PAY)))
#define TB_SYM(id)     ((TbTerm)(TB_TAG_SYM_PFX | ((uint32_t)(id) & TB_IMM_PAY)))

#define TB_TAG_LAM     ((uint16_t)0u)
#define TB_TAG_AP_DYN  ((uint16_t)1u)
#define TB_NF_AP       ((uint8_t)1u)
#define TB_NF_RESULTS  ((uint8_t)2u)
#define TB_BB_SAT      ((uint16_t)0xFFFFu)

/* Contiguous 24-byte hash-consed node: inline kids for arity <= 3 (zero indirection). */
typedef struct {
    uint32_t hash;
    uint16_t tag;
    uint8_t  arity;
    uint8_t  flags;
    uint16_t bvar_bound;
    uint16_t ap_head;    /* interned symbol index for flattened (ap "TAG" ...) */
    TbTerm   k[3];       /* inline kids when arity <= 3; k[0] = pool offset when arity > 3 */
} TbNode;

/* Open and close results keyed by their immutable arguments and binder depth. */
#define TB_OPEN_CACHE_BITS 12u
#define TB_OPEN_CACHE_SIZE (1u << TB_OPEN_CACHE_BITS)
#define TB_OPEN_CACHE_MASK (TB_OPEN_CACHE_SIZE - 1u)

typedef struct {
    TbTerm   argument;
    uint32_t depth;
    TbTerm   src;
    TbTerm   dst;
} TbOpenSlot;

/* Append-only / tombstone-upgradeable open-addressed TbTerm -> TbTerm map. */
#define TB_TOMB ((TbTerm)0xE0000001u)

typedef struct {
    TbTerm  *keys;
    TbTerm  *vals;
    uint32_t cap;   /* power of 2, or 0 */
    uint32_t len;   /* live entries */
    uint32_t used;  /* live + tombstones */
    uint64_t revision;
#ifdef RC_INDEXED_MAPS
    uint64_t *indexed;  /* bit 32 distinguishes a present TB_NONE from absence */
    uint32_t index_cap;
    uint32_t index_len;
#endif
} TbMap;

/* Flat TbTerm -> deduplicated uint32_t list table (for transitive dep closure). */
typedef struct {
    TbTerm   *items;
    uint32_t  len;
    uint32_t  cap;
} TbList;

typedef struct {
    TbTerm   *keys;
    TbList   *lists;
    uint32_t  cap;
    uint32_t  len;
    uint64_t revision;
} TbRelMap;

/* Open-addressed TbTerm set (for O(1) name freshness tables). */
typedef struct {
    TbTerm  *keys;
    uint32_t cap;
    uint32_t len;
    uint64_t revision;
} TbSet;

/* Direct-mapped epoch-stamped memo caches (1, 2, or 3 TbTerm keys). */
typedef struct {
    uint32_t epoch;
    TbTerm   k0;
    TbTerm   val;   /* TB_MEMO_FALSE = cached failure; TB_NONE = empty */
} TbMemo1Slot;

typedef struct {
    uint32_t epoch;
    TbTerm   k0, k1;
    TbTerm   val;
} TbMemo2Slot;

typedef struct {
    uint32_t epoch;
    TbTerm   k0, k1, k2;
    TbTerm   val;
} TbMemo3Slot;

#define TB_MEMO_FAIL ((TbTerm)0xE0000002u)
#define TB_MEMO_OK   ((TbTerm)0xE0000003u)

typedef struct {
    TbMemo1Slot *s;
    uint32_t mask;
    uint64_t hits, misses;
} TbMemo1;

typedef struct {
    TbMemo2Slot *s;
    uint32_t mask;
    uint64_t hits, misses;
} TbMemo2;

typedef struct {
    TbMemo3Slot *s;
    uint32_t mask;
    uint64_t hits, misses;
} TbMemo3;

/* Dynamic symbol table (static compiled symbols occupy 0..n_static_syms-1). */
typedef struct {
    char    **names;
    size_t   *lengths;
    uint32_t  len, cap;
    uint32_t *ht;
    uint32_t  ht_cap;
} TbSymTab;

/* Optional canonicalizer callback for dynamic (ap head args...) -> flattened tag. */
typedef uint16_t (*TbApCanonFn)(uint32_t head_sym_id, uint8_t arity);

/* Core generic store shared by every generated binder kernel instance. */
typedef struct {
    TbNode   *nodes;
    uint32_t  nnodes, node_cap;
    TbTerm   *pool;
    uint32_t  npool, pool_cap;
    uint32_t *ht;
    uint32_t  ht_cap;
    TbSymTab  syms;

    TbOpenSlot  open_cache[TB_OPEN_CACHE_SIZE];

    uint32_t    store_epoch;   /* bumped on destructive take-update (e.g. realize) */
    uint32_t    memo_mask;     /* runtime toggle bitmask for selective memo benchmarking */
    TbApCanonFn ap_canon;

    uint64_t    work_used;
    uint64_t    work_limit;    /* 0 = unlimited */
    bool        exhausted;

    /* Optional independent checked-binder diagnostics (-DRC_CHECK_BINDERS). */
    uint64_t    checked_binder_steps;
    const char *binder_check_fail;
    uint32_t   *checked_needs;
    uint32_t    checked_capacity, checked_next;
} TbStore;

/* ── hashing helpers ──────────────────────────────────────────────────── */

static inline uint32_t tb_mix32(uint32_t x) {
    x ^= x >> 16;
    x *= UINT32_C(0x7feb352d);
    x ^= x >> 15;
    x *= UINT32_C(0x846ca68b);
    x ^= x >> 16;
    return x;
}

static inline uint32_t tb_hash_str(const char *s, size_t n) {
    uint32_t h = UINT32_C(2166136261);
    for (size_t i = 0; i < n; i++) {
        h ^= (uint8_t)s[i];
        h *= UINT32_C(16777619);
    }
    return h ? h : 1u;
}

static inline uint32_t tb_hash_node(uint16_t tag, uint8_t arity, uint8_t flags,
                                    uint16_t ap_head, const TbTerm *kids) {
    uint32_t h = tb_mix32(((uint32_t)tag << 16) ^ ((uint32_t)arity << 8) ^ flags ^ ((uint32_t)ap_head << 1));
    for (uint8_t i = 0; i < arity; i++)
        h = tb_mix32(h ^ (kids[i] + UINT32_C(0x9e3779b9) * (uint32_t)(i + 1u)));
    return h ? h : 1u;
}

static inline void tb_oom(void) {
    fprintf(stderr, "rc_tcalc_binder: out of memory\n");
    abort();
}

static inline void tb_fail_msg(const char *msg) {
    fprintf(stderr, "rc_tcalc_binder: %s\n", msg);
    abort();
}

static inline TbTerm tb_int_checked(uint64_t v) {
    if (v > (uint64_t)TB_IMM_PAY) tb_fail_msg("immediate integer overflow");
    return TB_INT((uint32_t)v);
}

static inline TbTerm tb_bvar_checked(uint64_t k) {
    if (k > (uint64_t)TB_IMM_PAY) tb_fail_msg("bound variable index overflow");
    return TB_BVAR((uint32_t)k);
}

/* ── symbol table ─────────────────────────────────────────────────────── */

TB_FN void tb_symtab_grow(TbSymTab *st, uint32_t ncap) {
    uint32_t *nht = (uint32_t *)calloc(ncap, sizeof(uint32_t));
    if (!nht) tb_oom();
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 0; i < st->len; i++) {
        uint32_t h = tb_hash_str(st->names[i], st->lengths[i]) & mask;
        while (nht[h]) h = (h + 1u) & mask;
        nht[h] = i + 1u;
    }
    free(st->ht);
    st->ht = nht;
    st->ht_cap = ncap;
}

TB_FN TbTerm tb_sym_intern_n(TbStore *S, const char *s, size_t n) {
    TbSymTab *st = &S->syms;
    if (!st->ht_cap) tb_symtab_grow(st, 128u);
    if ((st->len + 1u) * 2u > st->ht_cap) tb_symtab_grow(st, st->ht_cap * 2u);
    uint32_t mask = st->ht_cap - 1u;
    uint32_t h = tb_hash_str(s, n) & mask;
    while (st->ht[h]) {
        uint32_t id = st->ht[h] - 1u;
        if (st->lengths[id] == n && memcmp(st->names[id], s, n) == 0)
            return TB_SYM(id);
        h = (h + 1u) & mask;
    }
    if (st->len == st->cap) {
        st->cap = st->cap ? st->cap * 2u : 64u;
        st->names = (char **)realloc(st->names, st->cap * sizeof(char *));
        if (!st->names) tb_oom();
        st->lengths = (size_t *)realloc(st->lengths, st->cap * sizeof(size_t));
        if (!st->lengths) tb_oom();
    }
    char *cp = (char *)malloc(n + 1u);
    if (!cp) tb_oom();
    memcpy(cp, s, n);
    cp[n] = '\0';
    uint32_t id = st->len++;
    st->names[id] = cp;
    st->lengths[id] = n;
    st->ht[h] = id + 1u;
    return TB_SYM(id);
}

static inline TbTerm tb_sym_intern(TbStore *S, const char *s) {
    return tb_sym_intern_n(S, s, strlen(s));
}

/* The term must be a live symbol in this store. */
static inline size_t tb_sym_len(const TbStore *S, TbTerm term) {
    return S->syms.lengths[TB_SYM_VAL(term)];
}

/* ── store lifecycle & node accessors ─────────────────────────────────── */

static inline uint32_t tb_ht_next_capacity(uint32_t capacity) {
    uint64_t next = (uint64_t)capacity * 2u;
    if (next > UINT32_MAX || next > SIZE_MAX / sizeof(uint32_t)) return 0u;
    return (uint32_t)next;
}

static inline size_t tb_node_bytes(uint32_t capacity) {
    uint64_t bytes = (uint64_t)capacity * sizeof(TbNode);
    if (bytes > SIZE_MAX) tb_fail_msg("term nodes exceed representable byte capacity");
    return (size_t)bytes;
}

TB_FN void tb_store_init(TbStore *S, uint32_t init_ht_cap, TbApCanonFn ap_canon) {
    memset(S, 0, sizeof *S);
    if (init_ht_cap < 256u) init_ht_cap = 256u;
    uint32_t cap = 256u;
    while (cap < init_ht_cap) {
        cap = tb_ht_next_capacity(cap);
        if (!cap) tb_fail_msg("term directory exceeds representable capacity");
    }
    S->node_cap = cap / 2u;
    S->nodes = (TbNode *)malloc(tb_node_bytes(S->node_cap));
    S->ht_cap = cap;
    S->ht = (uint32_t *)calloc(cap, sizeof(uint32_t));
    if (!S->nodes || !S->ht) tb_oom();
    memset(&S->nodes[0], 0, sizeof(TbNode));
    S->nnodes = 1u; /* slot 0 reserved for TB_NONE */
    S->store_epoch = 1u;
    S->memo_mask = UINT32_MAX;
    S->ap_canon = ap_canon;
}

TB_FN void tb_store_free(TbStore *S) {
    free(S->nodes);
    free(S->pool);
    free(S->ht);
    for (uint32_t i = 0; i < S->syms.len; i++) free(S->syms.names[i]);
    free(S->syms.names);
    free(S->syms.lengths);
    free(S->syms.ht);
    free(S->checked_needs);
    memset(S, 0, sizeof *S);
}

static inline const TbTerm *tb_kids(const TbStore *S, const TbNode *nd) {
    return nd->arity <= 3u ? nd->k : &S->pool[nd->k[0]];
}

static inline TbTerm tb_kid(const TbStore *S, TbTerm t, uint32_t i) {
    const TbNode *nd = &S->nodes[t];
    if (nd->arity > 3u) return S->pool[nd->k[0] + i];
    return i < 3u ? nd->k[i] : TB_NONE;
}

static inline uint16_t tb_bvar_bound(const TbStore *S, TbTerm t) {
    if (TB_IS_NODE(t)) return S->nodes[t].bvar_bound;
    if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        return k + 1u >= (uint32_t)TB_BB_SAT ? TB_BB_SAT : (uint16_t)(k + 1u);
    }
    return 0u;
}

static inline bool tb_is_ap(const TbStore *S, TbTerm t) {
    return TB_IS_NODE(t) && (S->nodes[t].flags & TB_NF_AP) != 0u;
}

static inline TbTerm tb_ap_head_sym(const TbStore *S, TbTerm t) {
    return TB_SYM(S->nodes[t].ap_head);
}

TB_FN bool tb_scan_closed(const TbStore *S, TbTerm t, uint32_t depth) {
    if (TB_IS_BVAR(t)) return TB_BVAR_VAL(t) < depth;
    if (!TB_IS_NODE(t)) return t != TB_NONE;
    const TbNode *nd = &S->nodes[t];
    if (nd->bvar_bound != TB_BB_SAT) return nd->bvar_bound <= depth;
    if (nd->tag == TB_TAG_LAM) return tb_scan_closed(S, nd->k[0], depth + 1u);
    const TbTerm *ks = tb_kids(S, nd);
    for (uint8_t i = 0; i < nd->arity; i++)
        if (!tb_scan_closed(S, ks[i], depth)) return false;
    return true;
}

static inline bool tb_is_closed(const TbStore *S, TbTerm t) {
    if (t == TB_NONE) return false;
    uint16_t bb = tb_bvar_bound(S, t);
    if (bb == 0u) return true;
    if (bb != TB_BB_SAT) return false;
    return tb_scan_closed(S, t, 0u);
}

TB_FN bool tb_ht_grow(TbStore *S, bool recoverable) {
    uint32_t ncap = tb_ht_next_capacity(S->ht_cap);
    if (!ncap) return false;
    uint32_t *nht = (uint32_t *)calloc(ncap, sizeof(uint32_t));
    if (!nht) {
        if (recoverable) return false;
        tb_oom();
    }
    uint32_t mask = ncap - 1u;
    for (uint32_t id = 1u; id < S->nnodes; id++) {
        uint32_t slot = S->nodes[id].hash & mask;
        while (nht[slot]) slot = (slot + 1u) & mask;
        nht[slot] = id;
    }
    free(S->ht);
    S->ht = nht;
    S->ht_cap = ncap;
    return true;
}

/* Check the extent before touching the packed node or spill buffers. The
 * rounded capacity may need a wider word than the occupied count. */
static inline bool tb_spill_plan(uint32_t used, uint32_t capacity, uint8_t arity,
                                 uint32_t *end, uint32_t *next_capacity) {
    uint64_t required = (uint64_t)used + arity;
    uint64_t limit = SIZE_MAX / sizeof(TbTerm);
    if (limit > UINT32_MAX) limit = UINT32_MAX;
    if (required > limit || capacity > limit) return false;
    uint64_t grown = capacity;
    if (grown < required) {
        grown = capacity ? (uint64_t)capacity * 2u : 1024u;
        while (grown < required) grown *= 2u;
        if (grown > limit) grown = limit;
    }
    *end = (uint32_t)required;
    *next_capacity = (uint32_t)grown;
    return true;
}

TB_FN TbTerm tb_intern_mode(TbStore *S, uint16_t tag, uint8_t arity, uint8_t flags,
                            uint16_t ap_head, const TbTerm *kids, bool recoverable) {
    bool directory_room = ((uint64_t)S->nnodes + 1u) * 2u <= S->ht_cap || tb_ht_grow(S, recoverable);
    uint32_t hash = tb_hash_node(tag, arity, flags, ap_head, kids);
    uint32_t mask = S->ht_cap - 1u;
    uint32_t slot = hash & mask;
    while (S->ht[slot]) {
        uint32_t id = S->ht[slot];
        const TbNode *nd = &S->nodes[id];
        if (nd->hash == hash && nd->tag == tag && nd->arity == arity &&
            nd->flags == flags && nd->ap_head == ap_head) {
            const TbTerm *nk = tb_kids(S, nd);
            bool eq = true;
            for (uint8_t i = 0; i < arity; i++) {
                if (nk[i] != kids[i]) { eq = false; break; }
            }
            if (eq) return id;
        }
        slot = (slot + 1u) & mask;
    }
    if (!directory_room) {
        if (recoverable) return TB_NONE;
        tb_fail_msg("term directory exceeds representable capacity");
    }
    uint32_t spill_end = S->npool;
    uint32_t spill_capacity = S->pool_cap;
    if (arity > 3u && !tb_spill_plan(S->npool, S->pool_cap, arity, &spill_end, &spill_capacity)) {
        if (recoverable) return TB_NONE;
        tb_fail_msg("term spill exceeds representable capacity");
    }
    if (S->nnodes == S->node_cap) {
        uint32_t capacity = S->node_cap * 2u;
        if (capacity >= TB_IMM_BIT) {
            if (recoverable) return TB_NONE;
            tb_fail_msg("term arena exceeded 2^31 nodes");
        }
        if (recoverable && (uint64_t)capacity * sizeof(TbNode) > SIZE_MAX) return TB_NONE;
        TbNode *nodes = (TbNode *)realloc(S->nodes, tb_node_bytes(capacity));
        if (!nodes) {
            if (recoverable) return TB_NONE;
            tb_oom();
        }
        S->nodes = nodes;
        S->node_cap = capacity;
    }
    uint16_t bb = 0u;
    if (tag == TB_TAG_LAM) {
        uint16_t inner = tb_bvar_bound(S, kids[0]);
        bb = inner == 0u ? 0u : (inner == TB_BB_SAT ? TB_BB_SAT : (uint16_t)(inner - 1u));
    } else {
        for (uint8_t i = 0; i < arity; i++) {
            uint16_t cbb = tb_bvar_bound(S, kids[i]);
            if (cbb > bb) bb = cbb;
        }
    }
    if (spill_capacity != S->pool_cap) {
        TbTerm *pool = (TbTerm *)realloc(S->pool, (size_t)spill_capacity * sizeof(*pool));
        if (!pool) {
            if (recoverable) return TB_NONE;
            tb_oom();
        }
        S->pool = pool;
        S->pool_cap = spill_capacity;
    }
    uint32_t id = S->nnodes++;
    TbNode *nd = &S->nodes[id];
    nd->hash = hash;
    nd->tag = tag;
    nd->arity = arity;
    nd->flags = flags;
    nd->bvar_bound = bb;
    nd->ap_head = ap_head;
    if (arity <= 3u) {
        nd->k[0] = arity > 0u ? kids[0] : 0u;
        nd->k[1] = arity > 1u ? kids[1] : 0u;
        nd->k[2] = arity > 2u ? kids[2] : 0u;
    } else {
        nd->k[0] = S->npool;
        nd->k[1] = 0u;
        nd->k[2] = 0u;
        memcpy(&S->pool[S->npool], kids, arity * sizeof(TbTerm));
        S->npool = spill_end;
    }
    S->ht[slot] = id;
    return id;
}

TB_FN TbTerm tb_intern(TbStore *S, uint16_t tag, uint8_t arity, uint8_t flags,
                        uint16_t ap_head, const TbTerm *kids) {
    return tb_intern_mode(S, tag, arity, flags, ap_head, kids, false);
}

/* A failed attempt can reserve backing capacity. It installs no term
 * and leaves every existing handle and its children available. */
TB_FN TbTerm tb_try_intern(TbStore *S, uint16_t tag, uint8_t arity, uint8_t flags,
                            uint16_t ap_head, const TbTerm *kids) {
    return tb_intern_mode(S, tag, arity, flags, ap_head, kids, true);
}

static inline TbTerm tb_mk0(TbStore *S, uint16_t tag) { return tb_intern(S, tag, 0u, 0u, 0u, NULL); }

/* Compiler ABI for several outputs of one judgment. The tuple is not a
   constructor in the authored theory. A missing field is a failed call. */
static inline TbTerm tb_pack_results(TbStore *S, uint8_t count, const TbTerm *fields) {
    for (uint8_t i = 0; i < count; ++i)
        if (fields[i] == TB_NONE) return TB_NONE;
    return tb_intern(S, TB_TAG_AP_DYN, count, TB_NF_RESULTS, 0u, fields);
}

static inline bool tb_has_results(const TbStore *S, TbTerm result, uint8_t count) {
    return TB_IS_NODE(result) && S->nodes[result].flags == TB_NF_RESULTS &&
           S->nodes[result].arity == count;
}

/* Use the declared layout after tb_has_results has checked it. Reacquire
   the field on every use because matching another output may grow the arena. */
static inline TbTerm tb_result_field(const TbStore *S, TbTerm result, uint8_t count, uint8_t field) {
    const TbNode *node = &S->nodes[result];
    return count <= 3u ? node->k[field] : S->pool[node->k[0] + field];
}
static inline TbTerm tb_mk1(TbStore *S, uint16_t tag, TbTerm a) { return tb_intern(S, tag, 1u, 0u, 0u, &a); }
static inline TbTerm tb_mk2(TbStore *S, uint16_t tag, TbTerm a, TbTerm b) {
    TbTerm k[2] = {a, b};
    return tb_intern(S, tag, 2u, 0u, 0u, k);
}
static inline TbTerm tb_mk3(TbStore *S, uint16_t tag, TbTerm a, TbTerm b, TbTerm c) {
    TbTerm k[3] = {a, b, c};
    return tb_intern(S, tag, 3u, 0u, 0u, k);
}
static inline TbTerm tb_mk_lam(TbStore *S, TbTerm body) {
    return tb_intern(S, TB_TAG_LAM, 1u, 0u, 0u, &body);
}
static inline TbTerm tb_mk_ap0(TbStore *S, uint16_t tag, uint16_t ap_head) {
    return tb_intern(S, tag, 0u, TB_NF_AP, ap_head, NULL);
}
static inline TbTerm tb_mk_ap1(TbStore *S, uint16_t tag, uint16_t ap_head, TbTerm a) {
    return tb_intern(S, tag, 1u, TB_NF_AP, ap_head, &a);
}
static inline TbTerm tb_mk_ap2(TbStore *S, uint16_t tag, uint16_t ap_head, TbTerm a, TbTerm b) {
    TbTerm k[2] = {a, b};
    return tb_intern(S, tag, 2u, TB_NF_AP, ap_head, k);
}
static inline TbTerm tb_mk_ap3(TbStore *S, uint16_t tag, uint16_t ap_head, TbTerm a, TbTerm b, TbTerm c) {
    TbTerm k[3] = {a, b, c};
    return tb_intern(S, tag, 3u, TB_NF_AP, ap_head, k);
}
static inline TbTerm tb_mk_ap_dyn(TbStore *S, TbTerm head_sym, const TbTerm *kids, uint8_t arity) {
    uint32_t sid = TB_SYM_VAL(head_sym);
    uint16_t tag = S->ap_canon ? S->ap_canon(sid, arity) : TB_TAG_AP_DYN;
    return tb_intern(S, tag, arity, TB_NF_AP, (uint16_t)sid, kids);
}

/* Lazy list materialization when a polymorphic (ap $c $xs) rule inspects $xs directly. */
TB_FN TbTerm tb_ap_tail_list(TbStore *S, TbTerm ap_node, uint16_t tag_cell, TbTerm sym_nil) {
    const TbNode *nd = &S->nodes[ap_node];
    TbTerm acc = sym_nil;
    for (int i = (int)nd->arity - 1; i >= 0; i--) {
        TbTerm ki = tb_kid(S, ap_node, (uint32_t)i);
        acc = tb_mk2(S, tag_cell, ki, acc);
    }
    return acc;
}

TB_FN TbTerm tb_mk_ap_from_list(TbStore *S, TbTerm head_sym, TbTerm list, uint16_t tag_cell, TbTerm sym_nil) {
    TbTerm buf[16];
    uint8_t n = 0;
    TbTerm cur = list;
    while (cur != sym_nil) {
        if (!TB_IS_NODE(cur) || S->nodes[cur].tag != tag_cell || S->nodes[cur].arity != 2u || n >= 16u)
            return TB_NONE;
        buf[n++] = S->nodes[cur].k[0];
        cur = S->nodes[cur].k[1];
    }
    return tb_mk_ap_dyn(S, head_sym, buf, n);
}

/* ── optional independent binder checker (-DRC_CHECK_BINDERS) ─────────── */

#ifdef RC_CHECK_BINDERS
TB_FN bool tb_k_closed_ground_naive(const TbStore *S, TbTerm t, uint32_t depth) {
    if (t == TB_NONE) return false;
    if (TB_IS_BVAR(t)) return TB_BVAR_VAL(t) < depth;
    if (!TB_IS_NODE(t)) return true;
    if (t >= S->nnodes) return false;
    const TbNode *nd = &S->nodes[t];
    if (nd->tag == TB_TAG_LAM)
        return nd->arity == 1u && tb_k_closed_ground_naive(S, nd->k[0], depth < UINT32_MAX ? depth + 1u : depth);
    const TbTerm *ks = tb_kids(S, nd);
    for (uint8_t i = 0; i < nd->arity; i++)
        if (!tb_k_closed_ground_naive(S, ks[i], depth)) return false;
    return true;
}

static inline uint32_t tb_k_need(const TbStore *S, TbTerm t, uint32_t before) {
    if (!t) return UINT32_MAX;
    if (TB_IS_BVAR(t)) return TB_BVAR_VAL(t) + 1u;
    if (TB_IS_NODE(t)) return t < before ? S->checked_needs[t] : UINT32_MAX;
    return 0u;
}

/* Derive the exact binder demand from the immutable operands. A child
 * precedes its parent in the arena, including after arena relocation. */
TB_FN bool tb_k_closed_ground(TbStore *S, TbTerm t, uint32_t depth) {
    if (!TB_IS_NODE(t)) return t && (!TB_IS_BVAR(t) || TB_BVAR_VAL(t) < depth);
    if (t >= S->nnodes) return false;
    if (t >= S->checked_capacity) {
        if ((uint64_t)S->node_cap * sizeof(*S->checked_needs) > SIZE_MAX)
            return tb_k_closed_ground_naive(S, t, depth);
        uint32_t *needs = realloc(S->checked_needs, (size_t)S->node_cap * sizeof *needs);
        if (!needs) return tb_k_closed_ground_naive(S, t, depth);
        S->checked_needs = needs;
        S->checked_capacity = S->node_cap;
    }
    if (!S->checked_next) S->checked_next = 1u;
    for (; S->checked_next <= t; ++S->checked_next) {
        uint32_t id = S->checked_next;
        const TbNode *node = &S->nodes[id];
        uint32_t needed = 0;
        if (node->tag == TB_TAG_LAM) {
            needed = node->arity == 1u ? tb_k_need(S, node->k[0], id) : UINT32_MAX;
            if (needed && needed != UINT32_MAX) --needed;
        } else {
            const TbTerm *fields = tb_kids(S, node);
            for (uint8_t i = 0; i < node->arity; ++i) {
                uint32_t child = tb_k_need(S, fields[i], id);
                if (child > needed) needed = child;
            }
        }
        S->checked_needs[id] = needed;
    }
    return S->checked_needs[t] != UINT32_MAX && S->checked_needs[t] <= depth;
}

TB_FN TbTerm tb_k_lift_naive(TbStore *S, TbTerm t, uint32_t cutoff, uint32_t shift) {
    if (shift == 0u) return t;
    if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        return k >= cutoff ? tb_bvar_checked((uint64_t)k + shift) : t;
    }
    if (!TB_IS_NODE(t)) return t;
    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    if (tag == TB_TAG_LAM) {
        TbTerm b = tb_k_lift_naive(S, S->nodes[t].k[0], cutoff + 1u, shift);
        return tb_mk_lam(S, b);
    }
    if (ar == 0u) return t;
    TbTerm tmp_s[16];
    TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
    if (!tmp) tb_oom();
    for (uint8_t i = 0; i < ar; i++)
        tmp[i] = tb_k_lift_naive(S, tb_kid(S, t, i), cutoff, shift);
    TbTerm res = tb_intern(S, tag, ar, fl, ah, tmp);
    if (tmp != tmp_s) free(tmp);
    return res;
}

TB_FN TbTerm tb_k_inst_naive(TbStore *S, TbTerm t, uint32_t depth, TbTerm rep) {
    if (TB_IS_BVAR(t)) {
        uint32_t i = TB_BVAR_VAL(t);
        return i < depth ? t : i == depth ? tb_k_lift_naive(S, rep, 0u, depth) : TB_BVAR(i - 1u);
    }
    if (!TB_IS_NODE(t)) return t;
    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    if (tag == TB_TAG_LAM) {
        TbTerm b = tb_k_inst_naive(S, S->nodes[t].k[0], depth + 1u, rep);
        return tb_mk_lam(S, b);
    }
    if (ar == 0u) return t;
    TbTerm tmp_s[16];
    TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
    if (!tmp) tb_oom();
    for (uint8_t i = 0; i < ar; i++)
        tmp[i] = tb_k_inst_naive(S, tb_kid(S, t, i), depth, rep);
    TbTerm res = tb_intern(S, tag, ar, fl, ah, tmp);
    if (tmp != tmp_s) free(tmp);
    return res;
}

static inline void tb_k_assert(TbStore *S, bool cond, const char *why) {
    if (!cond) {
        S->binder_check_fail = why;
        fprintf(stderr, "rc_tcalc_binder CHECK FAILED: %s\n", why);
        abort();
    }
    S->checked_binder_steps++;
}

TB_FN bool tb_k_has_bvar_naive(const TbStore *S, TbTerm t, uint32_t target) {
    if (TB_IS_BVAR(t)) return TB_BVAR_VAL(t) == target;
    if (!TB_IS_NODE(t)) return false;
    const TbNode *nd = &S->nodes[t];
    if (nd->tag == TB_TAG_LAM) return tb_k_has_bvar_naive(S, nd->k[0], target + 1u);
    const TbTerm *ks = tb_kids(S, nd);
    for (uint8_t i = 0; i < nd->arity; i++)
        if (tb_k_has_bvar_naive(S, ks[i], target)) return true;
    return false;
}
#endif

static inline bool tb_has_tag_arity(const TbStore *S, TbTerm t, uint16_t tag, uint8_t arity) {
    return TB_IS_NODE(t) && S->nodes[t].tag == tag && S->nodes[t].arity == arity;
}

/* Decide whether (lam body) is an eta-redex (lam (Ctor f ^0)) with ^0 not free in f.
 * Exact via cached bvar_bound (== 0 iff no dangling bound variable occurs in f). */
static inline bool tb_is_eta_redex(TbStore *S, TbTerm body, uint16_t ctor_tag) {
    if (!TB_IS_NODE(body)) return false;
    const TbNode *nd = &S->nodes[body];
    if (nd->tag != ctor_tag || nd->arity != 2u || nd->k[1] != tb_bvar_checked(0u)) return false;
    bool res = tb_is_closed(S, nd->k[0]);
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_closed_ground(S, body, 1u) && res == !tb_k_has_bvar_naive(S, nd->k[0], 0u),
                "tb_is_eta_redex bvar_bound mismatch");
#endif
    return res;
}

/* ── zero-allocation nameless lifting & Miller opening ────────────────── */

TB_FN TbTerm tb_lift_rec(TbStore *S, TbTerm t, uint32_t cutoff, uint32_t shift) {
    uint16_t bb = tb_bvar_bound(S, t);
    if (bb != TB_BB_SAT && (uint32_t)bb <= cutoff) return t;
    if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        return k >= cutoff ? tb_bvar_checked((uint64_t)k + shift) : t;
    }
    if (!TB_IS_NODE(t)) return t;
    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    if (tag == TB_TAG_LAM) {
        TbTerm old_b = S->nodes[t].k[0];
        TbTerm new_b = tb_lift_rec(S, old_b, cutoff + 1u, shift);
        return new_b == old_b ? t : tb_mk_lam(S, new_b);
    }
    TbTerm tmp_s[16];
    TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
    if (!tmp) tb_oom();
    bool changed = false;
    for (uint8_t i = 0; i < ar; i++) {
        TbTerm ok = tb_kid(S, t, i);
        TbTerm nk = tb_lift_rec(S, ok, cutoff, shift);
        tmp[i] = nk;
        if (nk != ok) changed = true;
    }
    TbTerm res = changed ? tb_intern(S, tag, ar, fl, ah, tmp) : t;
    if (tmp != tmp_s) free(tmp);
    return res;
}

static inline TbTerm tb_lift(TbStore *S, TbTerm t, uint32_t cutoff, uint32_t shift) {
    TbTerm res = (shift == 0u) ? t : tb_lift_rec(S, t, cutoff, shift);
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_lift_naive(S, t, cutoff, shift) == res, "lift disagrees with naive model");
#endif
    return res;
}

TB_FN TbTerm tb_open1_rec(TbStore *S, TbTerm t, uint32_t depth, TbTerm arg, bool arg_closed) {
    uint16_t bb = tb_bvar_bound(S, t);
    if (bb != TB_BB_SAT && (uint32_t)bb <= depth) return t;
    if (TB_IS_BVAR(t)) {
        uint32_t i = TB_BVAR_VAL(t);
        if (i < depth) return t;
        if (i == depth) return (arg_closed || depth == 0u) ? arg : tb_lift_rec(S, arg, 0u, depth);
        return TB_BVAR(i - 1u);
    }
    if (!TB_IS_NODE(t)) return t;
    uint32_t key = depth;
    uint32_t slot = tb_mix32(t ^ (key * UINT32_C(0x9e3779b9)) ^ (arg * UINT32_C(0x85ebca6b))) & TB_OPEN_CACHE_MASK;
    TbOpenSlot *cs = &S->open_cache[slot];
    if (depth < TB_IMM_BIT && cs->argument == arg && cs->src == t && cs->depth == key)
        return cs->dst;

    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    TbTerm res;
    if (tag == TB_TAG_LAM) {
        TbTerm old_b = S->nodes[t].k[0];
        TbTerm new_b = tb_open1_rec(S, old_b, depth + 1u, arg, arg_closed);
        res = (new_b == old_b) ? t : tb_mk_lam(S, new_b);
    } else {
        TbTerm tmp_s[16];
        TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
        if (!tmp) tb_oom();
        bool changed = false;
        for (uint8_t i = 0; i < ar; i++) {
            TbTerm ok = tb_kid(S, t, i);
            TbTerm nk = tb_open1_rec(S, ok, depth, arg, arg_closed);
            tmp[i] = nk;
            if (nk != ok) changed = true;
        }
        res = changed ? tb_intern(S, tag, ar, fl, ah, tmp) : t;
        if (tmp != tmp_s) free(tmp);
    }
    /* Re-fetch slot (open_cache does not move, safe across S->nodes realloc). */
    if (depth < TB_IMM_BIT) *cs = (TbOpenSlot){arg, key, t, res};
    return res;
}

static inline TbTerm tb_open1(TbStore *S, TbTerm body, TbTerm arg) {
    TbTerm res;
    uint16_t bb = tb_bvar_bound(S, body);
    if (bb == 0u) {
        res = body;
    } else if (TB_IS_BVAR(body)) {
        uint32_t i = TB_BVAR_VAL(body);
        res = (i == 0u) ? arg : TB_BVAR(i - 1u);
    } else {
        bool arg_closed = tb_is_closed(S, arg);
        res = tb_open1_rec(S, body, 0u, arg, arg_closed);
    }
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_closed_ground(S, body, 1u), "open1: abstraction body has loose index >= 1");
    tb_k_assert(S, tb_k_closed_ground(S, arg, 0u), "open1: argument is not closed and ground");
    tb_k_assert(S, tb_k_inst_naive(S, body, 0u, arg) == res, "open1: disagrees with naive instantiate");
    tb_k_assert(S, tb_k_closed_ground(S, res, 0u), "open1: result is not closed and ground");
#endif
    return res;
}

/* Match (lam (@apply $f ^0)) against t -> returns body below lam, or TB_NONE. */
static inline TbTerm tb_match_miller1(TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != TB_TAG_LAM) return TB_NONE;
    TbTerm body = S->nodes[t].k[0];
    if (!tb_is_closed(S, t)) return TB_NONE;
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_closed_ground(S, t, 0u), "miller1 match: lambda has loose index");
    tb_k_assert(S, tb_mk_lam(S, body) == t, "miller1 match: reconstruction mismatch");
#endif
    return body;
}

/* Match (lam (@text $b)) -> returns raw unshifted body below lam, or TB_NONE. */
static inline TbTerm tb_match_lam_text(TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != TB_TAG_LAM) return TB_NONE;
    TbTerm body = S->nodes[t].k[0];
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_mk_lam(S, body) == t, "lam @text match: reconstruction mismatch");
#endif
    return body;
}

/* Build (lam $r) without @text: lifts free indices in $r by +1 so ^0 is unused. */
static inline TbTerm tb_mk_lam_lift(TbStore *S, TbTerm t) {
    TbTerm lifted = tb_lift(S, t, 0u, 1u);
    return tb_mk_lam(S, lifted);
}

/* Unlift body below (lam $v) where $v cannot mention ^0; returns TB_NONE if ^0 occurs. */
TB_FN TbTerm tb_unlift1_rec(TbStore *S, TbTerm t, uint32_t depth) {
    uint16_t bb = tb_bvar_bound(S, t);
    if (bb != TB_BB_SAT && (uint32_t)bb <= depth) return t;
    if (TB_IS_BVAR(t)) {
        uint32_t i = TB_BVAR_VAL(t);
        if (i == depth) return TB_NONE;
        return i < depth ? t : TB_BVAR(i - 1u);
    }
    if (!TB_IS_NODE(t)) return t;
    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    if (tag == TB_TAG_LAM) {
        TbTerm nb = tb_unlift1_rec(S, S->nodes[t].k[0], depth + 1u);
        return nb == TB_NONE ? TB_NONE : (nb == S->nodes[t].k[0] ? t : tb_mk_lam(S, nb));
    }
    TbTerm tmp_s[16];
    TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
    if (!tmp) tb_oom();
    bool changed = false;
    for (uint8_t i = 0; i < ar; i++) {
        TbTerm ok = tb_kid(S, t, i);
        TbTerm nk = tb_unlift1_rec(S, ok, depth);
        if (nk == TB_NONE) { if (tmp != tmp_s) free(tmp); return TB_NONE; }
        tmp[i] = nk;
        if (nk != ok) changed = true;
    }
    TbTerm res = changed ? tb_intern(S, tag, ar, fl, ah, tmp) : t;
    if (tmp != tmp_s) free(tmp);
    return res;
}

static inline TbTerm tb_match_lam_const(TbStore *S, TbTerm t) {
    if (!TB_IS_NODE(t) || S->nodes[t].tag != TB_TAG_LAM) return TB_NONE;
    TbTerm body = S->nodes[t].k[0];
    TbTerm res = tb_unlift1_rec(S, body, 0u);
#ifdef RC_CHECK_BINDERS
    if (res != TB_NONE)
        tb_k_assert(S, tb_mk_lam(S, tb_k_lift_naive(S, res, 0u, 1u)) == t, "lam const match: reconstruction mismatch");
#endif
    return res;
}

/* ── nameless binder closing & depth-indexed opening (hoClose/hoOpenAt) ─ */

#ifdef RC_CHECK_BINDERS
TB_FN bool tb_k_has_term_naive(const TbStore *S, TbTerm t, TbTerm target) {
    if (t == target) return true;
    if (!TB_IS_NODE(t)) return false;
    const TbNode *nd = &S->nodes[t];
    if (nd->tag == TB_TAG_LAM) return tb_k_has_term_naive(S, nd->k[0], target);
    const TbTerm *ks = tb_kids(S, nd);
    for (uint8_t i = 0; i < nd->arity; i++)
        if (tb_k_has_term_naive(S, ks[i], target)) return true;
    return false;
}

TB_FN TbTerm tb_k_close_naive(TbStore *S, TbTerm target, uint32_t depth, TbTerm t) {
    if (t == target) return tb_bvar_checked(depth);
    if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        return k < depth ? t : tb_bvar_checked((uint64_t)k + 1u);
    }
    if (!TB_IS_NODE(t)) return t;
    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    if (tag == TB_TAG_LAM) {
        TbTerm b = tb_k_close_naive(S, target, depth + 1u, S->nodes[t].k[0]);
        return tb_mk_lam(S, b);
    }
    if (ar == 0u) return t;
    TbTerm tmp_s[16];
    TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
    if (!tmp) tb_oom();
    for (uint8_t i = 0; i < ar; i++)
        tmp[i] = tb_k_close_naive(S, target, depth, tb_kid(S, t, i));
    TbTerm res = tb_intern(S, tag, ar, fl, ah, tmp);
    if (tmp != tmp_s) free(tmp);
    return res;
}
#endif

TB_FN TbTerm tb_close_rec(TbStore *S, TbTerm target, uint32_t depth, TbTerm t, bool target_is_node) {
    if (t == target) return tb_bvar_checked(depth);
    if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        return k < depth ? t : tb_bvar_checked((uint64_t)k + 1u);
    }
    if (!TB_IS_NODE(t)) return t;
    /* Append-only arena invariant: every node child of t has id < t, so target
     * cannot appear anywhere inside t when target is a node with t < target. */
    if (target_is_node && t < target) {
        uint16_t bb = S->nodes[t].bvar_bound;
        if (bb != TB_BB_SAT && (uint32_t)bb <= depth) return t;
        return tb_lift_rec(S, t, depth, 1u);
    }
    uint32_t key = depth | TB_IMM_BIT;
    uint32_t slot = tb_mix32(t ^ (key * UINT32_C(0x9e3779b9)) ^ (target * UINT32_C(0x85ebca6b))) & TB_OPEN_CACHE_MASK;
    TbOpenSlot *cs = &S->open_cache[slot];
    if (depth < TB_IMM_BIT && cs->argument == target && cs->src == t && cs->depth == key)
        return cs->dst;

    uint16_t tag = S->nodes[t].tag;
    uint8_t ar = S->nodes[t].arity;
    uint8_t fl = S->nodes[t].flags;
    uint16_t ah = S->nodes[t].ap_head;
    TbTerm res;
    if (tag == TB_TAG_LAM) {
        TbTerm old_b = S->nodes[t].k[0];
        TbTerm new_b = tb_close_rec(S, target, depth + 1u, old_b, target_is_node);
        res = (new_b == old_b) ? t : tb_mk_lam(S, new_b);
    } else if (ar == 0u) {
        res = t;
    } else {
        TbTerm tmp_s[16];
        TbTerm *tmp = ar <= 16u ? tmp_s : (TbTerm *)malloc(ar * sizeof(TbTerm));
        if (!tmp) tb_oom();
        bool changed = false;
        for (uint8_t i = 0; i < ar; i++) {
            TbTerm ok = tb_kid(S, t, i);
            TbTerm nk = tb_close_rec(S, target, depth, ok, target_is_node);
            tmp[i] = nk;
            if (nk != ok) changed = true;
        }
        res = changed ? tb_intern(S, tag, ar, fl, ah, tmp) : t;
        if (tmp != tmp_s) free(tmp);
    }
    if (depth < TB_IMM_BIT) *cs = (TbOpenSlot){target, key, t, res};
    return res;
}

/* Close all occurrences of locally closed `target` in `t` at de Bruijn depth `depth`,
 * lifting free indices >= `depth` by +1 (exact match to PatternCheck.lean:hoClose).
 * Returns TB_NONE if `target` or `t` is TB_NONE or `target` is not locally closed.
 * Reuses S->open_cache via S->open_epoch (zero TbStore layout change). */
static inline TbTerm tb_close(TbStore *S, TbTerm target, uint32_t depth, TbTerm t) {
    if (t == TB_NONE || target == TB_NONE || !tb_is_closed(S, target)) return TB_NONE;
    TbTerm res;
    if (t == target) {
        res = tb_bvar_checked(depth);
    } else if (TB_IS_BVAR(t)) {
        uint32_t k = TB_BVAR_VAL(t);
        res = k < depth ? t : tb_bvar_checked((uint64_t)k + 1u);
    } else if (!TB_IS_NODE(t)) {
        res = t;
    } else {
        bool target_is_node = TB_IS_NODE(target);
        if (target_is_node && t < target) {
            uint16_t bb = S->nodes[t].bvar_bound;
            res = (bb != TB_BB_SAT && (uint32_t)bb <= depth) ? t : tb_lift_rec(S, t, depth, 1u);
        } else {
            res = tb_close_rec(S, target, depth, t, target_is_node);
        }
    }
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_closed_ground(S, target, 0u), "close: target is not closed and ground");
    tb_k_assert(S, tb_k_close_naive(S, target, depth, t) == res, "close: disagrees with naive hoClose");
    /* L1 (hoOpenAt_close): opening at the same target and depth recovers t verbatim. */
    tb_k_assert(S, tb_k_inst_naive(S, res, depth, target) == t, "close: L1 hoOpenAt_close failed");
    tb_k_assert(S, !tb_k_has_term_naive(S, res, target), "close: target still occurs in closed result");
    /* L2 (hoClose_openAt): for atomic target absent from res, re-closing recovers res. */
    if (!TB_IS_NODE(target))
        tb_k_assert(S, tb_k_close_naive(S, target, depth, tb_k_inst_naive(S, res, depth, target)) == res,
                    "close: L2 hoClose_openAt failed");
#endif
    return res;
}

static inline TbTerm tb_close1(TbStore *S, TbTerm target, TbTerm t) {
    return tb_close(S, target, 0u, t);
}

static inline TbTerm tb_close_lam(TbStore *S, TbTerm target, TbTerm t) {
    TbTerm body = tb_close(S, target, 0u, t);
    return body == TB_NONE ? TB_NONE : tb_mk_lam(S, body);
}

/* Open index `depth` in `body` with locally closed `arg`, shifting indices > `depth`
 * down by 1 (exact match to PatternCheck.lean:hoOpenAt). Checks L2 for atomic fresh arg. */
static inline TbTerm tb_open_at(TbStore *S, TbTerm arg, uint32_t depth, TbTerm body) {
    if (body == TB_NONE || arg == TB_NONE || !tb_is_closed(S, arg)) return TB_NONE;
    TbTerm res;
    uint16_t bb = tb_bvar_bound(S, body);
    if (bb != TB_BB_SAT && (uint32_t)bb <= depth) {
        res = body;
    } else if (TB_IS_BVAR(body)) {
        uint32_t i = TB_BVAR_VAL(body);
        res = i < depth ? body : (i == depth ? arg : TB_BVAR(i - 1u));
    } else {
        res = tb_open1_rec(S, body, depth, arg, true);
    }
#ifdef RC_CHECK_BINDERS
    tb_k_assert(S, tb_k_closed_ground(S, arg, 0u), "open_at: arg is not closed and ground");
    tb_k_assert(S, tb_k_inst_naive(S, body, depth, arg) == res, "open_at: disagrees with naive hoOpenAt");
    if (!TB_IS_NODE(arg) && !tb_k_has_term_naive(S, body, arg))
        tb_k_assert(S, tb_k_close_naive(S, arg, depth, res) == body, "open_at: L2 hoClose_openAt failed");
#endif
    return res;
}

/* ── indexed store maps & sets ────────────────────────────────────────── */

/* Saturation invalidates memo reuse for the rest of this source's lifetime. */
static inline void tb_revision_advance(uint64_t *revision) {
    if (*revision != UINT64_MAX) ++*revision;
}

#ifdef RC_INDEXED_MAPS
/* Select a direct index for the small integer keys of an empty map. Other
 * keys continue to use its hash table and share the same source revision. */
static inline bool tb_map_index_small_keys(TbMap *m, uint32_t count) {
    if (m->cap || m->indexed || !count) return false;
    m->indexed = (uint64_t *)calloc(count, sizeof *m->indexed);
    if (!m->indexed) tb_oom();
    m->index_cap = count;
    return true;
}

static inline bool tb_map_is_indexed(const TbMap *m, TbTerm key) {
    return TB_IS_INT(key) && TB_INT_VAL(key) < m->index_cap;
}
#endif

static inline uint32_t tb_map_hash_length(const TbMap *m) {
#ifdef RC_INDEXED_MAPS
    return m->len - m->index_len;
#else
    return m->len;
#endif
}

TB_FN void tb_map_grow(TbMap *m, uint32_t ncap) {
    TbTerm *nk = (TbTerm *)calloc(ncap, sizeof(TbTerm));
    TbTerm *nv = (TbTerm *)calloc(ncap, sizeof(TbTerm));
    if (!nk || !nv) tb_oom();
    uint32_t mask = ncap - 1u;
    uint32_t live = 0u;
    for (uint32_t i = 0; i < m->cap; i++) {
        TbTerm k = m->keys[i];
        if (k != TB_NONE && k != TB_TOMB) {
            uint32_t s = tb_mix32(k) & mask;
            while (nk[s] != TB_NONE) s = (s + 1u) & mask;
            nk[s] = k;
            nv[s] = m->vals[i];
            live++;
        }
    }
    free(m->keys);
    free(m->vals);
    m->keys = nk;
    m->vals = nv;
    m->cap = ncap;
    m->len = live;
#ifdef RC_INDEXED_MAPS
    m->len += m->index_len;
#endif
    m->used = live;
}

typedef struct {
    TbTerm value;
    bool present;
} TbMapLookup;

static inline TbMapLookup tb_map_lookup(const TbMap *m, TbTerm key) {
#ifdef RC_INDEXED_MAPS
    if (tb_map_is_indexed(m, key)) {
        uint64_t slot = m->indexed[TB_INT_VAL(key)];
        return (TbMapLookup){(TbTerm)slot, slot != 0};
    }
#endif
    if (!m->cap || key == TB_TOMB) return (TbMapLookup){0};
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == TB_NONE) return (TbMapLookup){0};
        if (k == key) return (TbMapLookup){m->vals[s], true};
        s = (s + 1u) & mask;
    }
}

static inline TbTerm tb_map_get(const TbMap *m, TbTerm key) { return tb_map_lookup(m, key).value; }

TB_FN void tb_map_write(TbMap *m, TbTerm key, TbTerm val, bool replace) {
#ifdef RC_INDEXED_MAPS
    if (tb_map_is_indexed(m, key)) {
        uint64_t *slot = &m->indexed[TB_INT_VAL(key)];
        if (!*slot) {
            ++m->len;
            ++m->index_len;
        } else if (replace) tb_revision_advance(&m->revision);
        *slot = (UINT64_C(1) << 32) | val;
        tb_revision_advance(&m->revision);
        return;
    }
#endif
    if (!m->cap) tb_map_grow(m, 64u);
    else if ((m->used + 1u) * 2u > m->cap)
        tb_map_grow(m, tb_map_hash_length(m) * 2u >= m->cap ? m->cap * 2u : m->cap);
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    uint32_t first_tomb = UINT32_MAX;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == key) {
            m->vals[s] = val;
            if (replace) tb_revision_advance(&m->revision);
            tb_revision_advance(&m->revision);
            return;
        }
        if (k == TB_NONE) {
            uint32_t dst = (first_tomb != UINT32_MAX) ? first_tomb : s;
            if (first_tomb == UINT32_MAX) m->used++;
            m->keys[dst] = key;
            m->vals[dst] = val;
            m->len++;
            tb_revision_advance(&m->revision);
            return;
        }
        if (k == TB_TOMB && first_tomb == UINT32_MAX) first_tomb = s;
        s = (s + 1u) & mask;
    }
}

static inline void tb_map_put(TbMap *m, TbTerm key, TbTerm val) {
    tb_map_write(m, key, val, false);
}

/* A take followed by a put advances the revision once for each mutation.
 * Publication reaches this path only after the action's checks complete. */
static inline void tb_map_replace(TbMap *m, TbTerm key, TbTerm val) {
    tb_map_write(m, key, val, true);
}

static inline void tb_map_put_once(TbMap *m, TbTerm key, TbTerm val) {
    if (tb_map_get(m, key) == TB_NONE) tb_map_put(m, key, val);
}

TB_FN bool tb_map_del(TbMap *m, TbTerm key) {
#ifdef RC_INDEXED_MAPS
    if (tb_map_is_indexed(m, key)) {
        uint64_t *slot = &m->indexed[TB_INT_VAL(key)];
        if (!*slot) return false;
        *slot = 0;
        --m->len;
        --m->index_len;
        tb_revision_advance(&m->revision);
        return true;
    }
#endif
    if (!m->cap) return false;
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == key) {
            m->keys[s] = TB_TOMB;
            m->vals[s] = TB_NONE;
            m->len--;
            tb_revision_advance(&m->revision);
            return true;
        }
        if (k == TB_NONE) return false;
        s = (s + 1u) & mask;
    }
}

TB_FN void tb_map_free(TbMap *m) {
    uint64_t revision = m->revision;
    free(m->keys);
    free(m->vals);
#ifdef RC_INDEXED_MAPS
    free(m->indexed);
#endif
    memset(m, 0, sizeof *m);
    m->revision = revision;
    tb_revision_advance(&m->revision);
}

TB_FN void tb_set_grow(TbSet *st, uint32_t ncap) {
    TbTerm *nk = (TbTerm *)calloc(ncap, sizeof(TbTerm));
    if (!nk) tb_oom();
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 0; i < st->cap; i++) {
        if (st->keys[i] != TB_NONE) {
            uint32_t s = tb_mix32(st->keys[i]) & mask;
            while (nk[s] != TB_NONE) s = (s + 1u) & mask;
            nk[s] = st->keys[i];
        }
    }
    free(st->keys);
    st->keys = nk;
    st->cap = ncap;
}

static inline bool tb_set_has(const TbSet *st, TbTerm key) {
    if (!st->cap) return false;
    uint32_t mask = st->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = st->keys[s];
        if (k == key) return true;
        if (k == TB_NONE) return false;
        s = (s + 1u) & mask;
    }
}

TB_FN bool tb_set_add(TbSet *st, TbTerm key) {
    if (!st->cap) tb_set_grow(st, 64u);
    else if ((st->len + 1u) * 2u > st->cap) tb_set_grow(st, st->cap * 2u);
    uint32_t mask = st->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = st->keys[s];
        if (k == key) return false;
        if (k == TB_NONE) {
            st->keys[s] = key;
            st->len++;
            tb_revision_advance(&st->revision);
            return true;
        }
        s = (s + 1u) & mask;
    }
}

TB_FN void tb_set_free(TbSet *st) {
    uint64_t revision = st->revision;
    free(st->keys);
    memset(st, 0, sizeof *st);
    st->revision = revision;
    tb_revision_advance(&st->revision);
}

TB_FN void tb_relmap_grow(TbRelMap *rm, uint32_t ncap) {
    TbTerm *nk = (TbTerm *)calloc(ncap, sizeof(TbTerm));
    TbList *nl = (TbList *)calloc(ncap, sizeof(TbList));
    if (!nk || !nl) tb_oom();
    uint32_t mask = ncap - 1u;
    for (uint32_t i = 0; i < rm->cap; i++) {
        if (rm->keys[i] != TB_NONE) {
            uint32_t s = tb_mix32(rm->keys[i]) & mask;
            while (nk[s] != TB_NONE) s = (s + 1u) & mask;
            nk[s] = rm->keys[i];
            nl[s] = rm->lists[i];
        }
    }
    free(rm->keys);
    free(rm->lists);
    rm->keys = nk;
    rm->lists = nl;
    rm->cap = ncap;
}

TB_FN const TbList *tb_relmap_get(const TbRelMap *rm, TbTerm key) {
    if (!rm->cap) return NULL;
    uint32_t mask = rm->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = rm->keys[s];
        if (k == key) return &rm->lists[s];
        if (k == TB_NONE) return NULL;
        s = (s + 1u) & mask;
    }
}

TB_FN TbList *tb_relmap_slot(TbRelMap *rm, TbTerm key) {
    /* A mutable borrow invalidates the previous view. */
    tb_revision_advance(&rm->revision);
    if (!rm->cap) tb_relmap_grow(rm, 64u);
    else if ((rm->len + 1u) * 2u > rm->cap) tb_relmap_grow(rm, rm->cap * 2u);
    uint32_t mask = rm->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = rm->keys[s];
        if (k == key) return &rm->lists[s];
        if (k == TB_NONE) { rm->keys[s] = key; rm->len++; return &rm->lists[s]; }
        s = (s + 1u) & mask;
    }
}

static inline void tb_list_append(TbList *l, TbTerm item) {
    if (l->len == l->cap) {
        if (l->cap > UINT32_MAX / 2u) tb_oom();
        l->cap = l->cap ? l->cap * 2u : 8u;
        l->items = realloc(l->items, (size_t)l->cap * sizeof *l->items);
        if (!l->items) tb_oom();
    }
    l->items[l->len++] = item;
}

static inline bool tb_list_add(TbList *l, TbTerm item) {
    for (uint32_t i = 0; i < l->len; i++) if (l->items[i] == item) return false;
    tb_list_append(l, item);
    return true;
}

TB_FN void tb_relmap_add(TbRelMap *rm, TbTerm key, TbTerm item) {
    tb_list_add(tb_relmap_slot(rm, key), item);
}

TB_FN void tb_relmap_union(TbRelMap *rm, TbTerm dst_key, TbTerm src_key) {
    const TbList *src = tb_relmap_get(rm, src_key);
    if (!src || src->len == 0u) return;
    /* Copy length/pointer defensively before tb_relmap_slot could grow table. */
    uint32_t n = src->len;
    TbTerm tmp_s[32];
    TbTerm *tmp = n <= 32u ? tmp_s : (TbTerm *)malloc(n * sizeof(TbTerm));
    if (!tmp) tb_oom();
    memcpy(tmp, src->items, n * sizeof(TbTerm));
    for (uint32_t i = 0; i < n; i++) tb_relmap_add(rm, dst_key, tmp[i]);
    if (tmp != tmp_s) free(tmp);
}

TB_FN void tb_relmap_free(TbRelMap *rm) {
    uint64_t revision = rm->revision;
    for (uint32_t i = 0; i < rm->cap; i++) free(rm->lists[i].items);
    free(rm->keys);
    free(rm->lists);
    memset(rm, 0, sizeof *rm);
    rm->revision = revision;
    tb_revision_advance(&rm->revision);
}

/* ── selective direct-mapped epoch-stamped memo tables ────────────────── */

static inline void tb_memo_forget(uint32_t *epoch, void *slots, size_t slot_bytes) {
    if (*epoch) memset(slots, 0, slot_bytes);
    *epoch = 0;
}

/* Translate an exact vector of source versions into a table-local epoch.
 * The vector is compared directly, independent of memo key hashing. */
static inline uint32_t tb_memo_observe(uint32_t *epoch, uint64_t *saved, const uint64_t *versions,
                                      size_t count, void *slots, size_t slot_bytes) {
    bool changed = *epoch == 0;
    for (size_t i = 0; i < count; ++i) {
        if (versions[i] == UINT64_MAX) return 0;
        changed |= versions[i] != saved[i];
    }
    if (changed) {
        if (*epoch == UINT32_MAX) tb_memo_forget(epoch, slots, slot_bytes);
        ++*epoch;
        memcpy(saved, versions, count * sizeof(*saved));
    }
    return *epoch;
}

/* A host-side read owner supplies a version of its actual view, including
 * changes inherited from its backing store or theory. A binding with no
 * current version can still run, but cannot supply a memo hit. Stamps
 * are read-only and never reuse a version after a view changes. */
typedef bool (*TbMemoReadStamp)(void *owner, uint64_t *version);

typedef struct {
    void *owner;
    TbMemoReadStamp stamp;
    uint64_t binding;
} TbMemoReadSource;

static inline void tb_memo_bind_read(TbMemoReadSource *source, void *owner, TbMemoReadStamp stamp) {
    source->owner = owner;
    source->stamp = stamp;
    tb_revision_advance(&source->binding);
}

static inline bool tb_memo_read_versions(const TbMemoReadSource *source, void *owner, uint64_t *versions) {
    if (!source->stamp || source->owner != owner || source->binding == UINT64_MAX) return false;
    versions[0] = source->binding;
    return source->stamp(owner, &versions[1]);
}

/* Use with a binding whose owner retains the same immutable input object
 * throughout its lifetime. Rebinding still changes the binding stamp. */
static inline bool tb_pinned_read_stamp(void *owner, uint64_t *version) {
    if (!owner) return false;
    *version = 1u;
    return true;
}

TB_FN void tb_memo1_init(TbMemo1 *m, uint32_t sz) {
    m->s = (TbMemo1Slot *)calloc(sz, sizeof(TbMemo1Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline uint32_t tb_memo1_slot(const TbMemo1 *m, TbTerm k0) { return tb_mix32(k0) & m->mask; }
static inline TbTerm tb_memo1_get(TbMemo1 *m, uint32_t epoch, TbTerm k0) {
    TbMemo1Slot *e = &m->s[tb_memo1_slot(m, k0)];
    if (e->epoch == epoch && e->k0 == k0) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo1_put(TbMemo1 *m, uint32_t epoch, TbTerm k0, TbTerm val) {
    TbMemo1Slot *e = &m->s[tb_memo1_slot(m, k0)];
    e->epoch = epoch; e->k0 = k0; e->val = val;
}
TB_FN void tb_memo1_free(TbMemo1 *m) { free(m->s); memset(m, 0, sizeof *m); }

TB_FN void tb_memo2_init(TbMemo2 *m, uint32_t sz) {
    m->s = (TbMemo2Slot *)calloc(sz, sizeof(TbMemo2Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline uint32_t tb_memo2_slot(const TbMemo2 *m, TbTerm k0, TbTerm k1) {
    return tb_mix32(k0 ^ tb_mix32(k1 + UINT32_C(0x9e3779b9))) & m->mask;
}
static inline TbTerm tb_memo2_get(TbMemo2 *m, uint32_t epoch, TbTerm k0, TbTerm k1) {
    TbMemo2Slot *e = &m->s[tb_memo2_slot(m, k0, k1)];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo2_put(TbMemo2 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm val) {
    TbMemo2Slot *e = &m->s[tb_memo2_slot(m, k0, k1)];
    e->epoch = epoch; e->k0 = k0; e->k1 = k1; e->val = val;
}
TB_FN void tb_memo2_free(TbMemo2 *m) { free(m->s); memset(m, 0, sizeof *m); }

TB_FN void tb_memo3_init(TbMemo3 *m, uint32_t sz) {
    m->s = (TbMemo3Slot *)calloc(sz, sizeof(TbMemo3Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline uint32_t tb_memo3_slot(const TbMemo3 *m, TbTerm k0, TbTerm k1, TbTerm k2) {
    return tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 + UINT32_C(0x9e3779b9)))) & m->mask;
}
static inline TbTerm tb_memo3_get(TbMemo3 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2) {
    TbMemo3Slot *e = &m->s[tb_memo3_slot(m, k0, k1, k2)];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1 && e->k2 == k2) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo3_put(TbMemo3 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm val) {
    TbMemo3Slot *e = &m->s[tb_memo3_slot(m, k0, k1, k2)];
    e->epoch = epoch; e->k0 = k0; e->k1 = k1; e->k2 = k2; e->val = val;
}
TB_FN void tb_memo3_free(TbMemo3 *m) { free(m->s); memset(m, 0, sizeof *m); }

typedef struct { uint32_t epoch; TbTerm k0, k1, k2, k3, val; } TbMemo4Slot;
typedef struct { TbMemo4Slot *s; uint32_t mask; uint64_t hits, misses; } TbMemo4;
TB_FN void tb_memo4_init(TbMemo4 *m, uint32_t sz) {
    m->s = (TbMemo4Slot *)calloc(sz, sizeof(TbMemo4Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline uint32_t tb_memo4_slot(const TbMemo4 *m, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm k3) {
    return tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 ^ tb_mix32(k3 + UINT32_C(0x9e3779b9))))) & m->mask;
}
static inline TbTerm tb_memo4_get(TbMemo4 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm k3) {
    TbMemo4Slot *e = &m->s[tb_memo4_slot(m, k0, k1, k2, k3)];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1 && e->k2 == k2 && e->k3 == k3) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo4_put(TbMemo4 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm k3, TbTerm val) {
    TbMemo4Slot *e = &m->s[tb_memo4_slot(m, k0, k1, k2, k3)];
    e->epoch = epoch; e->k0 = k0; e->k1 = k1; e->k2 = k2; e->k3 = k3; e->val = val;
}
TB_FN void tb_memo4_free(TbMemo4 *m) { free(m->s); memset(m, 0, sizeof *m); }

static inline bool tb_work_tick(TbStore *S) {
    if (!S->work_limit) return true;
    if (S->work_used < S->work_limit) {
        ++S->work_used;
        return true;
    }
    if (S->work_used != UINT64_MAX) ++S->work_used;
    S->exhausted = true;
    return false;
}

/* A single-charge call will take its own tick after admission. */
static inline bool tb_work_can_enter(TbStore *S) {
    if (!S->work_limit || S->work_used < S->work_limit) return true;
    return tb_work_tick(S);
}

/* A private request table belongs to one relational call and one store snapshot.
 * The indexes implement exact membership. Entries and answers retain discovery order.
 * Generated rule bodies read a copy of the current answer list. They may extend
 * the table or return a new answer while that copy is in use. */
typedef struct TbCallEntry {
    uint32_t mode, arity;
    TbTerm context;
    TbList answers;
    TbSet answer_index;
    struct TbCallEntry **callers;
    size_t ncallers, ccallers;
    struct TbCallEntry *next;
    bool queued;
    TbTerm inputs[];
} TbCallEntry;

typedef struct {
    TbCallEntry **entries;
    size_t count, capacity;
    TbCallEntry **index;
    size_t index_capacity;
    TbCallEntry *first, *last, *active;
} TbCallTable;

enum { TB_CALL_LINEAR_LIMIT = 12 };

static inline void tb_list_free(TbList *list) {
    free(list->items);
    *list = (TbList){0};
}

static inline TbList tb_list_copy(const TbList *list) {
    if (!list->len) return (TbList){0};
    size_t bytes = (size_t)list->len * sizeof *list->items;
    TbTerm *items = malloc(bytes);
    if (!items) tb_oom();
    memcpy(items, list->items, bytes);
    return (TbList){.items = items, .len = list->len, .cap = list->len};
}

static inline void tb_call_enqueue(TbCallTable *table, TbCallEntry *entry) {
    if (entry->queued) return;
    entry->queued = true;
    if (table->last) table->last->next = entry;
    else table->first = entry;
    table->last = entry;
}

static inline TbCallEntry *tb_call_poll(TbCallTable *table) {
    TbCallEntry *entry = table->first;
    if (!entry) return NULL;
    table->first = entry->next;
    if (!table->first) table->last = NULL;
    entry->next = NULL;
    entry->queued = false;
    return entry;
}

static inline void tb_call_subscribe(TbCallEntry *entry, TbCallEntry *caller) {
    if (!caller) return;
    for (size_t i = 0; i < entry->ncallers; ++i)
        if (entry->callers[i] == caller) return;
    if (entry->ncallers == entry->ccallers) {
        if (entry->ccallers > SIZE_MAX / 2u / sizeof *entry->callers) tb_oom();
        entry->ccallers = entry->ccallers ? entry->ccallers * 2u : 4u;
        entry->callers = realloc(entry->callers, entry->ccallers * sizeof *entry->callers);
        if (!entry->callers) tb_oom();
    }
    entry->callers[entry->ncallers++] = caller;
}

static inline void tb_call_yield(TbCallTable *table, TbCallEntry *entry, TbTerm answer) {
    if (answer == TB_NONE) return;
    if (!entry->answer_index.cap && entry->answers.len >= TB_CALL_LINEAR_LIMIT) {
        for (uint32_t i = 0; i < entry->answers.len; ++i)
            tb_set_add(&entry->answer_index, entry->answers.items[i]);
    }
    if (entry->answer_index.cap) {
        if (!tb_set_add(&entry->answer_index, answer)) return;
        tb_list_append(&entry->answers, answer);
    } else if (!tb_list_add(&entry->answers, answer)) {
        return;
    }
    for (size_t i = 0; i < entry->ncallers; ++i) tb_call_enqueue(table, entry->callers[i]);
}

static inline bool tb_call_matches(const TbCallEntry *entry, uint32_t mode,
                                   uint32_t arity, const TbTerm *inputs, TbTerm context) {
    return entry->mode == mode && entry->arity == arity && entry->context == context &&
           (!arity || memcmp(entry->inputs, inputs, (size_t)arity * sizeof *inputs) == 0);
}

static inline size_t tb_call_index_slot(const TbCallTable *table, uint32_t mode,
                                      uint32_t arity, const TbTerm *inputs, TbTerm context) {
    uint32_t hash = tb_mix32(mode) ^ tb_mix32(context + 0x9e3779b9u);
    for (uint32_t i = 0; i < arity; ++i)
        hash = tb_mix32(hash ^ inputs[i]);
    size_t mask = table->index_capacity - 1u;
    size_t slot = tb_mix32(hash ^ arity) & mask;
    for (;;) {
        TbCallEntry *entry = table->index[slot];
        if (!entry || tb_call_matches(entry, mode, arity, inputs, context)) return slot;
        slot = (slot + 1u) & mask;
    }
}

static inline void tb_call_index_grow(TbCallTable *table) {
    if (table->index_capacity > SIZE_MAX / 2u / sizeof *table->index) tb_oom();
    free(table->index);
    table->index_capacity = table->index_capacity ? table->index_capacity * 2u : 32u;
    table->index = calloc(table->index_capacity, sizeof *table->index);
    if (!table->index) tb_oom();
    for (size_t i = 0; i < table->count; ++i) {
        TbCallEntry *entry = table->entries[i];
        size_t slot = tb_call_index_slot(table, entry->mode, entry->arity, entry->inputs, entry->context);
        table->index[slot] = entry;
    }
}

static inline TbCallEntry *tb_call_request(TbCallTable *table, uint32_t mode,
                                          uint32_t arity, const TbTerm *inputs, TbTerm context) {
    size_t bytes = (size_t)arity * sizeof *inputs;
    TbCallEntry *found = NULL;
    size_t slot = 0;
    if (table->index_capacity) {
        slot = tb_call_index_slot(table, mode, arity, inputs, context);
        found = table->index[slot];
    } else {
        for (size_t i = 0; i < table->count; ++i) {
            TbCallEntry *entry = table->entries[i];
            if (tb_call_matches(entry, mode, arity, inputs, context)) {
                found = entry;
                break;
            }
        }
    }
    if (found) {
        tb_call_subscribe(found, table->active);
        return found;
    }
    if (table->index_capacity ? table->count >= table->index_capacity / 2u :
                                table->count >= TB_CALL_LINEAR_LIMIT) {
        tb_call_index_grow(table);
        slot = tb_call_index_slot(table, mode, arity, inputs, context);
    }
    if (table->count == table->capacity) {
        if (table->capacity > SIZE_MAX / 2u / sizeof *table->entries) tb_oom();
        table->capacity = table->capacity ? table->capacity * 2u : 8u;
        table->entries = realloc(table->entries, table->capacity * sizeof *table->entries);
        if (!table->entries) tb_oom();
    }
    TbCallEntry *entry = malloc(sizeof *entry + bytes);
    if (!entry) tb_oom();
    *entry = (TbCallEntry){.mode = mode, .arity = arity, .context = context};
    if (arity) memcpy(entry->inputs, inputs, bytes);
    table->entries[table->count++] = entry;
    if (table->index_capacity) table->index[slot] = entry;
    tb_call_subscribe(entry, table->active);
    tb_call_enqueue(table, entry);
    return entry;
}

static inline TbList tb_call_finish(TbCallTable *table, TbCallEntry *root) {
    TbList answers = {0};
    if (root) {
        answers = root->answers;
        root->answers = (TbList){0};
    }
    for (size_t i = 0; i < table->count; i++) {
        TbCallEntry *entry = table->entries[i];
        tb_list_free(&entry->answers);
        if (entry->answer_index.cap) tb_set_free(&entry->answer_index);
        free(entry->callers);
        free(entry);
    }
    free(table->entries);
    free(table->index);
    return answers;
}

typedef struct {
    const TbCallEntry *source;
    uint32_t next, ceiling;
} TbCallIterator;

typedef struct {
    unsigned rule, stage;
    TbTerm *locals;
    size_t local_count;
    TbCallIterator *iterators;
    size_t iterator_count;
    TbTerm remaining_members;
    TbTerm *inputs;
    size_t input_capacity;
    TbTerm context, result;
    uint32_t mode;
    bool entered;
} TbCallFrame;

typedef enum {
    TB_CALL_RUN_INVALID,
    TB_CALL_RUN_PENDING,
    TB_CALL_RUN_DONE,
    TB_CALL_RUN_STALE,
    TB_CALL_RUN_UNAVAILABLE,
    TB_CALL_RUN_STORAGE,
} TbCallRunStatus;

typedef bool (*TbCallReadVersions)(const void *, uint32_t, uint64_t[2]);

typedef struct {
    const void *context;
    TbCallReadVersions versions;
    uint32_t count;
} TbCallSources;

typedef struct {
    uint64_t versions[2];
    bool captured, used;
} TbCallRead;

/* Initialize to zero. The session owns the original store, program and
 * captured host reads until it frees the run. A root shares the input
 * cut of any earlier roots in the table. */
typedef struct {
    TbCallTable table;
    TbCallEntry *root;
    const TbStore *owner;
    TbCallFrame frame;
    TbCallFrame *children;
    size_t call_depth, child_capacity;
    TbCallSources sources;
    TbCallRead *reads;
    TbCallRunStatus failure;
    bool borrowed_reads;
} TbCallRun;

static inline bool tb_call_source_versions(TbCallSources sources, uint32_t source,
                                           uint64_t versions[2]) {
    return sources.versions(sources.context, source, versions) &&
        versions[0] != UINT64_MAX && versions[1] != UINT64_MAX;
}

static inline TbCallRunStatus tb_read_check(TbCallSources sources, uint32_t source, const TbCallRead *saved,
                                           uint64_t current[2]) {
    if (!saved->captured || !tb_call_source_versions(sources, source, current)) return TB_CALL_RUN_UNAVAILABLE;
    if (saved->versions[0] != current[0] || saved->versions[1] != current[1]) return TB_CALL_RUN_STALE;
    return TB_CALL_RUN_DONE;
}

static inline bool tb_call_run_check_read(TbCallRun *run, uint32_t source) {
    uint64_t current[2];
    TbCallRunStatus result = tb_read_check(run->sources, source, &run->reads[source], current);
    if (result == TB_CALL_RUN_DONE) return true;
    run->failure = result;
    return false;
}

static inline bool tb_call_run_current(TbCallRun *run) {
    if (run->failure) return false;
    for (uint32_t i = 0; i < run->sources.count; ++i)
        if (run->reads[i].used && !tb_call_run_check_read(run, i)) return false;
    return true;
}

/* A subsidiary table can keep its own scheduler while reading the outer
 * invocation's cut. Its observed sources then stay used after it closes.
 * The outer invocation owns the array until every subsidiary is freed. */
static inline TbCallRunStatus tb_call_run_borrow_reads(TbCallRun *child, TbCallRun *parent) {
    if (child->owner || !parent->owner) return TB_CALL_RUN_INVALID;
    if (!tb_call_run_current(parent)) return parent->failure;
    child->owner = parent->owner;
    child->sources = parent->sources;
    child->reads = parent->reads;
    child->borrowed_reads = true;
    return TB_CALL_RUN_DONE;
}

/* First use must agree with the original cut. At the ends of each advance
 * the driver validates all sources already used, including failed reads. */
static inline bool tb_call_run_use_read(TbCallRun *run, uint32_t source) {
    if (run->reads[source].used) return true;
    run->reads[source].used = true;
    return tb_call_run_check_read(run, source);
}

/* A synchronous admission retains its entry cut and the sources used to
 * select the firing. It remains usable as a receipt after the commit moves
 * destination versions forward. Start with a zeroed receipt. */
typedef struct {
    TbCallRead entry;
    uint64_t checked[2];
    bool available;
} TbReadCutSource;

typedef enum { TB_READ_GET, TB_READ_ABSENT, TB_READ_TAKE } TbMapReadKind;

typedef struct {
    uint32_t source;
    TbTerm key;
    TbMapLookup result;
    TbMapReadKind kind;
    size_t write_prefix;
} TbMapRead;

typedef struct TbMapReads TbMapReads;

typedef struct {
    bool shared;
    union {
        TbMapRead read;
        TbMapReads *child;
    };
} TbMapReadEvent;

/* A finished call shares its ordered observations with callers and memo
 * slots. Only an unpublished observation list grows. */
struct TbMapReads {
    size_t refs, len, cap;
    TbMapReads *retired_next;
    TbMapReadEvent events[];
};

static inline void tb_map_reads_drop(TbMapReads *reads) {
    if (!reads || --reads->refs) return;
    reads->retired_next = NULL;
    while (reads) {
        TbMapReads *next = reads->retired_next;
        for (size_t i = 0; i < reads->len; ++i) {
            const TbMapReadEvent *event = &reads->events[i];
            if (!event->shared || --event->child->refs) continue;
            event->child->retired_next = next;
            next = event->child;
        }
        free(reads);
        reads = next;
    }
}

static inline void tb_map_reads_push(TbMapReads **sink, TbMapReadEvent event) {
    TbMapReads *reads = *sink;
    if (reads && reads->refs != 1) tb_fail_msg("cannot extend shared map observations");
    if (!reads || reads->len == reads->cap) {
        size_t prior = reads ? reads->cap : 0;
        if (prior > (SIZE_MAX - sizeof(*reads)) / sizeof(event) / 2) tb_oom();
        size_t capacity = prior ? prior * 2 : 4;
        reads = realloc(reads, sizeof(*reads) + capacity * sizeof(event));
        if (!reads) tb_oom();
        if (!prior) *reads = (TbMapReads){.refs = 1};
        reads->cap = capacity;
        *sink = reads;
    }
    reads->events[reads->len++] = event;
}

static inline void tb_map_reads_share(TbMapReads **sink, TbMapReads *reads) {
    if (!sink || !reads) return;
    ++reads->refs;
    tb_map_reads_push(sink, (TbMapReadEvent){.shared = true, .child = reads});
}

static inline void tb_map_reads_save(TbMapReads **slot, TbMapReads *reads) {
    if (reads) ++reads->refs;
    tb_map_reads_drop(*slot);
    *slot = reads;
}

static inline TbMapReads **tb_map_reads_slots(size_t count) {
    TbMapReads **slots = calloc(count, sizeof(*slots));
    if (!slots) tb_oom();
    return slots;
}

static inline void tb_map_reads_free_slots(TbMapReads **slots, size_t count) {
    for (size_t i = 0; i < count; ++i) tb_map_reads_drop(slots[i]);
    free(slots);
}

typedef enum {
    TB_WRITE_PUT, TB_WRITE_REPLACE, TB_WRITE_TAKE, TB_WRITE_REL_ADD,
    TB_WRITE_STATE, TB_WRITE_SET_ADD, TB_WRITE_EPOCH, TB_WRITE_PROJECTED
} TbWriteKind;

typedef struct {
    TbWriteKind kind;
    uint32_t source;
    union {
        TbMap *map;
        TbRelMap *rel;
        TbTerm *state;
        TbSet *set;
        uint32_t *epoch;
        const char *predicate;
    } dst;
    TbTerm key, value;
    uint64_t *revision;
} TbWrite;

typedef struct {
    TbRelMap *source;
    TbRelMap added;
} TbRelOverlay;

enum { TB_CUT_INLINE_SOURCES = 16, TB_CUT_INLINE_WRITES = 8 };

typedef struct {
    TbCallSources sources;
    TbReadCutSource *reads;
    uint32_t *used;   /* source addresses in order of first observation */
    uint32_t nused;
    TbCallRunStatus failure;
    bool sealed;
    bool preparing;
    bool committed;
    bool retain_firing;
    bool retain_strategy;
    bool defer_publication;
    bool prepared;
    uint64_t generation;
    const char *rule, *command;
    TbTerm arguments;
    TbTerm strategy_receipts;
    TbMapReads *map_reads;
    TbWrite *writes;
    size_t nwrites, write_cap, noperations;
    TbRelOverlay *relations;
    size_t nrelations, relation_cap;
    TbReadCutSource inline_reads[TB_CUT_INLINE_SOURCES];
    uint32_t inline_used[TB_CUT_INLINE_SOURCES];
    TbWrite inline_writes[TB_CUT_INLINE_WRITES];
} TbReadCut;

static inline bool tb_read_cut_retains_strategy(const TbReadCut *cut) {
    return cut && (cut->retain_firing || cut->retain_strategy);
}

typedef enum {
    TB_ADMISSION_ADMITTED,
    TB_ADMISSION_REFUSED,
    TB_ADMISSION_EXHAUSTED,
    TB_ADMISSION_STALE,
    TB_ADMISSION_UNAVAILABLE,
    TB_ADMISSION_PREPARED,
} TbAdmissionStatus;

static inline bool tb_read_cut_start(TbReadCut *cut, TbCallSources sources) {
    if (!cut || cut->sources.context || cut->reads || cut->used || !sources.context || (sources.count && !sources.versions))
        return false;
    cut->sources = sources;
    if (sources.count) {
        if (sources.count <= TB_CUT_INLINE_SOURCES) {
            cut->reads = cut->inline_reads;
            cut->used = cut->inline_used;
        } else {
            cut->reads = calloc(sources.count, sizeof(*cut->reads));
            cut->used = calloc(sources.count, sizeof(*cut->used));
            if (!cut->reads || !cut->used) tb_oom();
        }
        for (uint32_t i = 0; i < sources.count; ++i) {
            TbCallRead *entry = &cut->reads[i].entry;
            entry->captured = tb_call_source_versions(sources, i, entry->versions);
        }
    }
    cut->writes = cut->inline_writes;
    cut->write_cap = TB_CUT_INLINE_WRITES;
    return true;
}

static inline void tb_read_cut_free(TbReadCut *cut) {
    if (cut->reads != cut->inline_reads) free(cut->reads);
    if (cut->used != cut->inline_used) free(cut->used);
    if (cut->writes != cut->inline_writes) free(cut->writes);
    for (size_t i = 0; i < cut->nrelations; ++i) tb_relmap_free(&cut->relations[i].added);
    free(cut->relations);
    tb_map_reads_drop(cut->map_reads);
    *cut = (TbReadCut){0};
}

static inline bool tb_read_cut_check(TbReadCut *cut, uint32_t source) {
    TbReadCutSource *saved = &cut->reads[source];
    TbCallRunStatus checked = tb_read_check(cut->sources, source, &saved->entry, saved->checked);
    saved->available = checked != TB_CALL_RUN_UNAVAILABLE;
    if (checked == TB_CALL_RUN_DONE) return true;
    cut->failure = checked;
    return false;
}

static inline bool tb_read_cut_recheck(TbReadCut *cut) {
    for (uint32_t i = 0; i < cut->nused; ++i)
        if (!tb_read_cut_check(cut, cut->used[i])) return false;
    return true;
}

static inline bool tb_read_cut_use(TbReadCut *cut, uint32_t source) {
    if (!cut) return true;
    if (cut->failure || cut->sealed) return false;
    if (source < cut->sources.count) {
        TbReadCutSource *saved = &cut->reads[source];
        if (saved->entry.used) return true;
        saved->entry.used = true;
        cut->used[cut->nused++] = source;
        return tb_read_cut_check(cut, source);
    } else cut->failure = TB_CALL_RUN_UNAVAILABLE;
    return false;
}

static inline bool tb_read_cut_seal(TbReadCut *cut) {
    if (!cut) return true;
    if (cut->preparing) {
        if (!cut->failure) cut->failure = TB_CALL_RUN_UNAVAILABLE;
        return false;
    }
    if (!cut->sealed && !cut->failure) (void)tb_read_cut_recheck(cut);
    cut->sealed = true;
    return !cut->failure;
}

static inline bool tb_read_cut_allows_effect(TbReadCut *cut, bool derived) {
    if (!cut) return true;
    if (derived && cut->preparing && !cut->failure && !cut->sealed) return true;
    if (!cut->failure && !cut->sealed) cut->failure = TB_CALL_RUN_UNAVAILABLE;
    return false;
}

static inline void tb_write_apply(TbWrite write) {
    switch (write.kind) {
    case TB_WRITE_PUT: tb_map_put(write.dst.map, write.key, write.value); break;
    case TB_WRITE_REPLACE: tb_map_replace(write.dst.map, write.key, write.value); break;
    case TB_WRITE_TAKE: tb_map_del(write.dst.map, write.key); break;
    case TB_WRITE_REL_ADD: tb_relmap_add(write.dst.rel, write.key, write.value); break;
    case TB_WRITE_STATE:
        *write.dst.state = write.value;
        tb_revision_advance(write.revision);
        break;
    case TB_WRITE_SET_ADD: tb_set_add(write.dst.set, write.value); break;
    case TB_WRITE_EPOCH:
        if (++*write.dst.epoch == 0u) *write.dst.epoch = 1u;
        break;
    case TB_WRITE_PROJECTED: break;
    }
}

static inline size_t tb_write_capacity(size_t capacity, size_t item_size) {
    if (capacity > (SIZE_MAX / item_size) / 2) tb_oom();
    return capacity ? capacity * 2 : 8;
}

static inline TbRelMap *tb_read_cut_relation(TbReadCut *cut, TbRelMap *source, bool create) {
    for (size_t i = 0; i < cut->nrelations; ++i)
        if (cut->relations[i].source == source) return &cut->relations[i].added;
    if (!create) return NULL;
    if (cut->nrelations == cut->relation_cap) {
        cut->relation_cap = tb_write_capacity(cut->relation_cap, sizeof(*cut->relations));
        cut->relations = realloc(cut->relations, cut->relation_cap * sizeof(*cut->relations));
        if (!cut->relations) tb_oom();
    }
    TbRelOverlay *entry = &cut->relations[cut->nrelations++];
    *entry = (TbRelOverlay){.source = source};
    return &entry->added;
}

static inline void tb_read_cut_index_write(TbReadCut *cut, TbWrite write) {
    if (write.kind == TB_WRITE_REL_ADD)
        tb_relmap_add(tb_read_cut_relation(cut, write.dst.rel, true), write.key, write.value);
}

/* Prepare effects in authored order. Preparers may read their earlier
 * writes, but the live store changes only after the cut has sealed. */
static inline void tb_read_cut_write(TbReadCut *cut, TbWrite write) {
    if (!cut) { tb_write_apply(write); return; }
    if (!tb_read_cut_allows_effect(cut, true)) return;
    if (cut->nwrites == cut->write_cap) {
        cut->write_cap = tb_write_capacity(cut->write_cap, sizeof(*cut->writes));
        if (cut->writes == cut->inline_writes) {
            cut->writes = malloc(cut->write_cap * sizeof(*cut->writes));
            if (!cut->writes) tb_oom();
            memcpy(cut->writes, cut->inline_writes, sizeof cut->inline_writes);
            for (size_t i = 0; i < cut->nwrites; ++i) tb_read_cut_index_write(cut, cut->writes[i]);
        } else cut->writes = realloc(cut->writes, cut->write_cap * sizeof(*cut->writes));
        if (!cut->writes) tb_oom();
    }
    cut->writes[cut->nwrites++] = write;
    if (write.kind != TB_WRITE_PROJECTED) ++cut->noperations;
    if (cut->writes != cut->inline_writes) tb_read_cut_index_write(cut, write);
}

static inline void tb_read_cut_stage(TbReadCut *cut, const TbStore *terms, uint32_t source, TbWrite write) {
    if (cut) {
        if (!tb_read_cut_use(cut, source)) return;
        bool keyed = write.kind == TB_WRITE_PUT || write.kind == TB_WRITE_REPLACE ||
            write.kind == TB_WRITE_TAKE || write.kind == TB_WRITE_REL_ADD;
        if ((keyed && !tb_is_closed(terms, write.key)) ||
            (write.kind != TB_WRITE_TAKE && !tb_is_closed(terms, write.value))) {
            cut->failure = TB_CALL_RUN_UNAVAILABLE;
            return;
        }
    }
    write.source = source;
    tb_read_cut_write(cut, write);
}

static inline void tb_read_cut_project(TbReadCut *cut, TbStore *terms, const char *predicate,
                                       uint8_t count, const TbTerm *fields) {
    if (!cut || !cut->retain_firing) return;
    if (!tb_read_cut_allows_effect(cut, true)) return;
    TbTerm args = tb_pack_results(terms, count, fields);
    if (!tb_is_closed(terms, args)) { cut->failure = TB_CALL_RUN_UNAVAILABLE; return; }
    tb_read_cut_write(cut, (TbWrite){.kind = TB_WRITE_PROJECTED, .source = UINT32_MAX,
        .dst.predicate = predicate, .value = args});
}

static inline TbMapLookup tb_read_cut_map_lookup(const TbReadCut *cut, const TbMap *map, TbTerm key) {
    if (cut && cut->preparing)
        for (size_t i = cut->nwrites; i > 0; --i) {
            TbWrite write = cut->writes[i - 1];
            if ((write.kind == TB_WRITE_PUT || write.kind == TB_WRITE_REPLACE || write.kind == TB_WRITE_TAKE) &&
                write.dst.map == map && write.key == key)
                return write.kind == TB_WRITE_TAKE ? (TbMapLookup){0} : (TbMapLookup){write.value, true};
        }
    return tb_map_lookup(map, key);
}

static inline TbTerm tb_read_cut_map_get(const TbReadCut *cut, const TbMap *map, TbTerm key) {
    return tb_read_cut_map_lookup(cut, map, key).value;
}

static inline TbTerm tb_read_cut_map_observe(const TbReadCut *cut, TbMapReads **sink,
                                             uint32_t source, TbMapReadKind kind, const TbMap *map, TbTerm key) {
    if (!sink) return tb_read_cut_map_get(cut, map, key);
    TbMapLookup result = tb_read_cut_map_lookup(cut, map, key);
    size_t prefix = cut && cut->preparing ? cut->noperations : 0;
    tb_map_reads_push(sink, (TbMapReadEvent){.read = {source, key, result, kind, prefix}});
    return result.value;
}

static inline bool tb_read_cut_set_has(const TbReadCut *cut, const TbSet *set, TbTerm item) {
    if (cut && cut->preparing)
        for (size_t i = 0; i < cut->nwrites; ++i)
            if (cut->writes[i].kind == TB_WRITE_SET_ADD && cut->writes[i].dst.set == set && cut->writes[i].value == item)
                return true;
    return tb_set_has(set, item);
}

static inline void tb_read_cut_rel_union(TbReadCut *cut, const TbStore *terms, uint32_t source,
                                         TbRelMap *map, TbTerm dst, TbTerm src) {
    if (!cut) { tb_relmap_union(map, dst, src); return; }
    if (!tb_read_cut_allows_effect(cut, true) || dst == src) return;
    if (!tb_read_cut_use(cut, source)) return;
    if (!tb_is_closed(terms, dst) || !tb_is_closed(terms, src)) { cut->failure = TB_CALL_RUN_UNAVAILABLE; return; }
    const TbList *old = tb_relmap_get(map, src);
    size_t before = cut->nwrites;
    bool scan_inline = cut->writes == cut->inline_writes;
    TbRelMap *overlay = tb_read_cut_relation(cut, map, false);
    const TbList *added = overlay ? tb_relmap_get(overlay, src) : NULL;
    /* A different destination can move a relation's directory. The
     * source's item vector still belongs to the source key. */
    const TbTerm *pending = added ? added->items : NULL;
    uint32_t count = added ? added->len : 0;
    TbWrite copy = {.kind = TB_WRITE_REL_ADD, .source = source, .dst.rel = map, .key = dst};
    for (uint32_t i = 0; old && i < old->len; ++i) {
        copy.value = old->items[i];
        tb_read_cut_write(cut, copy);
    }
    for (uint32_t i = 0; i < count; ++i) {
        copy.value = pending[i];
        tb_read_cut_write(cut, copy);
    }
    if (scan_inline)
        for (size_t i = 0; i < before; ++i) {
            TbWrite prior = cut->writes[i];
            if (prior.kind != TB_WRITE_REL_ADD || prior.dst.rel != map || prior.key != src) continue;
            copy.value = prior.value;
            tb_read_cut_write(cut, copy);
        }
}

static inline void tb_read_cut_apply(TbReadCut *cut) {
    cut->committed = true;
    for (size_t i = 0; i < cut->nwrites; ++i) tb_write_apply(cut->writes[i]);
}

static inline void tb_read_cut_commit(TbReadCut *cut) {
    if (!cut || cut->defer_publication || cut->failure || cut->preparing || !cut->sealed || cut->committed) return;
    tb_read_cut_apply(cut);
}

static inline bool tb_read_cut_finish(TbReadCut *cut) {
    if (!cut) return true;
    if (!tb_read_cut_seal(cut)) return false;
    if (cut->defer_publication) cut->prepared = true;
    else tb_read_cut_commit(cut);
    return true;
}

/* A reviewer borrows the prepared firing from its live owner. Publication
 * checks the owner lifetime before touching any prepared references, then
 * checks all the observed sources under the caller's store-access lock. */
static inline TbAdmissionStatus tb_read_cut_publish(TbReadCut *cut, TbCallSources owner, uint64_t generation) {
    if (!cut || !cut->prepared || !cut->sealed || cut->committed ||
        cut->sources.context != owner.context || cut->sources.versions != owner.versions || cut->sources.count != owner.count)
        return TB_ADMISSION_UNAVAILABLE;
    if (!generation || cut->generation != generation) return TB_ADMISSION_STALE;
    if (cut->failure || !tb_read_cut_recheck(cut))
        return cut->failure == TB_CALL_RUN_STALE ? TB_ADMISSION_STALE : TB_ADMISSION_UNAVAILABLE;
    tb_read_cut_apply(cut);
    return TB_ADMISSION_ADMITTED;
}

static inline bool tb_call_frame_try_save(TbCallFrame *frame, unsigned rule, unsigned stage,
                                          const TbTerm *locals, size_t count) {
    if (frame->local_count < count) {
        if (count > SIZE_MAX / sizeof *locals) return false;
        TbTerm *copy = realloc(frame->locals, count * sizeof *locals);
        if (!copy) return false;
        frame->locals = copy;
        frame->local_count = count;
    }
    if (count) memcpy(frame->locals, locals, count * sizeof *locals);
    frame->rule = rule;
    frame->stage = stage;
    return true;
}

static inline void tb_call_frame_save(TbCallFrame *frame, unsigned rule, unsigned stage,
                                      const TbTerm *locals, size_t count) {
    if (!tb_call_frame_try_save(frame, rule, stage, locals, count)) tb_oom();
}

static inline bool tb_call_frame_try_open_iterator(TbCallFrame *frame, size_t level,
                                                  const TbCallEntry *source) {
    if (frame->iterator_count <= level) {
        if (level >= SIZE_MAX / sizeof *frame->iterators) return false;
        size_t count = level + 1u;
        TbCallIterator *iterators = realloc(frame->iterators, count * sizeof *iterators);
        if (!iterators) return false;
        frame->iterators = iterators;
        memset(&frame->iterators[frame->iterator_count], 0,
               (count - frame->iterator_count) * sizeof *frame->iterators);
        frame->iterator_count = count;
    }
    /* Entries stay in place. The answer vector may move or grow, so a
     * reader keeps its ceiling and fetches each answer from the entry. */
    frame->iterators[level] = (TbCallIterator){source, 0u, source->answers.len};
    return true;
}

static inline void tb_call_frame_open_iterator(TbCallFrame *frame, size_t level,
                                               const TbCallEntry *source) {
    if (!tb_call_frame_try_open_iterator(frame, level, source)) tb_oom();
}

static inline TbCallFrame *tb_call_run_frame(TbCallRun *run) {
    return run->call_depth ? &run->children[run->call_depth - 1u] : &run->frame;
}

/* The caller saves its return stage before pushing. Its scratch storage
 * may move with the child array, so execution reacquires the active frame. */
static inline void tb_call_run_push(TbCallRun *run, uint32_t mode, size_t arity,
                                    const TbTerm *inputs, TbTerm context) {
    if (run->call_depth == run->child_capacity) {
        size_t old_capacity = run->child_capacity;
        if (old_capacity > SIZE_MAX / 2u / sizeof(*run->children)) goto unavailable;
        size_t capacity = old_capacity ? 2u * old_capacity : 4u;
        TbCallFrame *children = realloc(run->children, capacity * sizeof(*children));
        if (!children) goto unavailable;
        memset(children + old_capacity, 0, (capacity - old_capacity) * sizeof(*children));
        run->children = children;
        run->child_capacity = capacity;
    }
    TbCallFrame *child = &run->children[run->call_depth];
    if (child->input_capacity < arity) {
        if (arity > SIZE_MAX / sizeof(*child->inputs)) goto unavailable;
        TbTerm *copy = realloc(child->inputs, arity * sizeof(*copy));
        if (!copy) goto unavailable;
        child->inputs = copy;
        child->input_capacity = arity;
    }
    if (arity) memcpy(child->inputs, inputs, arity * sizeof(*inputs));
    child->mode = mode;
    child->context = context;
    child->stage = 0u;
    child->entered = false;
    ++run->call_depth;
    return;
unavailable:
    run->failure = TB_CALL_RUN_STORAGE;
}

static inline void tb_call_run_return(TbCallRun *run, TbTerm result) {
    if (!run->call_depth) abort();
    --run->call_depth;
    tb_call_run_frame(run)->result = result;
}

/* A caller registers roots only between invocations. Starting a new root
 * can reuse the previous roots' settled private answers in the same store. */
static inline bool tb_call_run_start(TbCallRun *run, const TbStore *owner,
                                     uint32_t mode, uint32_t arity,
                                     const TbTerm *inputs, TbTerm context, TbCallSources sources) {
    if (run->call_depth || run->table.active || run->table.first || (sources.count && !sources.versions))
        return false;
    if (run->owner) {
        if (run->owner != owner || run->sources.context != sources.context ||
            run->sources.versions != sources.versions || run->sources.count != sources.count ||
            !tb_call_run_current(run))
            return false;
    } else {
        if (sources.count) {
            run->reads = calloc(sources.count, sizeof(*run->reads));
            if (!run->reads) tb_oom();
            for (uint32_t i = 0; i < sources.count; ++i)
                run->reads[i].captured = tb_call_source_versions(sources, i, run->reads[i].versions);
        }
        run->sources = sources;
        run->owner = owner;
    }
    run->root = tb_call_request(&run->table, mode, arity, inputs, context);
    return true;
}

static inline TbCallRunStatus tb_call_run_ready(TbCallRun *run) {
    if (run->failure) return run->failure;
    if (!run->root) return TB_CALL_RUN_INVALID;
    if (!tb_call_run_current(run)) return run->failure;
    if (run->call_depth || run->table.active || run->table.first) return TB_CALL_RUN_PENDING;
    return TB_CALL_RUN_DONE;
}

/* Revalidate the sources at delivery. The caller owns the returned
 * vector, and checks its own authority at any later publication. */
static inline TbCallRunStatus tb_call_run_readback(TbCallRun *run, TbList *answers) {
    TbCallRunStatus status = tb_call_run_ready(run);
    *answers = status == TB_CALL_RUN_DONE ? tb_list_copy(&run->root->answers) : (TbList){0};
    return status;
}

/* Deliver an independent query and retire its table. Subsequent queries
 * still belong to the same entry cut, including earlier used sources. */
static inline TbCallRunStatus tb_call_run_take_answers(TbCallRun *run, TbList *answers) {
    *answers = (TbList){0};
    TbCallRunStatus status = tb_call_run_ready(run);
    if (status != TB_CALL_RUN_DONE) return status;
    *answers = tb_call_finish(&run->table, run->root);
    run->table = (TbCallTable){0};
    run->root = NULL;
    return status;
}

static inline void tb_call_frame_free(TbCallFrame *frame) {
    free(frame->iterators);
    free(frame->locals);
    free(frame->inputs);
}

static inline void tb_call_run_free(TbCallRun *run) {
    if (!run->borrowed_reads) free(run->reads);
    tb_call_frame_free(&run->frame);
    for (size_t i = 0; i < run->child_capacity; ++i)
        tb_call_frame_free(&run->children[i]);
    free(run->children);
    (void)tb_call_finish(&run->table, NULL);
    *run = (TbCallRun){0};
}

/* Private contexts are canonical sets of assumption atoms. These tags
 * lie beyond the compiler's constructor tag range. */
enum { TB_SCOPE_INPUT = 65532u, TB_SCOPE_ATOM, TB_SCOPE_CELL, TB_SCOPE_NAME };

static inline TbTerm tb_context_key(TbStore *store, size_t count, const TbTerm *inputs) {
    TbTerm key = TB_NONE;
    for (size_t i = count; i > 0; --i) key = tb_mk2(store, TB_SCOPE_INPUT, inputs[i - 1], key);
    return key;
}

/* A repeated evaluation of the same request and rule uses the same names.
 * The node stores the identity of the frame as data, outside its term links. */
static inline TbTerm tb_scope_frame(TbStore *store, TbTerm context, uint32_t rule,
                                    size_t count, const TbTerm *inputs) {
    TbTerm key = tb_context_key(store, count, inputs);
    TbTerm tail = tb_mk3(store, TB_SCOPE_INPUT, TB_INT(rule >> 29), context, key);
    return tb_mk2(store, TB_SCOPE_INPUT, TB_INT(rule), tail);
}

static inline TbTerm tb_scope_name(TbStore *store, TbTerm frame, uint32_t ordinal) {
    return tb_mk3(store, TB_SCOPE_NAME, TB_INT(frame), TB_INT(frame >> 29), TB_INT(ordinal));
}

TB_FN bool tb_mentions_frame(const TbStore *store, TbTerm term, TbTerm frame, TbSet *seen) {
    if (!TB_IS_NODE(term)) return false;
    const TbNode *node = &store->nodes[term];
    if (node->tag == TB_SCOPE_NAME)
        return node->k[0] == TB_INT(frame) && node->k[1] == TB_INT(frame >> 29);
    if (!node->arity || tb_set_has(seen, term)) return false;
    tb_set_add(seen, term);
    const TbTerm *kids = tb_kids(store, node);
    for (uint32_t i = 0; i < node->arity; ++i)
        if (tb_mentions_frame(store, kids[i], frame, seen)) return true;
    return false;
}

static inline bool tb_scope_returns(const TbStore *store, TbTerm term, TbTerm frame) {
    TbSet seen = {0};
    bool escaped = tb_mentions_frame(store, term, frame, &seen);
    tb_set_free(&seen);
    return !escaped;
}

TB_FN TbTerm tb_context_insert(TbStore *store, TbTerm context, TbTerm atom) {
    if (context == TB_NONE) return tb_mk2(store, TB_SCOPE_CELL, atom, TB_NONE);
    TbTerm first = tb_kid(store, context, 0);
    if (atom == first) return context;
    if (atom < first) return tb_mk2(store, TB_SCOPE_CELL, atom, context);
    TbTerm rest = tb_context_insert(store, tb_kid(store, context, 1), atom);
    return tb_mk2(store, TB_SCOPE_CELL, first, rest);
}

static inline bool tb_context_with_atom(TbStore *store, TbTerm *context, uint32_t family, uint32_t mode,
                                        size_t count, const TbTerm *inputs, TbTerm result, TbTerm *captured) {
    if (result == TB_NONE) return false;
    for (size_t i = 0; i < count; ++i) if (inputs[i] == TB_NONE) return false;
    TbTerm key = tb_context_key(store, count, inputs);
    const TbTerm fields[] = {TB_INT(family), TB_INT(mode), key, result};
    TbTerm atom = tb_intern(store, TB_SCOPE_ATOM, 4, 0, 0, fields);
    *context = tb_context_insert(store, *context, atom);
    if (captured) *captured = atom;
    return true;
}

static inline bool tb_context_with(TbStore *store, TbTerm *context, uint32_t family, uint32_t mode,
                                   size_t count, const TbTerm *inputs, TbTerm result) {
    return tb_context_with_atom(store, context, family, mode, count, inputs, result, NULL);
}

static inline bool tb_context_family(const TbStore *store, TbTerm atom,
                                     const uint32_t *families, size_t count) {
    uint32_t family = TB_INT_VAL(tb_kid(store, atom, 0));
    for (size_t i = 0; i < count; ++i)
        if (families[i] == family) return true;
    return false;
}

TB_FN TbTerm tb_context_reset(TbStore *store, TbTerm context, const uint32_t *families, size_t count) {
    if (context == TB_NONE || !count) return context;
    TbTerm first = tb_kid(store, context, 0);
    TbTerm tail = tb_kid(store, context, 1);
    TbTerm rest = tb_context_reset(store, tail, families, count);
    if (tb_context_family(store, first, families, count)) return rest;
    return tail == rest ? context : tb_mk2(store, TB_SCOPE_CELL, first, rest);
}

static inline bool tb_context_empty(const TbStore *store, TbTerm context,
                                    const uint32_t *families, size_t count) {
    for (TbTerm at = context; at != TB_NONE; at = tb_kid(store, at, 1))
        if (tb_context_family(store, tb_kid(store, at, 0), families, count)) return false;
    return true;
}

static inline bool tb_context_inputs(const TbStore *store, TbTerm key, size_t count,
                                     const TbTerm *inputs) {
    for (size_t i = 0; i < count; ++i) {
        if (key == TB_NONE || tb_kid(store, key, 0) != inputs[i]) return false;
        key = tb_kid(store, key, 1);
    }
    return key == TB_NONE;
}

static inline void tb_context_answers(const TbStore *store, TbCallTable *table,
                                      TbCallEntry *entry, uint32_t offset) {
    for (TbTerm at = entry->context; at != TB_NONE; at = tb_kid(store, at, 1)) {
        TbTerm atom = tb_kid(store, at, 0);
        if (TB_INT_VAL(tb_kid(store, atom, 1)) == entry->mode &&
            tb_context_inputs(store, tb_kid(store, atom, 2), entry->arity - offset, entry->inputs + offset))
            tb_call_yield(table, entry, tb_kid(store, atom, 3));
    }
}

#endif /* RC_TCALC_BINDER_H */
