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
 *   independently verified against naive structural lift/instantiate/closed-ground
 *   routines that ignore both cached bvar_bound values and the open cache.
 */
#ifndef RC_TCALC_BINDER_H
#define RC_TCALC_BINDER_H

#include <stdbool.h>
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

/* Reusable direct-mapped epoch-stamped opening cache (zero malloc/free per subst). */
#define TB_OPEN_CACHE_BITS 12u
#define TB_OPEN_CACHE_SIZE (1u << TB_OPEN_CACHE_BITS)
#define TB_OPEN_CACHE_MASK (TB_OPEN_CACHE_SIZE - 1u)

typedef struct {
    uint32_t epoch;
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
} TbRelMap;

/* Open-addressed TbTerm set (for O(1) name freshness tables). */
typedef struct {
    TbTerm  *keys;
    uint32_t cap;
    uint32_t len;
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

    uint32_t    open_epoch;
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
        uint32_t h = tb_hash_str(st->names[i], strlen(st->names[i])) & mask;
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
        if (strlen(st->names[id]) == n && memcmp(st->names[id], s, n) == 0)
            return TB_SYM(id);
        h = (h + 1u) & mask;
    }
    if (st->len == st->cap) {
        st->cap = st->cap ? st->cap * 2u : 64u;
        st->names = (char **)realloc(st->names, st->cap * sizeof(char *));
        if (!st->names) tb_oom();
    }
    char *cp = (char *)malloc(n + 1u);
    if (!cp) tb_oom();
    memcpy(cp, s, n);
    cp[n] = '\0';
    uint32_t id = st->len++;
    st->names[id] = cp;
    st->ht[h] = id + 1u;
    return TB_SYM(id);
}

static inline TbTerm tb_sym_intern(TbStore *S, const char *s) {
    return tb_sym_intern_n(S, s, strlen(s));
}

/* ── store lifecycle & node accessors ─────────────────────────────────── */

TB_FN void tb_store_init(TbStore *S, uint32_t init_ht_cap, TbApCanonFn ap_canon) {
    memset(S, 0, sizeof *S);
    if (init_ht_cap < 256u) init_ht_cap = 256u;
    uint32_t cap = 256u;
    while (cap < init_ht_cap) cap *= 2u;
    S->node_cap = cap / 2u;
    S->nodes = (TbNode *)malloc(S->node_cap * sizeof(TbNode));
    S->ht_cap = cap;
    S->ht = (uint32_t *)calloc(cap, sizeof(uint32_t));
    if (!S->nodes || !S->ht) tb_oom();
    memset(&S->nodes[0], 0, sizeof(TbNode));
    S->nnodes = 1u; /* slot 0 reserved for TB_NONE */
    S->open_epoch = 1u;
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
    free(S->syms.ht);
    memset(S, 0, sizeof *S);
}

static inline const TbTerm *tb_kids(const TbStore *S, const TbNode *nd) {
    return nd->arity <= 3u ? nd->k : &S->pool[nd->k[0]];
}

static inline TbTerm tb_kid(const TbStore *S, TbTerm t, uint32_t i) {
    const TbNode *nd = &S->nodes[t];
    return nd->arity <= 3u ? nd->k[i] : S->pool[nd->k[0] + i];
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

TB_FN void tb_ht_grow(TbStore *S) {
    uint32_t ncap = S->ht_cap * 2u;
    uint32_t *nht = (uint32_t *)calloc(ncap, sizeof(uint32_t));
    if (!nht) tb_oom();
    uint32_t mask = ncap - 1u;
    for (uint32_t id = 1u; id < S->nnodes; id++) {
        uint32_t slot = S->nodes[id].hash & mask;
        while (nht[slot]) slot = (slot + 1u) & mask;
        nht[slot] = id;
    }
    free(S->ht);
    S->ht = nht;
    S->ht_cap = ncap;
}

TB_FN TbTerm tb_intern(TbStore *S, uint16_t tag, uint8_t arity, uint8_t flags,
                        uint16_t ap_head, const TbTerm *kids) {
    if ((S->nnodes + 1u) * 2u > S->ht_cap) tb_ht_grow(S);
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
    if (S->nnodes == S->node_cap) {
        S->node_cap *= 2u;
        if (S->node_cap >= TB_IMM_BIT) tb_fail_msg("term arena exceeded 2^31 nodes");
        S->nodes = (TbNode *)realloc(S->nodes, S->node_cap * sizeof(TbNode));
        if (!S->nodes) tb_oom();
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
        if (S->npool + arity > S->pool_cap) {
            uint32_t ncap = S->pool_cap ? S->pool_cap * 2u : 1024u;
            while (ncap < S->npool + arity) ncap *= 2u;
            S->pool = (TbTerm *)realloc(S->pool, ncap * sizeof(TbTerm));
            if (!S->pool) tb_oom();
            S->pool_cap = ncap;
        }
        nd->k[0] = S->npool;
        nd->k[1] = 0u;
        nd->k[2] = 0u;
        memcpy(&S->pool[S->npool], kids, arity * sizeof(TbTerm));
        S->npool += arity;
    }
    S->ht[slot] = id;
    return id;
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

/* ── optional independent naive binder checker (-DRC_CHECK_BINDERS) ───── */

#ifdef RC_CHECK_BINDERS
TB_FN bool tb_k_closed_ground(const TbStore *S, TbTerm t, uint32_t depth) {
    if (t == TB_NONE) return false;
    if (TB_IS_BVAR(t)) return TB_BVAR_VAL(t) < depth;
    if (!TB_IS_NODE(t)) return true;
    const TbNode *nd = &S->nodes[t];
    if (nd->tag == TB_TAG_LAM) return tb_k_closed_ground(S, nd->k[0], depth + 1u);
    const TbTerm *ks = tb_kids(S, nd);
    for (uint8_t i = 0; i < nd->arity; i++)
        if (!tb_k_closed_ground(S, ks[i], depth)) return false;
    return true;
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
    uint32_t slot = tb_mix32(t ^ (depth * UINT32_C(0x9e3779b9))) & TB_OPEN_CACHE_MASK;
    TbOpenSlot *cs = &S->open_cache[slot];
    if (cs->epoch == S->open_epoch && cs->src == t && cs->depth == depth)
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
    cs->epoch = S->open_epoch;
    cs->depth = depth;
    cs->src = t;
    cs->dst = res;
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
        if (++S->open_epoch == 0u) {
            memset(S->open_cache, 0, sizeof(S->open_cache));
            S->open_epoch = 1u;
        }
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

/* ── append-only indexed store maps & sets ────────────────────────────── */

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
    m->used = live;
}

static inline TbTerm tb_map_get(const TbMap *m, TbTerm key) {
    if (!m->cap) return TB_NONE;
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == key) return m->vals[s];
        if (k == TB_NONE) return TB_NONE;
        s = (s + 1u) & mask;
    }
}

TB_FN void tb_map_put(TbMap *m, TbTerm key, TbTerm val) {
    if (!m->cap) tb_map_grow(m, 64u);
    else if ((m->used + 1u) * 2u > m->cap)
        tb_map_grow(m, m->len * 2u >= m->cap ? m->cap * 2u : m->cap);
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    uint32_t first_tomb = UINT32_MAX;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == key) { m->vals[s] = val; return; }
        if (k == TB_NONE) {
            uint32_t dst = (first_tomb != UINT32_MAX) ? first_tomb : s;
            if (first_tomb == UINT32_MAX) m->used++;
            m->keys[dst] = key;
            m->vals[dst] = val;
            m->len++;
            return;
        }
        if (k == TB_TOMB && first_tomb == UINT32_MAX) first_tomb = s;
        s = (s + 1u) & mask;
    }
}

static inline void tb_map_put_once(TbMap *m, TbTerm key, TbTerm val) {
    if (tb_map_get(m, key) == TB_NONE) tb_map_put(m, key, val);
}

TB_FN bool tb_map_del(TbMap *m, TbTerm key) {
    if (!m->cap) return false;
    uint32_t mask = m->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = m->keys[s];
        if (k == key) { m->keys[s] = TB_TOMB; m->vals[s] = TB_NONE; m->len--; return true; }
        if (k == TB_NONE) return false;
        s = (s + 1u) & mask;
    }
}

TB_FN void tb_map_free(TbMap *m) {
    free(m->keys);
    free(m->vals);
    memset(m, 0, sizeof *m);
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

TB_FN void tb_set_add(TbSet *st, TbTerm key) {
    if (!st->cap) tb_set_grow(st, 64u);
    else if ((st->len + 1u) * 2u > st->cap) tb_set_grow(st, st->cap * 2u);
    uint32_t mask = st->cap - 1u;
    uint32_t s = tb_mix32(key) & mask;
    for (;;) {
        TbTerm k = st->keys[s];
        if (k == key) return;
        if (k == TB_NONE) { st->keys[s] = key; st->len++; return; }
        s = (s + 1u) & mask;
    }
}

TB_FN void tb_set_free(TbSet *st) {
    free(st->keys);
    memset(st, 0, sizeof *st);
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

TB_FN void tb_relmap_add(TbRelMap *rm, TbTerm key, TbTerm item) {
    TbList *l = tb_relmap_slot(rm, key);
    for (uint32_t i = 0; i < l->len; i++) if (l->items[i] == item) return;
    if (l->len == l->cap) {
        l->cap = l->cap ? l->cap * 2u : 8u;
        l->items = (TbTerm *)realloc(l->items, l->cap * sizeof(TbTerm));
        if (!l->items) tb_oom();
    }
    l->items[l->len++] = item;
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
    for (uint32_t i = 0; i < rm->cap; i++) free(rm->lists[i].items);
    free(rm->keys);
    free(rm->lists);
    memset(rm, 0, sizeof *rm);
}

/* ── selective direct-mapped epoch-stamped memo tables ────────────────── */

TB_FN void tb_memo1_init(TbMemo1 *m, uint32_t sz) {
    m->s = (TbMemo1Slot *)calloc(sz, sizeof(TbMemo1Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline TbTerm tb_memo1_get(TbMemo1 *m, uint32_t epoch, TbTerm k0) {
    TbMemo1Slot *e = &m->s[tb_mix32(k0) & m->mask];
    if (e->epoch == epoch && e->k0 == k0) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo1_put(TbMemo1 *m, uint32_t epoch, TbTerm k0, TbTerm val) {
    TbMemo1Slot *e = &m->s[tb_mix32(k0) & m->mask];
    e->epoch = epoch; e->k0 = k0; e->val = val;
}
TB_FN void tb_memo1_free(TbMemo1 *m) { free(m->s); memset(m, 0, sizeof *m); }

TB_FN void tb_memo2_init(TbMemo2 *m, uint32_t sz) {
    m->s = (TbMemo2Slot *)calloc(sz, sizeof(TbMemo2Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline TbTerm tb_memo2_get(TbMemo2 *m, uint32_t epoch, TbTerm k0, TbTerm k1) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 + UINT32_C(0x9e3779b9)));
    TbMemo2Slot *e = &m->s[h & m->mask];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo2_put(TbMemo2 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm val) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 + UINT32_C(0x9e3779b9)));
    TbMemo2Slot *e = &m->s[h & m->mask];
    e->epoch = epoch; e->k0 = k0; e->k1 = k1; e->val = val;
}
TB_FN void tb_memo2_free(TbMemo2 *m) { free(m->s); memset(m, 0, sizeof *m); }

TB_FN void tb_memo3_init(TbMemo3 *m, uint32_t sz) {
    m->s = (TbMemo3Slot *)calloc(sz, sizeof(TbMemo3Slot));
    if (!m->s) tb_oom();
    m->mask = sz - 1u;
    m->hits = m->misses = 0u;
}
static inline TbTerm tb_memo3_get(TbMemo3 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 + UINT32_C(0x9e3779b9))));
    TbMemo3Slot *e = &m->s[h & m->mask];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1 && e->k2 == k2) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo3_put(TbMemo3 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm val) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 + UINT32_C(0x9e3779b9))));
    TbMemo3Slot *e = &m->s[h & m->mask];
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
static inline TbTerm tb_memo4_get(TbMemo4 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm k3) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 ^ tb_mix32(k3 + UINT32_C(0x9e3779b9)))));
    TbMemo4Slot *e = &m->s[h & m->mask];
    if (e->epoch == epoch && e->k0 == k0 && e->k1 == k1 && e->k2 == k2 && e->k3 == k3) { m->hits++; return e->val; }
    m->misses++;
    return TB_NONE;
}
static inline void tb_memo4_put(TbMemo4 *m, uint32_t epoch, TbTerm k0, TbTerm k1, TbTerm k2, TbTerm k3, TbTerm val) {
    uint32_t h = tb_mix32(k0 ^ tb_mix32(k1 ^ tb_mix32(k2 ^ tb_mix32(k3 + UINT32_C(0x9e3779b9)))));
    TbMemo4Slot *e = &m->s[h & m->mask];
    e->epoch = epoch; e->k0 = k0; e->k1 = k1; e->k2 = k2; e->k3 = k3; e->val = val;
}
TB_FN void tb_memo4_free(TbMemo4 *m) { free(m->s); memset(m, 0, sizeof *m); }

static inline bool tb_work_tick(TbStore *S) {
    if (S->work_limit && ++S->work_used > S->work_limit) {
        S->exhausted = true;
        return false;
    }
    return true;
}

#endif /* RC_TCALC_BINDER_H */
