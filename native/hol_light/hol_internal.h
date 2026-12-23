/* hol_internal.h - private representation of the native HOL Light kernel.
 *
 * Nothing in this header is part of the public contract. External clients
 * use hol_kernel.h and hol_replay.h only; the replay engine, the
 * canonical printer and the tests that inspect representation invariants
 * are the only other users of these definitions.
 *
 * Representation summary (public contract: docs/hol_light.txt):
 *  - names are interned byte strings;
 *  - types and terms are hash-consed: two live nodes are structurally equal
 *    iff they are the same pointer.  Interning compares the full shallow
 *    structure (kind, name, declaration, type, children) on every hash
 *    match, so hash collisions never identify distinct objects;
 *  - binders use HOL Light's named representation (Abs of a Var); identity
 *    substitution's observable renaming difference is documented separately;
 *  - every term caches its type, a 64-bit superset signature of its free
 *    variables and of its type-variable names, and its anchor: the deepest
 *    environment event it mentions;
 *  - theorem payloads (hypotheses, conclusion, axiom dependencies, anchor)
 *    are hash-consed too; proof events and deliveries are separate
 *    (handle slots carry the event serial). */
#ifndef HOL_INTERNAL_H
#define HOL_INTERNAL_H

#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "hol_kernel.h"
#include "../mam/cetta_mam_strategy.h"
#include "../mam/cetta_mam_alloc.h"
#include "../mam/cetta_mam_nursery.h"
#include "../rule_module/rc_kernel_mode.h"
#include "../../src/proof_program.h"

#include <stdalign.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) || defined(__clang__)
#define HOL_LIKELY(x) __builtin_expect(!!(x), 1)
#define HOL_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define HOL_PREFETCH(p, rw, loc) __builtin_prefetch((p), (rw), (loc))
#define HOL_ALWAYS_INLINE static inline __attribute__((always_inline))
#define HOL_NOINLINE __attribute__((noinline))
static inline unsigned hk_ctz64(uint64_t x) { return (unsigned)__builtin_ctzll(x); }
#else
#define HOL_LIKELY(x) (!!(x))
#define HOL_UNLIKELY(x) (!!(x))
#define HOL_PREFETCH(p, rw, loc) ((void)(p))
#define HOL_ALWAYS_INLINE static inline
#define HOL_NOINLINE
static inline unsigned hk_ctz64(uint64_t x) {
    unsigned n = 0;
    while ((x & 1ULL) == 0ULL) { x >>= 1; n++; }
    return n;
}
#endif

typedef uint32_t HolName; /* index into the name table; 0 is invalid */

typedef struct HolType HolType;
typedef struct HolTerm HolTerm;
typedef struct HolThm HolThm;
typedef struct HolDecl HolDecl;
typedef struct HolDeps HolDeps;
typedef struct HolBranch HolBranch;
typedef struct HolCkState HolCkState;

enum { HOL_TY_VAR = 0, HOL_TY_APP = 1 };
/* Term kinds follow the constructor order of fusion.ml, which is also the
 * order OCaml's polymorphic compare uses between constructors. */
enum { HOL_TM_VAR = 0, HOL_TM_CONST = 1, HOL_TM_COMB = 2, HOL_TM_ABS = 3 };

struct HolType {
    uint32_t hash;
    uint8_t kind;
    uint8_t mark;
    uint16_t flags;
    uint32_t nargs;
    uint32_t height;  /* 1 + max height of the arguments */
    HolName name;     /* type-variable name, or the operator's name */
    uint32_t rc_tys_gen; /* rc_intern_collect_gen() stamp for rc_tys */
    HolDecl *op;      /* TY_APP: the declaring event; NULL for TY_VAR */
    HolDecl *anchor;  /* deepest declaration used; NULL if none */
    uint64_t tv_sig;  /* superset signature of type-variable names */
    void *rc_tys;     /* non-rooted cached Tys cons list for compiled kernel */
    HolType *args[];
};

#define HOL_TMF_HAS_PARENT 0x1u
#define HOL_TMF_SHARED 0x2u
#define HOL_TMF_RC_TYPED 0x4u
#define HOL_TMF_RC_LAW0 0x8u
#define HOL_TMF_RC_LAW1 0x10u
#define HOL_TMF_ALIVE 0x20u    /* allocated live term in term_pool or nursery */
#define HOL_TMF_INTERNED 0x40u /* present in k->terms hash-cons table */
#define HOL_TMF_NURSERY 0x80u  /* resident in DAG-Gen copying nursery */

struct HolTerm {
    uint32_t hash;
    uint8_t kind;
    uint8_t mark;
    uint16_t flags;
    uint32_t stamp;  /* traversal memo stamp (single-threaded kernel) */
    uint32_t height; /* recursion bound for every traversal of this term */
    HolType *type;   /* the term's type, established at construction */
    HolDecl *anchor;
    union {
        struct { HolName name; HolDecl *decl; } leaf; /* VAR: decl NULL */
        struct { HolTerm *l, *r; } node;  /* COMB: rator,rand; ABS: var,body */
    } u;
    uint64_t fv_sig; /* superset signature of free variables */
    uint64_t tv_sig; /* superset signature of type-variable names */
};

_Static_assert(sizeof(void *) != 8u || sizeof(HolTerm) == 64u,
               "HolTerm must be 64 bytes (1 cache line) on 64-bit targets");

/* Interned, sorted (by declaration serial) set of axiom events. */
struct HolDeps {
    uint32_t hash;
    uint8_t mark;
    uint32_t n;
    uint64_t mask; /* nonzero bitmask when all axioms have ax_bit < 64 */
    HolDecl *ax[];
};

#define HOL_THMF_ALIVE  0x1u /* allocated live theorem in slab or overflow list */
#define HOL_THMF_LINEAR 0x2u /* uniquely owned by one replay Space slot (reclaim on DROP) */
#define HOL_THMF_YOUNG  0x4u /* may hold pointers into DAG-Gen nursery */
#define HOL_THMF_IS_EQ  0x8u /* conclusion verified Comb(Comb(Const("="), l), r) */

struct HolThm {
    uint32_t hash;
    uint8_t mark;
    uint8_t flags;
    uint16_t pad;
    uint32_t nhyps;
    uint32_t rc_hyps_gen; /* rc_intern_collect_gen() stamp for rc_hyps */
    HolTerm *concl;
    HolDeps *deps;   /* NULL: no axiom used */
    HolDecl *anchor; /* deepest event the proof used */
    void *rc_hyps;   /* non-rooted cached Tms cons list for compiled kernel */
    HolTerm *hyps[]; /* sorted by alphaorder, alpha-duplicate free */
};

bool hk_tm_equal_nn(HolKernel *k, const HolTerm *a, const HolTerm *b);

static inline bool hk_tm_equal(HolKernel *k, const HolTerm *a, const HolTerm *b) {
    if (a == b) return true;
    if (!a || !b) return false;
    if (a->hash != b->hash || a->kind != b->kind || a->height != b->height ||
        a->kind <= HOL_TM_CONST || ((a->flags & b->flags) & HOL_TMF_INTERNED) != 0u)
        return false;
    return hk_tm_equal_nn(k, a, b);
}

static inline bool hk_thm_same_payload_ptr(HolKernel *k, const HolThm *x, const HolThm *y) {
    if (x == y) return true;
    if (!x || !y) return false;
    if (x->deps != y->deps || x->anchor != y->anchor || x->nhyps != y->nhyps ||
        !hk_tm_equal(k, x->concl, y->concl))
        return false;
    for (uint32_t i = 0; i < x->nhyps; i++) {
        if (!hk_tm_equal(k, x->hyps[i], y->hyps[i])) return false;
    }
    return true;
}

enum {
    HOL_DECL_TYPE = 1,      /* new_type, and bool / fun at the root        */
    HOL_DECL_CONST = 2,     /* new_constant, and = at the root             */
    HOL_DECL_AXIOM = 3,     /* new_axiom                                   */
    HOL_DECL_DEF = 4,       /* new_basic_definition (introduces a constant) */
    HOL_DECL_TYDEF = 5,     /* new_basic_type_definition: the type          */
    HOL_DECL_TYDEF_ABS = 6, /*   ... its abstraction constant             */
    HOL_DECL_TYDEF_REP = 7, /*   ... its representation constant          */
    HOL_DECL_POLICY = 8     /* axiom-policy tightening                     */
};

enum {
    HOL_AUTH_PRIMITIVE = 1,  /* fusion.ml bootstrap: bool, fun, =          */
    HOL_AUTH_DECLARED = 2,   /* new_type / new_constant                    */
    HOL_AUTH_DEFINED = 3,    /* conservative definition                    */
    HOL_AUTH_USER_AXIOM = 4, /* new_axiom under the OPEN policy             */
    HOL_AUTH_STD_ETA = 5,    /* certified standard axioms                   */
    HOL_AUTH_STD_SELECT = 6,
    HOL_AUTH_STD_INFINITY = 7,
    HOL_AUTH_POLICY = 8
};

struct HolBranch {
    HolDecl *fork; /* parent of the branch's first event (NULL at the root) */
    HolDecl *tip;  /* last event appended to this branch */
    uint32_t refs; /* live events on this branch */
};

struct HolDecl {
    uint64_t serial;      /* creation serial, shared with proof events */
    uint32_t depth;       /* 0 for the first root event */
    uint32_t bindex;      /* position within its branch */
    HolDecl *parent;
    HolBranch *branch;
    uint8_t kind;
    uint8_t authority;
    uint8_t policy;       /* axiom policy in force after this event */
    uint8_t mark;
    uint8_t std_cert;     /* 0 unknown, 1 standard-certified, 2 not */
    uint8_t committed;    /* linked into its branch and the name tables */
    uint8_t digest_ok;    /* digest computed (on demand, hk_env_digest) */
    uint8_t ax_bit;       /* 0..63 bit index for HOL_DECL_AXIOM; 64 = overflow */
    HolName name;         /* type or constant name (0 for axioms/policy) */
    uint32_t arity;       /* TYPE, TYDEF */
    uint32_t index;       /* position in k->decls (for sweeping) */
    HolType *gtype;       /* generic type of a constant */
    HolTerm *body;        /* DEF: right-hand side; AXIOM: statement; TYDEF: P */
    HolThm *thm;          /* AXIOM: |- p; DEF: |- c = r; REP: |- abs(rep a) = a */
    HolThm *thm2;         /* REP: |- P r = (rep(abs r) = r) */
    HolThm *witness;      /* TYDEF*, REP: the witness |- P x */
    HolDecl *next_same;   /* older declaration chain with the same name */
    uint64_t witness_event; /* TYDEF*: proof event of the witness (journal) */
    uint64_t digest;      /* history digest (cache key only), if digest_ok */
};

typedef struct {
    char *bytes;
    uint32_t len;
    uint32_t hash;
    HolDecl *types;  /* type operators with this name, newest first */
    HolDecl *consts; /* constants with this name, newest first */
} HolNameRec;

#define HOL_BUCKET_SLOTS 7u
typedef struct {
    uint8_t tag[HOL_BUCKET_SLOTS];
    uint8_t count; /* entries packed in [0, count) */
    void *slot[HOL_BUCKET_SLOTS];
} HolBucket;

_Static_assert(sizeof(void *) != 8u || sizeof(HolBucket) == 64u,
               "HolBucket must be 64 bytes (1 cache line) on 64-bit targets");

typedef struct {
    HolBucket *buckets;
    size_t nbuckets; /* power of two */
    size_t count;
} HolTable;

static inline uint8_t hk_hash_tag(uint32_t h) {
    uint8_t t = (uint8_t)(h >> 24);
    return t ? t : 1u;
}

/* Exact borrow-free SWAR match of 7 tag bytes in HolBucket[0..6] against want.
 * Sets bit (8*s + 7) iff s < count and b->tag[s] == want. */
static inline uint64_t hk_bucket_match_mask(const HolBucket *b, uint8_t want, uint8_t *count_out) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    uint64_t hdr;
    memcpy(&hdr, b, sizeof hdr);
    uint8_t n = (uint8_t)(hdr >> 56);
    *count_out = n;
    if (n == 0) return 0;
    uint64_t valid_hi = 0x0080808080808080ULL >> ((7u - n) * 8u);
    uint64_t x = hdr ^ (0x0101010101010101ULL * (uint64_t)want);
    uint64_t hi = (x | 0x8080808080808080ULL) - 0x0101010101010101ULL;
    return ~hi & ~x & valid_hi;
#else
    uint8_t n = b->count;
    *count_out = n;
    uint64_t hits = 0;
    for (uint8_t s = 0; s < n; s++)
        if (b->tag[s] == want) hits |= 1ULL << (s * 8u + 7u);
    return hits;
#endif
}

#define HOL_EQ_CACHE_SIZE 1024u
typedef struct {
    HolType *ty;
    HolTerm *eq_const;
} HolEqCacheEntry;

_Static_assert(sizeof(void *) != 8u || sizeof(HolEqCacheEntry) == 16u,
               "HolEqCacheEntry must be 16 bytes (4 per 64B cache line) on 64-bit targets");

#define HOL_FUN_CACHE_SIZE 1024u
typedef struct {
    HolType *dom, *cod, *fun_ty;
    void *pad;
} HolFunCacheEntry;

_Static_assert(sizeof(void *) != 8u || sizeof(HolFunCacheEntry) == 32u,
               "HolFunCacheEntry must be 32 bytes (2 per 64B cache line) on 64-bit targets");

#define HOL_EQ_PAIR_CACHE_SIZE 16384u
typedef struct {
    const HolTerm *a, *b;
    /* bit 0: 0=structural, 1=alpha; bit 1: 0=old-only(major), 1=has-young(minor);
     * bits 2..63: epoch + 1. */
    uint64_t epoch_kind;
    uint64_t pad;
} HolEqPairEntry;

_Static_assert(sizeof(void *) != 8u || sizeof(HolEqPairEntry) == 32u,
               "HolEqPairEntry must be 32 bytes (2 per 64B cache line) on 64-bit targets");

#define HOL_TYPE_SLAB_MAX_ARGS 2u
#define HOL_THM_SLAB_MAX_HYPS 2u
#define HOL_THM_WIDE_MAX_HYPS 10u

typedef struct HolSlabChunk {
    struct HolSlabChunk *next;
    size_t used;
    size_t cap;
} HolSlabChunk;

typedef struct {
    HolSlabChunk *chunks;
    void **free_stack;
    size_t nfree;
    size_t capfree;
    size_t stride;
    size_t next_count;
    size_t max_count;
} HolSlabPool;

typedef struct {
    void *obj;
    uint64_t event;
    uint32_t gen;
    uint8_t kind; /* HolKind; HOL_KIND_NONE when free */
    uint8_t retired;
    uint16_t pad;
    uint32_t owner; /* validated registry index, not the public owner token */
    uint32_t next; /* owner list or free list (index + 1; 0 ends) */
    uint32_t prev;
} HolSlot;

typedef struct {
    uint32_t head; /* slot index + 1 */
    uint32_t generation;
    uint32_t next_free; /* owner index; zero terminates */
    uint8_t live;
} HolOwnerRec;

/* One journaled proof event (hol_export.c). */
typedef struct {
    uint64_t serial;     /* the event's own serial */
    uint8_t op;          /* HOLR opcode of the rule */
    uint8_t nprem;
    uint32_t nargs;      /* terms (or types, for INST_TYPE) */
    uint64_t prem[2];    /* premise event serials */
    HolThm *pthm[2];     /* premise payloads (disambiguate typedef pairs) */
    HolThm *result;
    void **args;
} HolJEvent;
typedef void (*HolRootFn)(HolKernel *k, void *ctx);
typedef void (*HolMinorRootFn)(HolKernel *k, void *ctx, bool commit);
typedef struct {
    HolRootFn fn;
    HolMinorRootFn minor_fn;
    void *ctx;
} HolRootRec;

/* Weak entries for substitutions and their ordered environments.
 * The collector retires the whole generation before pointers can recur. */
typedef struct {
    const void *key;
    void *val;
    uint32_t ctx;
    uint32_t gen;
    uint32_t tag;
    uint32_t role;
} HolMemoEntry;
typedef struct {
    HolMemoEntry *e;
    size_t cap;
    size_t used;
    uint32_t gen;
    uint32_t active_depth;
    uint32_t active_base_ctx;
} HolMemo;

extern const CettaProofLanguage hol_inferences;

struct HolKernel {
    /* ---- L1-hot fast-path fields (keep within first ~256 bytes) ---- */
    HolTerm *nursery_ptr;
    HolTerm *nursery_soft_end;
    HolTerm *nursery_end;
    bool nursery_enabled;
    bool fail_sticky, failing;
    uint16_t tag;
    HolStatus status;
    HolReason reason;
    uint32_t hash_mask;
    uint32_t max_depth;
    uint32_t tick;
    uint32_t stamp;
    uint64_t fail_at;
    uint64_t fuel, fuel_per_call;
    uint64_t gc_epoch; /* major GC epoch (types, leaves, old-gen caches) */
    uint64_t minor_gc_epoch;
    HolDecl *d_fun, *d_bool, *d_eq; /* the bare bootstrap */
    HolType *bool_ty, *aty;
    HolMemo memo;      /* term substitution memo (wiped on minor & major GC) */
    HolMemo type_memo; /* type substitution memo (HolType* only; wiped on major GC only) */
    uint32_t memo_ctx;
    uint32_t n_axiom_bits;
    CettaMamStrategy mam;

    /* allocation & nursery cold bookkeeping */
    size_t bytes_live, bytes_peak, bytes_since_gc, gc_threshold;
    uint64_t allocations;
    CettaMamNurseryChunk *nursery_cur;
    CettaMamNurseryChunk *nursery_overflow;
    CettaMamNurseryChunk *nursery_pinned; /* OOM-fallback chunks swept by major GC */
    size_t nursery_target_cap;            /* target soft capacity in terms */
    size_t nursery_overflow_used;         /* live terms in nursery_overflow chunks */
    size_t minor_promoted;
    size_t minor_deduped;
    uint64_t minor_gc_runs;

    /* names */
    HolNameRec *names;
    uint32_t nnames, capnames;
    uint32_t *name_index;
    size_t name_index_cap;

    /* hash-consed objects */
    HolTable types, terms, deps;
    HolSlabPool type_pool, term_pool, thm_pool, thm_wide_pool;
    HolThm **thm_overflow;
    size_t nthm_overflow, cap_thm_overflow;
    size_t term_count, thm_count;
    HolDeps *deps_by_mask[64];

    /* environment events */
    HolDecl **decls;
    size_t ndecls, capdecls;
    uint64_t serial;

    /* frequently used names */
    HolName n_eq, n_fun, n_bool, n_A, n_a, n_r;

    /* traversal support */
    volatile int *interrupt;
    bool (*interrupt_poll)(void *);
    void *interrupt_context;
    size_t memo_bytes;

    /* handles */
    HolSlot *slots;
    uint32_t nslots, capslots, free_slot;
    HolOwnerRec *owners;
    uint32_t nowners, capowners, free_owner;
    HolOwner cur_owner;
    size_t live_refs;

    /* extra GC roots (replay engines, writers) */
    HolRootRec *roots;
    size_t nroots, caproots;
    HolThm **pins; /* theorems pinned by environment events are reached via decls */

    /* gc */
    void **markstack;
    size_t nmark, capmark;
    size_t marked_count[5];
    bool mark_failed;
    uint64_t gc_runs;

    /* A retained host session and a document use the same procedures. */
    RcKernelMode kernel_mode;
    CettaProofPrograms programs;
    const CettaProofProgram *procedure, *peer;
    bool compare_proofs, disagreement;
    HolCkState *ck;

    /* proof journal (optional; hol_journal_enable) */
    bool journal_on;
    HolJEvent *jev;
    size_t njev, capjev;
    size_t journal_arg_bytes;

    /* statistics */
    uint64_t intern_hits, intern_misses;
    uint64_t renames_vsubst, renames_inst; /* binder renamings actually performed */

    /* ---- large direct-mapped caches placed at the end of HolKernel ---- */
    HolEqCacheEntry eq_cache[HOL_EQ_CACHE_SIZE];
    HolFunCacheEntry fun_cache[HOL_FUN_CACHE_SIZE];
    alignas(64) HolEqPairEntry eq_pair_cache[HOL_EQ_PAIR_CACHE_SIZE];
};

/* ---- errors ------------------------------------------------------------ */

static inline void *hk_fail(HolKernel *k, HolStatus s, HolReason r) {
    if (k->status == HOL_OK) { k->status = s; k->reason = r; }
    return NULL;
}
static inline void hk_clear(HolKernel *k) { k->status = HOL_OK; k->reason = HOL_R_NONE; }
#define HOL_ERR(k) ((k)->status != HOL_OK)

/* ---- allocation (hol_core.c) ------------------------------------------ */
void *hk_alloc(HolKernel *k, size_t n);
void *hk_alloc_aligned64(HolKernel *k, size_t n);
void *hk_realloc(HolKernel *k, void *p, size_t old_n, size_t new_n);
void hk_dealloc(HolKernel *k, void *p, size_t n);
void hk_slab_init(HolSlabPool *pool, size_t obj_size, size_t init_count, size_t max_count);
void hk_slab_destroy(HolSlabPool *pool);
void hk_slab_sweep(HolSlabPool *pool, size_t mark_off);
void hk_slab_sweep_terms(HolKernel *k, HolSlabPool *pool);
void hk_slab_sweep_thms(HolKernel *k, HolSlabPool *pool);
void *hk_slab_alloc(HolKernel *k, HolSlabPool *pool, size_t logical_size);
void hk_slab_free(HolKernel *k, HolSlabPool *pool, void *p, size_t logical_size);
HolTerm *hk_term_old_alloc_gc(HolKernel *k);
int hk_table_insert_at_gc(HolKernel *k, HolTable *t, void *obj, uint32_t hash,
                          uint8_t want, size_t hint_bi);
void hk_nursery_init(HolKernel *k);
void hk_nursery_destroy(HolKernel *k);
void hk_nursery_disable(HolKernel *k);
void hk_nursery_sweep_pinned(HolKernel *k);
void hk_nursery_clear_pinned_marks(HolKernel *k);
size_t hk_nursery_pending_count(const HolKernel *k);
void hk_memo_reset_major(HolKernel *k);
void hk_memo_reset_minor(HolKernel *k);
HolTerm *hk_minor_promote_term(HolKernel *k, HolTerm *tm);
void hk_minor_promote_thm(HolKernel *k, HolThm *th);
bool hk_minor_gc(HolKernel *k, bool allow_major);
HolType *hk_alloc_type(HolKernel *k, uint32_t nargs);
void hk_free_type(HolKernel *k, HolType *ty);
HolTerm *hk_alloc_term(HolKernel *k);
void hk_free_term(HolKernel *k, HolTerm *tm);
HolThm *hk_alloc_thm(HolKernel *k, uint32_t nhyps);
void hk_free_thm(HolKernel *k, HolThm *th);
void hk_free_thm_linear(HolKernel *k, HolThm *th);
void hk_slab_push_free_slow(HolSlabPool *pool, void *p);

HOL_ALWAYS_INLINE void hk_free_thm_linear_fast(HolKernel *k, HolThm *th) {
    uint32_t nh = th->nhyps;
    size_t sz = sizeof(HolThm) + (size_t)nh * sizeof(HolTerm *);
    th->flags = 0;
    th->mark = 0;
    k->thm_count--;
    k->bytes_live -= sz;
    if (k->bytes_since_gc > sz) k->bytes_since_gc -= sz;
    else k->bytes_since_gc = 0;
    HolSlabPool *pool = HOL_LIKELY(nh <= HOL_THM_SLAB_MAX_HYPS) ? &k->thm_pool : &k->thm_wide_pool;
    if (HOL_LIKELY(pool->nfree < pool->capfree))
        pool->free_stack[pool->nfree++] = th;
    else
        hk_slab_push_free_slow(pool, th);
}
bool hk_tick_slow(HolKernel *k);
static inline bool hk_tick(HolKernel *k) {
    if (HOL_LIKELY(--k->tick != 0)) return true;
    return hk_tick_slow(k);
}
void hk_begin_call(HolKernel *k); /* resets status, fuel */

/* ---- hashing ----------------------------------------------------------- */
static inline uint64_t hk_mix64(uint64_t x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
    x ^= x >> 27; x *= 0x94d049bb133111ebULL;
    x ^= x >> 31; return x;
}
static inline uint32_t hk_hash_finish(const HolKernel *k, uint64_t h) {
    return (uint32_t)(hk_mix64(h) >> 32) & k->hash_mask;
}
static inline uint64_t hk_sig_bit(uint32_t h) { return 1ULL << ((h ^ (h >> 6) ^ (h >> 12)) & 63u); }
uint64_t hk_fnv1a(const void *data, size_t n, uint64_t h);
#define HOL_FNV_OFFSET 0xcbf29ce484222325ULL

/* ---- names -------------------------------------------------------------- */
HolName hk_name_intern(HolKernel *k, const char *s, size_t len);
static inline const HolNameRec *hk_name(const HolKernel *k, HolName n) { return &k->names[n]; }
int hk_name_cmp(const HolKernel *k, HolName a, HolName b); /* OCaml string order */
HolName hk_name_prime(HolKernel *k, HolName n);            /* n ^ "'" */

/* ---- types --------------------------------------------------------------- */
HolType *hk_ty_var(HolKernel *k, HolName name);
/* Interning constructor; checks only branch compatibility of the parts.
 * Arity and declaration checks belong to the callers (mk_type). */
HolType *hk_ty_app(HolKernel *k, HolDecl *op, HolType *const *args, uint32_t n);
HolType *hk_ty_fun(HolKernel *k, HolType *a, HolType *b);
int hk_ty_compare(const HolKernel *k, const HolType *a, const HolType *b);
static inline bool hk_ty_is_fun(const HolKernel *k, const HolType *t) {
    /* TY_VAR always has op == NULL and bootstrap d_fun is non-NULL. */
    return t->op == k->d_fun;
}

typedef struct { HolType *repl; HolType *key; } HolTyPair;
typedef struct { const HolTyPair *p; size_t n; uint64_t dom_sig; } HolTySubst;
void hk_tysubst_init(HolTySubst *s, const HolTyPair *p, size_t n);
HolType *hk_type_subst(HolKernel *k, const HolTySubst *s, HolType *ty);

/* ---- terms ---------------------------------------------------------------- */
HolTerm *hk_tm_var(HolKernel *k, HolName name, HolType *ty);
HolTerm *hk_tm_const(HolKernel *k, HolDecl *decl, HolType *ty);
HolTerm *hk_tm_node(HolKernel *k, int kind, HolTerm *l, HolTerm *r, HolType *type);
HolTerm *hk_tm_comb(HolKernel *k, HolTerm *f, HolTerm *x);   /* checked */
HolTerm *hk_tm_abs(HolKernel *k, HolTerm *v, HolTerm *body); /* checked */
HolTerm *hk_tm_abs_native(HolKernel *k, HolTerm *v, HolTerm *body);
HolType *hk_type_of(HolKernel *k, HolTerm *tm);
HolTerm *hk_tm_eq(HolKernel *k, HolTerm *l, HolTerm *r);     /* safe_mk_eq */
static inline bool hk_tm_is_eq(const HolKernel *k, const HolTerm *t) {
    return t->kind == HOL_TM_COMB && t->u.node.l->kind == HOL_TM_COMB &&
           t->u.node.l->u.node.l->kind == HOL_TM_CONST &&
           t->u.node.l->u.node.l->u.leaf.decl == k->d_eq;
}
static inline bool hk_thm_is_eq(const HolKernel *k, HolThm *th) {
    if (HOL_LIKELY((th->flags & HOL_THMF_IS_EQ) != 0u)) return true;
    if (hk_tm_is_eq(k, th->concl)) {
        th->flags |= HOL_THMF_IS_EQ;
        return true;
    }
    return false;
}
static inline HolTerm *hk_eq_lhs(const HolTerm *t) { return t->u.node.l->u.node.r; }
static inline HolTerm *hk_eq_rhs(const HolTerm *t) { return t->u.node.r; }

int hk_tm_compare(const HolKernel *k, const HolTerm *a, const HolTerm *b);
/* alphaorder; returns 0 and sets *out, or -1 on resource error. */
int hk_alphaorder(HolKernel *k, HolTerm *a, HolTerm *b, int *out);
/* vfree_in: 1, 0, or -1 on resource error. */
int hk_vfree_in(HolKernel *k, HolTerm *v, HolTerm *tm);
/* freesin acc tm with acc given as an array. */
int hk_freesin(HolKernel *k, HolTerm *const *acc, size_t n, HolTerm *tm);
/* Exact-order frees / type_vars_in_term / tyvars into a growable array. */
typedef struct { void **v; size_t n, cap; } HolVec;
int hk_vec_push(HolKernel *k, HolVec *vec, void *p);
void hk_vec_free(HolKernel *k, HolVec *vec);
int hk_frees_exact(HolKernel *k, HolTerm *tm, HolVec *out);
int hk_tyvars_exact(HolKernel *k, HolType *ty, HolVec *out);
int hk_type_vars_in_term_exact(HolKernel *k, HolTerm *tm, HolVec *out);
HolTerm *hk_variant(HolKernel *k, HolTerm *const *avoid, size_t n, HolTerm *v);

typedef struct { HolTerm *t; HolTerm *x; } HolTmPair; /* replace x by t */
/* Full fusion.ml vsubst including the "Bad substitution list" check. */
HolTerm *hk_vsubst(HolKernel *k, const HolTmPair *p, size_t n, HolTerm *tm);
int hk_vsubst_check(HolKernel *k, const HolTmPair *p, size_t n);
HolTerm *hk_inst(HolKernel *k, const HolTyPair *p, size_t n, HolTerm *tm);

/* ---- theorems -------------------------------------------------------------- */
HolDeps *hk_deps_union(HolKernel *k, HolDeps *a, HolDeps *b);
HolDeps *hk_deps_single(HolKernel *k, HolDecl *ax);
HolThm *hk_thm_make(HolKernel *k, HolTerm *const *hyps, uint32_t nhyps,
                     HolTerm *concl, HolDeps *deps, HolDecl *anchor);
int hk_anchor_join(HolDecl *a, HolDecl *b, HolDecl **out);
bool hk_decl_le(const HolDecl *a, const HolDecl *e);

static inline bool hk_decl_le_fast(const HolDecl *a, const HolDecl *e) {
    if (!a || a == e) return true;
    if (HOL_LIKELY(e && e->branch == a->branch)) return a->bindex <= e->bindex;
    while (e && e->depth >= a->depth) {
        if (e->branch == a->branch) return a->bindex <= e->bindex;
        e = e->branch->fork;
    }
    return false;
}

static inline int hk_anchor_join_fast(HolDecl *a, HolDecl *b, HolDecl **out) {
    if (a == b || !b) { *out = a; return 0; }
    if (!a) { *out = b; return 0; }
    if (HOL_LIKELY(a->branch == b->branch)) {
        *out = a->bindex >= b->bindex ? a : b;
        return 0;
    }
    if (a->depth <= b->depth) {
        if (hk_decl_le_fast(a, b)) { *out = b; return 0; }
    } else if (hk_decl_le_fast(b, a)) {
        *out = a;
        return 0;
    }
    return -1;
}

HOL_ALWAYS_INLINE HolTerm *hk_tm_node_fast(HolKernel *k, int kind, HolTerm *l, HolTerm *r,
                                           HolType *type) {
    HolDecl *la = l->anchor, *ra = r->anchor, *anchor;
    if (HOL_LIKELY(la == ra || !ra)) {
        anchor = la;
    } else if (!la) {
        anchor = ra;
    } else if (HOL_LIKELY(la->branch == ra->branch)) {
        anchor = la->bindex >= ra->bindex ? la : ra;
    } else {
        return hk_tm_node(k, kind, l, r, type);
    }
    uint32_t lh = l->height, rh = r->height;
    uint32_t height = (lh > rh ? lh : rh) + 1u;
    HolTerm *tm = k->nursery_ptr;
    if (HOL_LIKELY(tm < k->nursery_end && !k->fail_at && !k->failing &&
                   height <= k->max_depth)) {
        k->nursery_ptr = tm + 1;
        tm->hash = ((l->hash * 2654435761u) ^ (r->hash * 2246822519u) ^
                    ((uint32_t)kind << 28) ^ (height << 16)) &
                   k->hash_mask;
        tm->kind = (uint8_t)kind;
        tm->mark = 0;
        tm->flags = HOL_TMF_ALIVE | HOL_TMF_NURSERY;
        tm->stamp = 0;
        tm->height = height;
        tm->type = type;
        tm->anchor = anchor;
        tm->u.node.l = l;
        tm->u.node.r = r;
        tm->fv_sig = kind == HOL_TM_ABS ? r->fv_sig : (l->fv_sig | r->fv_sig);
        tm->tv_sig = l->tv_sig | r->tv_sig;
        if (HOL_UNLIKELY(lh > 3u && !(l->flags & HOL_TMF_SHARED)))
            l->flags |= (uint16_t)((l->flags & HOL_TMF_HAS_PARENT) + 1u);
        if (HOL_UNLIKELY(rh > 3u && !(r->flags & HOL_TMF_SHARED)))
            r->flags |= (uint16_t)((r->flags & HOL_TMF_HAS_PARENT) + 1u);
        return tm;
    }
    return hk_tm_node(k, kind, l, r, type);
}

HolThm *hk_REFL(HolKernel *k, HolTerm *tm);
HolThm *hk_TRANS(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_MK_COMB(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_ABS(HolKernel *k, HolTerm *v, HolThm *th);
HolThm *hk_BETA(HolKernel *k, HolTerm *tm);
HolThm *hk_ASSUME(HolKernel *k, HolTerm *tm);
HolThm *hk_EQ_MP(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_DEDUCT_ANTISYM_RULE(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_INST_TYPE(HolKernel *k, const HolTyPair *p, size_t n, HolThm *th);
HolThm *hk_INST(HolKernel *k, const HolTmPair *p, size_t n, HolThm *th);

HolThm *hk_REFL_native(HolKernel *k, HolTerm *tm);
HolThm *hk_TRANS_native(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_MK_COMB_native(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_ABS_native(HolKernel *k, HolTerm *v, HolThm *th);
HolThm *hk_BETA_native(HolKernel *k, HolTerm *tm);
HolThm *hk_ASSUME_native(HolKernel *k, HolTerm *tm);
HolThm *hk_EQ_MP_native(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_DEDUCT_ANTISYM_RULE_native(HolKernel *k, HolThm *a, HolThm *b);
HolThm *hk_INST_TYPE_native(HolKernel *k, const HolTyPair *p, size_t n, HolThm *th);
HolThm *hk_INST_native(HolKernel *k, const HolTmPair *p, size_t n, HolThm *th);

/* ---- environments (hol_env.c) ------------------------------------------------ */
HolDecl *hk_lookup_type(HolKernel *k, HolDecl *env, HolName name);
HolDecl *hk_lookup_const(HolKernel *k, HolDecl *env, HolName name);
HolType *hk_mk_type_in(HolKernel *k, HolDecl *env, HolName name,
                        HolType *const *args, uint32_t n);
HolTerm *hk_mk_const_in(HolKernel *k, HolDecl *env, HolName name,
                         const HolTyPair *theta, size_t n);
/* Constant at an explicit instance type (replay form); checks instance. */
HolTerm *hk_mk_const_at(HolKernel *k, HolDecl *env, HolName name, HolType *ty);
HolDecl *hk_env_new_type(HolKernel *k, HolDecl *env, HolName name, uint32_t arity);
HolDecl *hk_env_new_constant(HolKernel *k, HolDecl *env, HolName name, HolType *ty);
HolDecl *hk_env_new_axiom(HolKernel *k, HolDecl *env, HolTerm *tm, HolThm **th);
HolDecl *hk_env_new_definition(HolKernel *k, HolDecl *env, HolTerm *tm, HolThm **th);
HolDecl *hk_env_new_type_definition(HolKernel *k, HolDecl *env, HolName tyname,
                                     HolName absname, HolName repname,
                                     HolThm *witness, HolThm **th1, HolThm **th2);
HolDecl *hk_env_set_policy(HolKernel *k, HolDecl *env, int policy);
int hk_env_init(HolKernel *k);
void hk_env_free_all(HolKernel *k);
bool hk_thm_is_standard(HolKernel *k, HolThm *th);
int hk_decl_standard(HolKernel *k, HolDecl *d); /* 1 yes, 0 no, -1 error */
int hk_env_digest(HolKernel *k, HolDecl *env, uint64_t *out); /* 0, or -1 with status */

/* ---- gc and handles (hol_gc.c) ------------------------------------------------ */
HolKernel *hk_kernel_new_mode(const HolConfig *cfg, RcKernelMode mode);
void hk_mark_type(HolKernel *k, HolType *t);
void hk_mark_term(HolKernel *k, HolTerm *t);
void hk_mark_thm(HolKernel *k, HolThm *t);
void hk_mark_decl(HolKernel *k, HolDecl *d);
int hk_root_add(HolKernel *k, HolRootFn fn, void *ctx);
int hk_root_add_minor(HolKernel *k, HolRootFn fn, HolMinorRootFn minor_fn, void *ctx);
void hk_root_remove(HolKernel *k, HolRootFn fn, void *ctx);
void hk_maybe_gc(HolKernel *k);
HolRef hk_ref_new(HolKernel *k, HolKind kind, void *obj, uint64_t event);
void *hk_ref_get(HolKernel *k, HolRef r, HolKind kind, uint64_t *event);
void hk_handles_free(HolKernel *k);
void hk_ref_drop(HolKernel *k, HolRef ref);
HolKind hk_ref_kind(HolKernel *k, HolRef ref);
int hk_table_insert(HolKernel *k, HolTable *t, void *obj, uint32_t hash);
void hk_table_free(HolKernel *k, HolTable *t);

/* ---- proof journal (hol_export.c) ------------------------------------------------ */
void hk_journal_add(HolKernel *k, uint8_t op, uint64_t serial, HolThm *result,
                    const uint64_t *prem, HolThm *const *pthm, unsigned nprem,
                    void *const *args, uint32_t nargs);
void hk_journal_mark(HolKernel *k);
void hk_journal_free(HolKernel *k);

/* ---- printing (hol_print.c) ---------------------------------------------------- */
typedef struct {
    char *buf;
    size_t len, cap;
    bool failed;    /* allocation failed or, with k, fuel or interrupt stopped it */
    HolKernel *k;   /* allocator and fuel; NULL: plain malloc and no fuel */
    bool hash_only; /* feed fnv instead of appending */
    uint64_t fnv;
} HolStr;
void hk_str_put(HolStr *s, const char *p, size_t n);
void hk_print_name(HolStr *s, const HolNameRec *n);
int hk_print_type(HolKernel *k, HolStr *s, HolType *t);
int hk_print_term(HolKernel *k, HolStr *s, HolTerm *t);
int hk_print_thm(HolKernel *k, HolStr *s, HolThm *th);
int hk_print_thm_alpha(HolKernel *k, HolStr *s, HolThm *th);
int hk_print_term_alpha(HolKernel *k, HolStr *s, HolTerm *t);
/* Parser for the canonical syntax, names resolved in env (tests, data). */
HolType *hk_parse_type(HolKernel *k, HolDecl *env, const char *text, size_t len);
HolTerm *hk_parse_term(HolKernel *k, HolDecl *env, const char *text, size_t len);

#endif /* HOL_INTERNAL_H */
