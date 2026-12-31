#ifndef CETTA_LEAN_FAST_H
#define CETTA_LEAN_FAST_H

/* Algebraically-Scoped Locally-Nameless Split-Slab Lean Kernel
 *
 * Built on shared native/mam/ primitives (cetta_mam_id_table.h,
 * cetta_mam_slab_handles.h, cetta_mam_parallel_prefix.h):
 * 1. Fixed 16-byte FastExpr nodes (4 per 64-byte cache line) with precomputed
 *    saturating loose_bvar_bound (lbb), HAS_FVAR, HAS_PARAM, and structural hash.
 * 2. Three strictly separated slab spaces distinguished by top 2 bits of FExpr:
 *      bit 31=0, bit 30=0 : export slab (contiguous or sparse-mapped ie records)
 *      bit 31=0, bit 30=1 : persistent closed monomorphic interned pool
 *      bit 31=1           : declaration-local ephemeral bump arena (O(1) reset, 0 GC)
 *    HARD INVARIANT: Ephemeral handles (id & FEXPR_EPH_BIT) NEVER enter any
 *    persistent cross-declaration cache, and raw pointers into growable slabs
 *    are NEVER held across any operation that may allocate.
 * 3. 1-based canonical interned FName (0 = FNAME_NONE, 1 = FNAME_ANON) with
 *    O(1) flat name_to_decl[fname] lookup bounded by decl_limit for strict
 *    prefix visibility across both serial and parallel theorem waves.
 * 4. Monotonic per-declaration next_fvar IDs: sibling binders after pop NEVER
 *    reuse an fvar ID, keeping per-decl caches sound with let-values and context.
 * 5. Per-declaration param_epoch stamping: reused export expression IDs under
 *    different levelParams are re-validated against the active parameter list.
 * 6. On-demand compact reconstructible LTT / LTC / LTO / LTR proof trace stream
 *    replayed independently against lean_replay(). */

#include "lean_kernel.h"
#include "lean_arithmetic.h"
#include "big_integer.h"
#include "native/mam/cetta_mam_id_table.h"
#include "native/mam/cetta_mam_slab_handles.h"
#include "native/mam/cetta_mam_parallel_prefix.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* =========================================================================
 * 1. Strategy Configuration
 * ========================================================================= */

typedef struct {
    uint32_t decl_infer_bits;     /* log2 slots for per-decl infer cache (default 17 -> 128K) */
    uint32_t decl_whnf_bits;      /* log2 slots for per-decl whnf cache (default 17 -> 128K) */
    uint32_t decl_defeq_bits;     /* log2 slots for per-decl def_eq cache (default 18 -> 256K) */
    uint32_t pers_whnf_bits;      /* log2 slots for cross-decl closed whnf cache (default 19 -> 512K) */
    uint32_t pers_infer_bits;     /* log2 slots for cross-decl closed infer cache (default 19 -> 512K) */
    uint32_t pers_defeq_bits;     /* log2 slots for cross-decl closed def_eq cache (default 19 -> 512K) */
    uint32_t pers_unfold_bits;    /* log2 slots for cross-decl closed unfold cache (default 18 -> 256K) */
    bool     use_hugepages;       /* opt-in MADV_HUGEPAGE on large slabs/caches */
    bool     emit_trace;          /* emit reconstructible LTT/LTC/LTO/LTR trace bytes */
    bool     decode_only;         /* stop after single-pass decode + slab build (measurement) */
    bool     hash_input;          /* compute SHA-256 of input stream */
    uint64_t max_work;            /* work budget (default UINT64_MAX) */
    bool     per_declaration;     /* reset work budget after each declaration */
    uint32_t num_threads;         /* worker threads for parallel theorem waves (1 = serial) */
    CettaLeanProfile profile;     /* open / standard / sealed */
} CettaLeanStrategy;

static inline CettaLeanStrategy fk_default_strategy(void) {
    return (CettaLeanStrategy){
        .decl_infer_bits  = 17,
        .decl_whnf_bits   = 17,
        .decl_defeq_bits  = 18,
        .pers_whnf_bits   = 19,
        .pers_infer_bits  = 19,
        .pers_defeq_bits  = 19,
        .pers_unfold_bits = 18,
        .use_hugepages    = false,
        .emit_trace       = false,
        .decode_only      = false,
        .hash_input       = false,
        .max_work         = UINT64_MAX,
        .per_declaration  = false,
        .num_threads      = 1u,
        .profile          = CETTA_LEAN_PROFILE_OPEN,
    };
}

/* =========================================================================
 * 2. Handle Spaces & Fixed 16-Byte FastExpr
 * ========================================================================= */

typedef uint32_t FName;   /* 0 = none, 1 = anonymous */
typedef uint32_t FLevel;  /* 0 = zero */
typedef uint32_t FExpr;   /* 0 = none */

#define FNAME_NONE      0u
#define FNAME_ANON      1u
#define FK_WORKER_BIT   0x80000000u  /* worker-local fl_pool / bigs / bytes offset tag */

#define FEXPR_NONE      CETTA_MAM_SLAB_NONE
#define FEXPR_EPH_BIT   CETTA_MAM_SLAB_EPH_BIT
#define FEXPR_PERS_BIT  CETTA_MAM_SLAB_PERS_BIT
#define FEXPR_IDX_MASK  CETTA_MAM_SLAB_IDX_MASK

static inline bool fexpr_is_eph(FExpr e)  { return cetta_mam_handle_is_eph(e); }
static inline bool fexpr_is_pers(FExpr e) { return cetta_mam_handle_is_pers(e); }
static inline bool fexpr_is_exp(FExpr e)  { return cetta_mam_handle_is_export(e); }

typedef enum {
    FE_NONE = 0,
    FE_BVAR,    /* a = idx, b = 0, extra = hash */
    FE_FVAR,    /* a = fvar_id (monotonic per decl), b = 0, extra = hash */
    FE_SORT,    /* a = FLevel, b = 0, extra = hash */
    FE_CONST,   /* a = canonical FName, b = level0 (if extra==1) or us_off (if extra>=2), extra = us_count */
    FE_APP,     /* a = fn, b = arg, extra = hash */
    FE_LAM,     /* a = dom, b = body, extra = hash */
    FE_PI,      /* a = dom, b = body, extra = hash */
    FE_LET,     /* a = type, b = val, extra = body */
    FE_PROJ,    /* a = canonical struct FName, b = field_idx, extra = obj */
    FE_NAT,     /* a = u32 val (if FE_F_SMALL_NAT) or big_idx, b = 0, extra = hash */
    FE_STR,     /* a = byte_off, b = byte_len, extra = hash */
    FE_BYTES    /* a = byte_off, b = byte_len, extra = hash */
} FExprTag;

enum {
    FE_F_HAS_FVAR  = 1u << 0,
    FE_F_HAS_PARAM = 1u << 1,
    FE_F_SMALL_NAT = 1u << 2,
    FE_F_LET_FVAR  = 1u << 3,
    FE_F_SEEN      = 1u << 4, /* referenced >= 1 time in its slab */
    FE_F_SHARED    = 1u << 5, /* export DAG sharing hint (spine breaking) */
    FE_F_CANON     = 1u << 6, /* ephemeral slab only: node + all descendants are canonical in eph_dedup */
    FE_F_DAG       = 1u << 7  /* node has in-degree >= 2 (walk_memo needed across all 3 slabs!) */
};

typedef struct {
    uint32_t a;
    uint32_t b;
    uint32_t extra;
    uint16_t lbb;
    uint8_t  tag;
    uint8_t  flags;
} FastExpr;

_Static_assert(sizeof(FastExpr) == 16, "FastExpr must be 16 bytes (4 per cache line)");

/* =========================================================================
 * 3. Canonical Interned Names & Universe Levels
 * ========================================================================= */

typedef enum { FN_ANON = 0, FN_STR = 1, FN_NUM = 2, FN_BIGNUM = 3 } FNameKind;

typedef struct {
    FName    parent;
    uint32_t off;       /* byte offset into str_pool (FN_STR) or low32 of num (FN_NUM) */
    uint32_t len_hi;    /* str_len (FN_STR) or high32 of num (FN_NUM) */
    uint32_t hash;      /* 32-bit mix; bit 31 unused, kind stored separately */
    uint8_t  kind;
    uint8_t  pad[3];
} FastName;

typedef enum { FL_ZERO = 0, FL_SUCC = 1, FL_MAX = 2, FL_IMAX = 3, FL_PARAM = 4 } FLevelTag;

typedef struct {
    uint32_t a;         /* sub-level (SUCC/MAX/IMAX) or canonical FName (PARAM) */
    uint32_t b;         /* second sub-level (MAX/IMAX) */
    uint32_t hash;
    uint32_t nf_off;    /* normal form offset in nf_pool + 1 (0 = uncomputed) */
    uint16_t nf_len;    /* number of summands in normal form */
    uint8_t  tag;
    uint8_t  flags;     /* bit 0 = has_param, bit 1 = is_pos, bit 2 = is_pos_known */
} FastLevel;

/* Guarded summand for exact antichain level normalization (matching lean_level.c):
 * (guard[guard_off..guard_off+guard_len], base_param_or_0, offset). */
typedef struct {
    uint32_t guard_off;
    uint16_t guard_len;
    uint16_t pad;
    FName    base;      /* 0 = anonymous (constant) */
    uint32_t offset;
} FLSummand;

/* =========================================================================
 * 4. Export ID Index (shared native/mam/cetta_mam_id_table.h)
 * ========================================================================= */

typedef CettaMamIdSlot  FastIdSlot;
typedef CettaMamIdTable FastIdTable;

/* =========================================================================
 * 5. Declarations, Context, Caches & Proof Trace
 * ========================================================================= */

typedef struct {
    FName    constructor;
    FExpr    value;
    uint32_t fields;
} FastEquation;

typedef struct {
    LeanDeclKind  kind;
    FName         name;
    uint32_t      params_off;   /* slice in fn_pool */
    uint32_t      params_count;
    FExpr         type;
    FExpr         value;
    FExpr         lam_body;     /* value after stripping leading lam_arity FE_LAMs (LD_DEF) */
    FName         body_head;    /* FE_CONST spine head of lam_body (0 if non-const head) */
    uint16_t      lam_arity;    /* leading FE_LAM count of value (capped at UINT16_MAX) */
    FName         family;
    uint32_t      members_off;  /* slice in fn_pool */
    uint32_t      members_count;
    uint32_t      ctors_off;    /* slice in fn_pool */
    uint32_t      ctors_count;
    uint32_t      field_lvls_off;   /* slice in fl_pool */
    uint32_t      field_lvls_count;
    uint64_t      field_uses_mask;  /* fast mask for <=64 fields */
    uint8_t      *field_uses_ext;   /* heap fallback if >64 fields */
    FLevel        level;            /* family result sort level */
    uint32_t      num_params, indices, fields, ordinal, nested, motives, minors;
    uint64_t      height;
    unsigned      features;
    bool          recursive, reflexive, singleton, hidden, unmentioned;
    unsigned      arithmetic;
    uint32_t      radix_val;        /* small u32 or k->bigs[] index when radix_kind != 0 */
    uint8_t       radix_kind;       /* 0 = none, 1 = small u32, 2 = k->bigs[radix_val] */
    FName         lookup_ctor;
    uint32_t      lookup_arity;
    uint64_t      prop_args;        /* hint bitmask: arg j is Prop-typed */
    uint32_t      pi_arity;         /* leading FE_PI count of d->type */
    bool          visible_data;     /* precomputed is_visible_data_type(k, d->type, 0) */
    FastEquation *rules;
    uint32_t      rule_count;
    uint32_t      decl_epoch;       /* monotonic admission serial (never reused on rollback) */
} FastDecl;

typedef struct {
    FExpr    type;
    FExpr    val;       /* 0 if non-let binding */
    FExpr    fve;       /* cached canonical FE_FVAR ephemeral handle (0 if not yet materialized) */
    uint32_t depth;     /* 0 = outermost */
    bool     active;
} FastLocal;

/* Reconstructible elementary proof trace opcodes */
typedef enum {
    /* Typing check opcodes */
    FTC_EXACT = 1,
    FTC_CONV  = 2,
    /* Typing inference opcodes */
    FTT_VAR   = 1,
    FTT_SORT  = 2,
    FTT_CONST = 3,
    FTT_LIT   = 4,
    FTT_APP   = 5,
    FTT_LAM   = 6,
    FTT_PI    = 7,
    FTT_LET   = 8,
    FTT_PROJ  = 9,
    FTT_CONV_RED  = 10,
    FTT_CONV_PROP = 11,
    FTT_MEMO_DEF  = 12,
    FTT_MEMO_DEF_CLOSED = 13,
    FTT_MEMO_REF  = 14,
    /* Conversion opcodes */
    FTO_REFL      = 1,
    FTO_L_REDUCE  = 2,
    FTO_R_REDUCE  = 3,
    FTO_LR_REDUCE = 4,
    FTO_SORT      = 5,
    FTO_CONST     = 6,
    FTO_APP       = 7,
    FTO_APP_N     = 8,
    FTO_PI        = 9,
    FTO_LAM       = 10,
    FTO_PROJ      = 11,
    FTO_IRREL     = 12,
    FTO_ETA_L     = 13,
    FTO_ETA_R     = 14,
    FTO_STRUCT_L  = 15,
    FTO_STRUCT_R  = 16,
    FTO_UNIQUE    = 17,
    FTO_LIT_L     = 18,
    FTO_LIT_R     = 19,
    FTO_COMPUTE   = 20,
    FTO_OFFSET_L  = 21,
    FTO_OFFSET_R  = 22,
    FTO_SYMM      = 23,
    FTO_MEMO_DEF  = 24,
    FTO_MEMO_DEF_CLOSED = 25,
    FTO_MEMO_REF  = 26,
    /* Head reduction step opcodes */
    FTR_END       = 0,
    FTR_BETA      = 1,
    FTR_ZETA      = 2,
    FTR_DELTA     = 3,
    FTR_LOOKUP    = 4,
    FTR_FIELD     = 5,
    FTR_IOTA      = 6,
    FTR_QUOT      = 7,
    FTR_HEAD_APP  = 8,
    FTR_COMPUTE   = 9,
    FTR_OFFSET    = 10,
    FTR_LITERAL   = 11,
    FTR_REVEAL    = 12,
    FTR_STRUCT    = 13,
    FTR_K_IOTA    = 14,
    FTR_PROJ_STEP = 15,
    FTR_OBSERVE   = 16,
    FTR_ETA       = 17,
    FTR_MEMO_DEF  = 18,
    FTR_MEMO_DEF_CLOSED = 19,
    FTR_MEMO_REF  = 20
} FastTraceOp;

typedef struct {
    uint8_t *data;
    size_t   len, cap;
    bool     oom;
    bool     has_back; /* true if any FTO_R_REDUCE or FTO_SYMM was emitted (not LE_FORWARD) */
} FastTraceBuf;

/* Shared native/mam stamped cache slot types */
typedef CettaMamEphSlot FastEphSlot;
typedef CettaMamCache1  FastCache1;
typedef CettaMamCache2  FastCache2;

/* Lossless stamped linear-probing canonicalization map: FExpr -> canonical FE_F_CANON eph FExpr */
typedef struct {
    FExpr    key;
    FExpr    val;
    uint32_t stamp;
} FastCanonSlot;

/* Stamped universe-instantiation cache slot (60 bytes <= 1 cache line! Overflow pool for >5) */
#define FAST_LVL_INLINE 5u
typedef struct {
    FExpr    expr;
    FExpr    result;
    uint32_t stamp;
    uint32_t count;     /* > FAST_LVL_INLINE => p[0]=p_off, v[0]=v_off in overflow pool */
    uint32_t key_hash;
    FName    p[FAST_LVL_INLINE];
    FLevel   v[FAST_LVL_INLINE];
} FastLvlCache;

/* Stamped canonical free-variable interning slot:
 * Keyed by (depth, type, val) per declaration so identical binder telescopes
 * reuse the exact same fvar_id across sibling lambdas/pis and def_eq checks,
 * while distinct depths, types, or let-values NEVER alias! */
typedef struct {
    uint32_t depth;
    FExpr    type;
    FExpr    val;
    uint32_t fvar_id;
    uint32_t stamp;
} FastFVarCache;

/* Expansion cycle guard (matches LeanExpansion in lean_search.c) */
typedef struct FastExpansion {
    FExpr a, b;
    struct FastExpansion *parent;
} FastExpansion;

/* Stage instrumentation counters */
typedef struct {
    uint64_t names_read, levels_read, exprs_read;
    uint64_t decls_admitted, decls_skipped;
    uint64_t infer_calls, infer_hits, infer_pers_hits;
    uint64_t whnf_calls, whnf_hits, whnf_pers_hits;
    uint64_t defeq_calls, defeq_hits, defeq_pers_hits, defeq_hash_ne;
    uint64_t inst_calls, inst_nodes_alloc, inst_lbb_skips;
    uint64_t eph_peak, eph_total_alloc, pers_alloc;
    uint64_t trace_bytes_total, trace_decls;
    uint64_t work_total;
    uint64_t max_work, max_proofs;
    size_t   max_work_line, max_proofs_line, peak_terms;
    FName    max_work_name;
    double   decode_ms, check_ms, total_ms;
} FastStats;

/* Declaration trace callback for streaming independent replay audit */
typedef bool (*FastDeclAuditFn)(void *ctx, size_t decl_idx, const FastDecl *d,
                                const uint8_t *type_trace, size_t type_len,
                                const uint8_t *val_trace, size_t val_len);

typedef struct FastKernel {
    /* Branchless 4-way slab dispatch table at offset 0:
     * 0 = exp_exprs, 1 = pers_exprs, 2 = eph_exprs, 3 = eph_exprs */
    FastExpr *slabs[4];
    CettaLeanStrategy strat;
    const LeanVersion *version;

    /* Verdict & resource state */
    LeanVerdict status;
    LeanLimit   limit;
    const char *reason;
    const char *doubt;
    bool        document;
    bool        hidden;
    unsigned    skipped_literals;
    uint64_t    remaining, work, attempt, attempt_truncations;
    uint32_t    attempts;
    size_t      line, checked;
    uintptr_t   stack_anchor;
    size_t      stack_budget;
    uint8_t     quot_seen;
    uint8_t     pending_quot;

    /* String / byte pool */
    char   *bytes;
    size_t  bytes_len, bytes_cap;

    /* Canonical interned names + O(1) name_to_decl map */
    FastName *names;
    uint32_t  names_len, names_cap;
    uint32_t *name_hash;
    uint32_t  name_hash_cap;
    uint32_t *name_to_decl;     /* 1-based index into decls[] (0 = unadmitted) */
    uint32_t *param_mark;       /* param_mark[fname] == param_epoch iff in active levelParams */
    uint32_t *param_slot;       /* slot index in active levelParams */
    uint32_t  param_epoch;
    uint32_t  next_param_epoch;
    FName    *fn_pool;          /* slices of FName (decl params, members, ctors) */
    uint32_t  fn_pool_len, fn_pool_cap;

    /* Canonical interned levels + antichain normal-form pools */
    FastLevel *levels;
    uint32_t   levels_len, levels_cap;
    uint32_t  *level_hash;
    uint32_t   level_hash_cap;
    FLevel    *fl_pool;         /* slices of FLevel (const us, ctor field_levels) */
    uint32_t   fl_pool_len, fl_pool_cap;
    FLSummand *nf_pool;
    uint32_t   nf_pool_len, nf_pool_cap;
    FName     *guard_pool;
    uint32_t   guard_pool_len, guard_pool_cap;
    uint32_t  *lvl_scope_mark;  /* lvl_scope_mark[fl] == param_epoch iff well-scoped */
    uint32_t   lvl_scope_cap;
    FastCache1 *scope_memo;     /* non-ephemeral exprs proved well-scoped under param_epoch */
    uint32_t   scope_memo_mask;
    struct {
        FName    params[8];
        uint32_t count;
        uint32_t epoch;
    } scope_cache[16];
    uint32_t   scope_cache_next;

    /* Three strictly separated 16-byte FastExpr slabs */
    FastExpr  *exp_exprs;       /* export slab: 1-based index (0 unused) */
    uint32_t   exp_len, exp_cap;
    FastExpr  *pers_exprs;      /* persistent promoted closed pool: 1-based */
    uint32_t   pers_len, pers_cap;
    uint32_t  *pers_hash;       /* hash-cons table for pers_exprs */
    uint32_t   pers_hash_cap;
    FastExpr  *eph_exprs;       /* declaration-local ephemeral bump arena: 1-based */
    uint32_t   eph_len, eph_cap;

    /* BigInt pool for large FE_NAT (>= 2^32) */
    CettaBigInteger *bigs;
    uint32_t         bigs_len, bigs_cap;

    /* Well-known canonical names */
    FName n_nat, n_nat_zero, n_nat_succ, n_bool, n_true, n_false;
    FName n_string, n_string_of_list, n_list, n_cons, n_nil, n_char, n_char_of_nat;
    FName n_eq, n_quot[4];
    FName n_byte_array, n_byte_size, n_byte_get, n_byte, n_byte_of_nat, n_array_of_list;
    FName n_nested, n_opt_param, n_auto_param, n_out_param, n_semi_out_param;
    FName n_propext, n_iff, n_classical_choice, n_nonempty, n_quot_sound, n_intro;

    /* Pre-built persistent closed constants (created once) */
    FExpr e_prop;               /* Sort 0 */
    FExpr e_type0;              /* Sort 1 */
    uint32_t nat_ok_epoch, str_ok_epoch, bytes_ok_epoch;
    FExpr e_nat_pers, e_str_pers, e_bytes_pers;

    /* Admitted declarations (1-based via name_to_decl; 0-based in decls[]) */
    FastDecl *decls;
    uint32_t  decl_count, decl_cap;
    uint32_t  decl_limit;       /* max 1-based decl id visible (UINT32_MAX on master; job.idx on worker) */
    uint32_t  next_decl_epoch;  /* monotonically increasing; never reused across rollback */

    /* Worker-private overflow pools & thread-local persistent closed-mono caches */
    bool                   is_worker;
    const _Atomic size_t  *wave_first_fail;
    size_t                 wave_job_idx;
    FLevel                *w_fl_pool;
    uint32_t               w_fl_len, w_fl_cap;
    CettaBigInteger       *w_bigs;
    uint32_t               w_bigs_len, w_bigs_cap;
    char                  *w_bytes;
    uint32_t               w_bytes_len, w_bytes_cap;
    uint32_t               w_param_cap;
    FastCache1            *w_pers_infer;
    uint32_t               w_pers_infer_mask;
    FastCache1            *w_pers_whnf;
    uint32_t               w_pers_whnf_mask;
    FastCache1            *w_pers_unfold;
    uint32_t               w_pers_unfold_mask;
    FastCache2            *w_pers_defeq;
    uint32_t               w_pers_defeq_mask;

    /* Failure-only diagnostic residual capture (zero cost on accepted files) */
    bool             diag_recording;
    FExpr            diag_lhs, diag_rhs;
    uint8_t         *diag_failed_exp;  /* temporary bitset during fk_diagnose (NULL normally) */
    uint32_t         diag_failed_len;

    /* Local context & delayed binder-to-fvar environment for O(N) infer/check */
    uint32_t   cur_params_off;
    uint32_t   cur_params_count;
    FastLocal *lctx;            /* indexed by monotonic fvar_id (0 .. next_fvar-1) */
    uint32_t   next_fvar, lctx_cap;
    uint32_t   lctx_depth;      /* current active binder depth */
    uint32_t  *lctx_stack;      /* stack of active fvar_ids (depth 0 .. lctx_depth-1) */
    uint32_t   lctx_stack_cap;
    FExpr     *benv;            /* flat stack of active delayed FE_FVAR handles */
    uint32_t   benv_len, benv_cap;
    uint32_t   benv_epoch;      /* monotonic scope epoch for collision-free open DAG cache */
    uint32_t   decl_benv_inst_eph; /* per-decl eager binder-instantiation eph budget */
    FastCache1 *env_infer;      /* 2-way stamped (e, benv_epoch) infer cache for open DAGs */
    uint32_t   env_infer_mask;

    /* Per-declaration stamped caches (reset in O(1) via decl_stamp++) */
    uint32_t      decl_stamp;
    FastCache1   *decl_infer;
    uint32_t      decl_infer_mask;
    FastCache1   *decl_whnf;
    uint32_t      decl_whnf_mask;
    FastCache2    *decl_defeq;
    uint32_t       decl_defeq_mask;
    FastCanonSlot *decl_canon;
    uint32_t       decl_canon_mask;
    uint32_t       decl_canon_used;
    FastCache2   *decl_unfinished;
    uint32_t      decl_unfinished_mask, decl_unfinished_used;
    FastCache1   *decl_head;
    uint32_t      decl_head_mask;
    FastCache1   *decl_unfold;
    uint32_t      decl_unfold_mask;
    FastCache1   *decl_unit;
    uint32_t      decl_unit_mask;
    FastFVarCache *decl_fvar;
    uint32_t       decl_fvar_mask;
    FastLvlCache  *decl_inst_lvl;
    uint32_t      decl_inst_lvl_mask;
    FName        *decl_lvl_fn;
    uint32_t      decl_lvl_fn_len, decl_lvl_fn_cap;
    FLevel       *decl_lvl_fl;
    uint32_t      decl_lvl_fl_len, decl_lvl_fl_cap;
    FastEphSlot  *eph_dedup;
    uint32_t      eph_dedup_mask;
    uint32_t      eph_dedup_limit;
    uint32_t      eph_epoch;
    uint32_t      eph_stamp_hi;

    /* Persistent cross-declaration closed-monomorphic caches (invalidated on rollback via cache_epoch++) */
    uint32_t      cache_epoch;
    FastCache1   *pers_infer;
    uint32_t      pers_infer_mask;
    FastCache1   *pers_whnf;
    uint32_t      pers_whnf_mask;
    FastCache2   *pers_defeq;
    uint32_t      pers_defeq_mask;
    FastCache1   *pers_unfold;
    uint32_t      pers_unfold_mask;
    FastCache1   *pers_head;
    uint32_t      pers_head_mask;
    FastLvlCache *pers_inst_lvl;
    uint32_t      pers_inst_lvl_mask;
    uint32_t     *lvl_seen;         /* 2-hit admission filter for pers_inst_lvl promotion */
    uint32_t      lvl_seen_mask;
    uint32_t     *pers_seen;        /* 2-hit admission filter for pers_infer/whnf/unfold/head */
    uint32_t      pers_seen_mask;
    FName        *pers_lvl_fn;
    uint32_t      pers_lvl_fn_len, pers_lvl_fn_cap;
    FLevel       *pers_lvl_fl;
    uint32_t      pers_lvl_fl_len, pers_lvl_fl_cap;

    /* DAG-memoization scratch table for fe_inst_rev / fe_inst_levels / fe_abstract / well_scoped */
    uint32_t    walk_stamp;
    FastCache1 *walk_memo;
    uint32_t    walk_memo_mask;

    /* Expansion recursion guard & call-by-need observation evaluator */
    FastExpansion    *expanding;
    struct FastEval  *eval;
    FExpr             observed;
    bool              checking_equations;
    bool              lvl_rebuild;

    /* Proof trace buffers (per declaration) */
    FastTraceBuf   trace_type;
    FastTraceBuf   trace_val;
    FastDeclAuditFn audit_fn;
    void          *audit_ctx;

    /* Input SHA-256 digest, roots, attempted name & stats */
    char      digest[65];
    FName     attempted_name;
    FName    *roots;
    uint32_t  root_count, root_cap;
    FExpr     last_form_expr;
    uint64_t  last_form_prop_mask;
    FastStats stats;
} FastKernel;

static inline uint64_t fk_proof_steps(const FastKernel *k) {
    return k->stats.infer_calls + k->stats.defeq_calls + k->stats.whnf_calls + k->checked;
}

/* =========================================================================
 * 6. Inline FastExpr Access & Work Budget
 * ========================================================================= */

static inline const FastExpr *fk_node(const FastKernel *k, FExpr e) {
    return &k->slabs[e >> 30][e & FEXPR_IDX_MASK];
}

static inline bool fk_is_closed(const FastKernel *k, FExpr e) {
    const FastExpr *n = fk_node(k, e);
    return n->lbb == 0 && !(n->flags & FE_F_HAS_FVAR);
}

static inline bool fk_is_closed_mono(const FastKernel *k, FExpr e) {
    const FastExpr *n = fk_node(k, e);
    return n->lbb == 0 && !(n->flags & (FE_F_HAS_FVAR | FE_F_HAS_PARAM));
}

static inline const FastDecl *fk_find_decl(const FastKernel *k, FName name) {
    if (__builtin_expect(!name || name >= k->names_len, 0)) return NULL;
    uint32_t id = k->name_to_decl[name];
    return (id && id <= k->decl_limit) ? &k->decls[id - 1u] : NULL;
}

static inline const FLevel *fk_fl_ptr(const FastKernel *k, uint32_t off) {
    return (off & FK_WORKER_BIT) ? &k->w_fl_pool[off & ~FK_WORKER_BIT] : &k->fl_pool[off];
}

static inline const FLevel *fk_const_levels(const FastKernel *k, const FastExpr *n,
                                            FLevel *inline_buf, uint32_t *out_count) {
    uint32_t c = n->extra;
    *out_count = c;
    if (c == 0) return NULL;
    if (c == 1) { *inline_buf = n->b; return inline_buf; }
    return fk_fl_ptr(k, n->b);
}

static inline const char *fk_bytes_ptr(const FastKernel *k, uint32_t off) {
    return (off & FK_WORKER_BIT) ? (k->w_bytes + (off & ~FK_WORKER_BIT)) : (k->bytes + off);
}

static inline const CettaBigInteger *fk_big_ptr(const FastKernel *k, uint32_t idx) {
    return (idx & FK_WORKER_BIT) ? &k->w_bigs[idx & ~FK_WORKER_BIT] : &k->bigs[idx];
}

bool fk_fail(FastKernel *k, LeanVerdict status, const char *reason);

/* No axiom is inspected under the sealed policy. A policy that admits
 * a reserved name requires its canonical statement, even in open mode. */
static inline bool fk_axiom_denied(FastKernel *k, FName name) {
    bool reserved = name == k->n_propext || name == k->n_classical_choice || name == k->n_quot_sound;
    return fk_fail(k, reserved && k->strat.profile != CETTA_LEAN_PROFILE_SEALED ? LEAN_REFUSE : LEAN_DECLINE,
                   "axiom policy or statement");
}
bool fk_give_up(FastKernel *k, LeanLimit limit, const char *reason);
bool fk_tick_slow(FastKernel *k, uintptr_t frame, bool ticked);

static inline __attribute__((always_inline)) bool fk_tick(FastKernel *k) {
    if (__builtin_expect(k->status != LEAN_ACCEPT || !k->remaining, 0))
        return fk_tick_slow(k, (uintptr_t)__builtin_frame_address(0), false);
    k->remaining -= (k->remaining != UINT64_MAX);
    uint64_t w = ++k->work;
    if (__builtin_expect((w & 1023u) == 0, 0))
        return fk_tick_slow(k, (uintptr_t)__builtin_frame_address(0), true);
    return true;
}

/* =========================================================================
 * 7. Core API (lean_fast_core.c, lean_fast_parse.c, lean_fast_check.c)
 * ========================================================================= */

bool  fk_init(FastKernel *k, const CettaLeanStrategy *strat);
void  fk_destroy(FastKernel *k);
bool  fk_worker_init(FastKernel *w, const FastKernel *master);
bool  fk_worker_sync_wave(FastKernel *w, const FastKernel *master);
void  fk_worker_destroy(FastKernel *w);
void  fk_set_params(FastKernel *k, uint32_t params_off, uint32_t params_count);
void  fk_begin_decl(FastKernel *k, uint32_t params_off, uint32_t params_count);
void  fk_reset_eph(FastKernel *k);
void  fk_bump_decl_stamp(FastKernel *k);
void  fk_reset_pers_working_set(FastKernel *k);
void  fk_restore(FastKernel *k, uint32_t before_count, uint8_t before_quot);

/* Names */
FName fk_name_str(FastKernel *k, FName parent, const char *s, size_t len);
FName fk_name_num(FastKernel *k, FName parent, uint64_t num);
FName fk_name_bignum(FastKernel *k, FName parent, const char *digits, size_t len);
FName fk_name_cstr(FastKernel *k, const char *dotted);
FName fk_name_suffix(FastKernel *k, FName base, const char *s);
uint32_t fk_push_names(FastKernel *k, const FName *items, uint32_t count);

/* Levels */
FLevel fk_lvl_zero(void);
FLevel fk_lvl_succ(FastKernel *k, FLevel a);
FLevel fk_lvl_max(FastKernel *k, FLevel a, FLevel b);
FLevel fk_lvl_imax(FastKernel *k, FLevel a, FLevel b);
FLevel fk_lvl_param(FastKernel *k, FName name);
uint32_t fk_push_levels(FastKernel *k, const FLevel *items, uint32_t count);
bool   fk_lvl_le(FastKernel *k, FLevel a, FLevel b);
bool   fk_lvl_eq(FastKernel *k, FLevel a, FLevel b);
bool   fk_lvls_eq(FastKernel *k, const FLevel *a, const FLevel *b, uint32_t n);
bool   fk_lvl_is_pos(FastKernel *k, FLevel u);
bool   fk_lvl_is_nonzero(FastKernel *k, FLevel u);
FLevel fk_lvl_rebuild_max(FastKernel *k, FLevelTag op, FLevel a, FLevel b);
FLevel fk_lvl_product(FastKernel *k, FLevel a, FLevel b);
FLevel fk_lvl_subst(FastKernel *k, FLevel u, const FName *params, const FLevel *vals, uint32_t n);
bool   fk_lvl_well_scoped(FastKernel *k, FLevel u);

/* Expressions (target_slab: 0=export, 1=ephemeral, 2=persistent) */
void fk_mark_exp_ref(FastKernel *k, FExpr e);
FExpr fk_mk_bvar(FastKernel *k, uint32_t idx, int slab);
FExpr fk_mk_fvar(FastKernel *k, uint32_t fvar_id);
FExpr fk_mk_sort(FastKernel *k, FLevel u, int slab);
FExpr fk_mk_const(FastKernel *k, FName name, const FLevel *us, uint32_t n, int slab);
FExpr fk_mk_app(FastKernel *k, FExpr fn, FExpr arg, int slab);
FExpr fk_mk_lam(FastKernel *k, FExpr dom, FExpr body, int slab);
FExpr fk_mk_pi(FastKernel *k, FExpr dom, FExpr body, int slab);
FExpr fk_mk_let(FastKernel *k, FExpr type, FExpr val, FExpr body, int slab);
FExpr fk_mk_proj(FastKernel *k, FName sname, uint32_t idx, FExpr obj, int slab);
FExpr fk_mk_nat_u32(FastKernel *k, uint32_t v, int slab);
FExpr fk_mk_nat_str(FastKernel *k, const char *digits, size_t len, int slab);
FExpr fk_mk_nat_big(FastKernel *k, const CettaBigInteger *v, int slab);
FExpr fk_mk_str(FastKernel *k, const char *data, size_t len, int slab);
FExpr fk_mk_bytes(FastKernel *k, const uint8_t *data, size_t len, int slab);
FExpr fk_apply_spine(FastKernel *k, FExpr fn, const FExpr *args, uint32_t n, int slab);
FExpr fk_promote_closed(FastKernel *k, FExpr e);
FExpr fk_promote_closed_any(FastKernel *k, FExpr e);

enum { FKM_SCOPE = 64, FKM_STACK = 64, FKM_TURNS = 128, FKM_LSCOPE = 32 };
typedef struct { uint32_t params_off; FLevel v[8]; uint8_t n; } FDelayedLvl;
typedef struct { FExpr code; uint16_t scope; uint16_t lscope; } FDelayedTerm;
typedef struct { FDelayedTerm arg; uint16_t outer; } FDelayedBind;

/* Structural equality, binders & universe instantiation */
uint32_t fk_expr_hash(const FastKernel *k, FExpr e);
bool     fk_expr_eq_slow(FastKernel *k, FExpr a, FExpr b);
static inline __attribute__((always_inline)) bool fk_expr_eq(FastKernel *k, FExpr a, FExpr b) {
    if (a == b) return true;
    const FastExpr *na = fk_node(k, a), *nb = fk_node(k, b);
    if (na->tag != nb->tag || na->lbb != nb->lbb) return false;
    if ((na->flags & nb->flags & FE_F_CANON) != 0) return false;
    if (na->tag <= FE_SORT) return na->a == nb->a;
    if (na->tag >= FE_APP && na->tag <= FE_PI && na->extra != nb->extra) return false;
    return fk_expr_eq_slow(k, a, b);
}
typedef struct { const FName *p; const FLevel *v; uint32_t n; } FLevelSubst;

FExpr    fk_inst_rev(FastKernel *k, FExpr e, const FExpr *vals, uint32_t n);
FExpr    fk_inst1(FastKernel *k, FExpr e, FExpr val);
FExpr    fk_inst_rev_lvl(FastKernel *k, FExpr e, const FExpr *vals, uint32_t n,
                         const FLevelSubst *ls);
FExpr    fk_materialize_delayed(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                                FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope);
FExpr    fk_materialize_delayed_stamped(FastKernel *k, const FDelayedBind *env, const FDelayedLvl *lenvs,
                                        FExpr *mat_env, FExpr code, uint32_t scope, uint32_t lscope,
                                        uint32_t *stamp_io);
bool     fk_eq_tmpl_tmpl(FastKernel *k, FExpr a_tmpl, const FExpr *a_args, uint32_t a_n,
                         FExpr b_tmpl, const FExpr *b_args, uint32_t b_n);
bool     fk_eq_tmpl_lvl(FastKernel *k,
                        FExpr a_tmpl, const FExpr *a_args, uint32_t a_n, const FLevelSubst *als,
                        FExpr b_tmpl, const FExpr *b_args, uint32_t b_n, const FLevelSubst *bls);
FExpr    fk_abstract(FastKernel *k, FExpr e, const uint32_t *fvars, uint32_t n);
FExpr    fk_inst_levels(FastKernel *k, FExpr e, const FName *params, const FLevel *vals, uint32_t n);
FExpr    fk_inst_levels_probe(FastKernel *k, FExpr e, const FName *params, const FLevel *vals, uint32_t n, bool *out_hot);
bool     fk_well_scoped(FastKernel *k, FExpr e);
uint32_t fk_exact_lbb(FastKernel *k, FExpr e);
bool     fk_closed_check(FastKernel *k, FExpr e);

static inline bool fk_is_closed_exact(FastKernel *k, FExpr e) {
    const FastExpr *n = fk_node(k, e);
    if (n->flags & FE_F_HAS_FVAR) return false;
    return n->lbb == 0 || (n->lbb == 65535u && fk_exact_lbb(k, e) == 0);
}

/* Local context */
uint32_t fk_push_local(FastKernel *k, FExpr type, FExpr val);
void     fk_pop_local(FastKernel *k, uint32_t fvar_id);

/* Export ID Table */
void     fk_id_table_free(FastIdTable *t);
bool     fk_id_table_append(FastKernel *k, FastIdTable *t, uint64_t id, uint32_t val);
bool     fk_id_table_get(const FastIdTable *t, uint64_t id, uint32_t *out);

/* Trace buffer */
void     fk_trace_free(FastTraceBuf *b);
bool     fk_trace_u8(FastTraceBuf *b, uint8_t v);
bool     fk_trace_uleb(FastTraceBuf *b, uint32_t v);
bool     fk_trace_bytes(FastTraceBuf *b, const uint8_t *src, size_t n);

/* Kernel checking & admission (lean_fast_check.c) */
FExpr fk_infer(FastKernel *k, FExpr e, FastTraceBuf *tr);
bool  fk_check(FastKernel *k, FExpr e, FExpr expected, FastTraceBuf *tr);
FExpr fk_whnf(FastKernel *k, FExpr e, FastTraceBuf *tr);
FExpr fk_whnf_core(FastKernel *k, FExpr e, bool unfold_defs, FastTraceBuf *tr);
FExpr fk_head_step(FastKernel *k, FExpr e, bool unfold_defs, FExpr *force);
FExpr fk_unfold_once(FastKernel *k, FExpr e);
bool  fk_def_eq(FastKernel *k, FExpr a, FExpr b, FastTraceBuf *tr);
bool  fk_admit_decl(FastKernel *k, FastDecl *d);
bool  fk_check_thm_decl(FastKernel *k, const FastDecl *d, uint32_t decl_limit, uint64_t budget);
bool  fk_diagnose(FastKernel *k, FExpr term, FExpr expected);
bool  fk_admit_inductive(FastKernel *k, FastDecl *decls, uint32_t n_fam, uint32_t n_ctor, uint32_t n_rec);
bool  fk_admit_quot(FastKernel *k, const FastDecl *d);
bool  fk_quot_record(FastKernel *k, const FastDecl *d);
bool  fk_is_quot_name(const FastKernel *k, FName name);
bool  fk_install_decl(FastKernel *k, const FastDecl *d);
bool  fk_decode_nat(const FastKernel *k, FExpr e, CettaBigInteger *out);
bool  fk_equality_installed(FastKernel *k);
FLevel fk_major_level(FastKernel *k, const FastDecl *rec, const FLevel *us, uint32_t uc);
bool  fk_data_family(FastKernel *k, const FastDecl *fam);
bool  fk_rec_computes(const FastKernel *k, const FastDecl *rec);
const FastEquation *fk_find_rec_rule(const FastDecl *rec, FName ctor);

/* Literal arithmetic & recognition (lean_fast_lit.c) */
bool  fk_compute_nat(FastKernel *k, unsigned op, uint8_t radix_kind, uint32_t radix_val,
                     const CettaBigInteger *x, const CettaBigInteger *y,
                     CettaBigInteger *z, FName *out_bool);
bool  fk_natural_operation(FastKernel *k, const FastDecl *d, uint32_t n);
FExpr fk_literal_type(FastKernel *k, FExpr src);
FExpr fk_natural_reduce(FastKernel *k, FExpr src, bool expand);

/* Call-by-need observation evaluator (lean_fast_observe.c) */
bool  fk_observe(FastKernel *k, FExpr expr, FExpr expected);
FExpr fk_observed_number(FastKernel *k, FExpr expr);
FExpr fk_observed_bool(FastKernel *k, FExpr expr);
bool  fk_decides_bool(FastKernel *k, FExpr expr);
void  fk_end_eval(FastKernel *k);

/* Single-pass NDJSON / LEANB001 stream reader & checker (lean_fast_parse.c) */
bool  fk_check_stream(FastKernel *k, FILE *input);
bool  fk_check_file(FastKernel *k, const char *path);
int   cetta_lean_fast_check_export(const char *path, const CettaLeanCliOpts *opts);

/* Explanations, canonical names, hashes & stats (lean_fast_explain.c) */
char           *fk_display_name(const FastKernel *k, FName x);
const FastDecl *fk_root_decl(FastKernel *k, const char *root);
void            fk_print_stats(FILE *f, const FastKernel *k);
bool            fk_decl_hashes(const FastKernel *, const FastDecl *, uint64_t *, uint64_t *);
bool            fk_collect_axioms(const FastKernel *, const FastDecl *, char ***, size_t *);
char           *fk_explain_json(FastKernel *k, const char *root, bool last_input, LeanVerdict *status);

#endif
