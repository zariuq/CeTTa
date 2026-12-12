/* End-to-end CeTTa MIR Tier-1 region qualification, exact opt semantic
   differential verifier, fair AOT baseline vs loop MIR vs unrolled straight-line
   MIR benchmark (7-, 12-, and 16-node patterns with pre-bound slots, 5-run
   medians), and x86-64 disassembly runner. */
#define _POSIX_C_SOURCE 200809L
#define CETTA_TU_HOST_IMPL
#include "cetta_tu_host.h"
#include "cesta_mir.h"

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* AOT specialized functions compiled from the exact same Cesta closed TUs. */
extern int32_t cetta_nm7_loop_aot(const CettaTuSnapshot *snap, CettaNestedMatchCall *call, CettaAtomId root_term);
extern int32_t cetta_nm7_unroll_aot(const CettaTuSnapshot *snap, CettaNestedMatchCall *call, CettaAtomId root_term);
extern int32_t cetta_nm12_unroll_aot(const CettaTuSnapshot *snap, CettaNestedMatchCall *call, CettaAtomId root_term);
extern int32_t cetta_nm16_unroll_aot(const CettaTuSnapshot *snap, CettaNestedMatchCall *call, CettaAtomId root_term);
extern int32_t cetta_eq_ids_aot(const CettaTuSnapshot *snap, CettaAtomId rhs);

static double now_us(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return (double)ts.tv_sec * 1e6 + (double)ts.tv_nsec * 1e-3;
}

static double median5(double a[5]) {
    double b[5];
    memcpy(b,a,sizeof(b));
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            if (b[j] < b[i]) { double t = b[i]; b[i] = b[j]; b[j] = t; }
    return b[2];
}

typedef struct {
    uint32_t kind;
    uint64_t id;
    uint32_t arity;
    uint32_t slot;
} GenericPatNode;

typedef int32_t (*NestedMatchFn)(const CettaTuSnapshot *, CettaNestedMatchCall *, CettaAtomId);
typedef int32_t (*EqIdsFn)(const CettaTuSnapshot *, CettaAtomId);

/* ---- 1. Exact opt/src/native_query.c:569-615 recursive reference ---- */

static int32_t opt_rec_step(const CettaTuSnapshot *snap,
                            const GenericPatNode *nodes, size_t nlen,
                            size_t *cursor, CettaAtomId term,
                            uint64_t *vals, uint32_t *bound_mask, uint32_t nslots,
                            uint8_t *fresh, uint32_t *fresh_len) {
    if (*cursor >= nlen) return -1;
    const GenericPatNode *at = &nodes[(*cursor)++];
    switch (at->kind) {
    case CETTA_NQ_NODE_CONSTANT:
        return term == at->id ? 1 : 0;
    case CETTA_NQ_NODE_VAR_REPEAT:
    case CETTA_NQ_NODE_VARIABLE: {
        if (at->slot >= nslots) return -1;
        uint32_t bit = 1u << at->slot;
        if (*bound_mask & bit) return vals[at->slot] == term ? 1 : 0;
        if (!cetta_tu_host_exact_value(snap,term)) return -1;
        vals[at->slot] = term;
        *bound_mask |= bit;
        fresh[(*fresh_len)++] = (uint8_t)at->slot;
        return 1;
    }
    case CETTA_NQ_NODE_EXPRESSION: {
        if (term >= snap->len) return -1;
        uint32_t rec = snap->entries[term].record;
        if (rec == CETTA_TERM_ENTRY_BLOB_NONE) return -1;
        size_t w = (size_t)rec * 2u;
        if (w + 4u > snap->blob_words) return -1;
        uint32_t tag = snap->blob_u32[w] & 0xffu;
        uint32_t arity = snap->blob_u32[w + 2u] & CETTA_TERM_HDR_DATA_MASK;
        if (tag != CETTA_ATOM_EXPR || arity != at->arity) return 0;
        if (at->arity > 0u) {
            size_t need = snap->store_format == CETTA_STORE_COMPACT32_V1
                ? (size_t)at->arity : (size_t)at->arity * 2u;
            if (w + 4u + need > snap->blob_words) return -1;
            CettaAtomId c0 = snap->store_format == CETTA_STORE_COMPACT32_V1
                ? (CettaAtomId)snap->blob_u32[w + 4u]
                : ((CettaAtomId)snap->blob_u32[w + 4u] | ((CettaAtomId)snap->blob_u32[w + 5u] << 32u));
            if (c0 >= snap->len || snap->entries[c0].record == CETTA_TERM_ENTRY_BLOB_NONE) return -1;
            if (cetta_tu_host_internal_tag(snap,c0) != 0) return -1;
            for (uint32_t c = 0; c < at->arity; ++c) {
                CettaAtomId child = snap->store_format == CETTA_STORE_COMPACT32_V1
                    ? (CettaAtomId)snap->blob_u32[w + 4u + c]
                    : ((CettaAtomId)snap->blob_u32[w + 4u + 2u * c] |
                       ((CettaAtomId)snap->blob_u32[w + 5u + 2u * c] << 32u));
                int32_t st = opt_rec_step(snap,nodes,nlen,cursor,child,vals,bound_mask,nslots,fresh,fresh_len);
                if (st != 1) return st;
            }
        }
        return 1;
    }
    default:
        return -1;
    }
}

__attribute__((noinline))
static int32_t opt_recursive_nested_match(const CettaTuSnapshot *snap,
                                          const GenericPatNode *nodes, size_t nlen,
                                          uint32_t nslots,
                                          CettaNestedMatchCall *call,
                                          CettaAtomId root) {
    uint64_t lv[16];
    for (uint32_t s = 0; s < nslots; ++s) lv[s] = call->in_values[s];
    uint32_t bm = call->in_bound_mask;
    uint8_t lf[16];
    uint32_t fl = 0u;
    size_t cursor = 0u;
    int32_t st = opt_rec_step(snap,nodes,nlen,&cursor,root,lv,&bm,nslots,lf,&fl);
    if (st == 1 && cursor == nlen) {
        for (uint32_t i = 0; i < fl; ++i) {
            uint8_t s = lf[i];
            call->out_values[s] = lv[s];
            call->out_fresh[i] = s;
        }
        call->out_bound_mask = bm;
        call->out_fresh_len = fl;
        return 1;
    }
    return st == -1 ? -1 : 0;
}

/* ---- 2. Fair AOT data-driven iterative baseline ----
   Uses the exact same 3-arg CettaNestedMatchCall ABI, VAR_REPEAT node kind,
   inline leaf checks, bound_mask/fresh_mask, and iterative stack as the MIR
   regions, with the pattern passed as runtime data and no JIT. */

static inline int32_t snap_is_internal_tag_inline(const CettaTermEntry *entries, uint64_t len,
                                                  const uint32_t *blob_u32, size_t blob_words,
                                                  CettaAtomId id) {
    if (id >= len) return 1;
    uint32_t rec = entries[id].record;
    if (rec == CETTA_TERM_ENTRY_BLOB_NONE) return 1;
    size_t w = (size_t)rec * 2u;
    if (w + 4u > blob_words) return 1;
    uint32_t w0 = blob_u32[w];
    return ((w0 & 0xffu) == CETTA_ATOM_GROUNDED &&
            ((w0 >> 8u) & 0xffu) == CETTA_GV_INTERNAL_TAG &&
            (blob_u32[w + 2u] & CETTA_TERM_HDR_DATA_MASK) != 0u) ? 1 : 0;
}

__attribute__((noinline))
static int32_t fair_iter_nested_match(const CettaTuSnapshot *snap,
                                      const GenericPatNode *nodes, size_t nlen,
                                      uint32_t nslots,
                                      CettaNestedMatchCall *call,
                                      CettaAtomId root_term) {
    if (!snap || !call || snap->abi_version != CETTA_TU_HOST_ABI_VERSION ||
        !snap->entries || !snap->blob_u32 || !call->in_values ||
        !call->out_values || !call->out_fresh || call->slot_cap < nslots)
        return -1;
    const CettaTermEntry *entries = snap->entries;
    const uint32_t *blob_u32 = snap->blob_u32;
    const uint64_t *in_vals = call->in_values;
    uint64_t len = snap->len;
    size_t blob_words = snap->blob_words;
    uint32_t fmt = snap->store_format;

    uint64_t local_vals[16];
    uint8_t local_fresh[16];
    uint32_t bound_mask = call->in_bound_mask;
    uint32_t fresh_mask = 0u;
    uint32_t fresh_len = 0u;

    CettaAtomId stack[16];
    size_t sp = 1u;
    stack[0] = root_term;

    for (size_t node = 0u; node < nlen; ++node) {
        if (sp == 0u) return -1;
        CettaAtomId term = stack[--sp];
        const GenericPatNode *at = &nodes[node];
        if (at->kind == CETTA_NQ_NODE_CONSTANT) {
            if (term != at->id) return 0;
        } else if (at->kind == CETTA_NQ_NODE_VAR_REPEAT) {
            uint32_t slot = at->slot;
            if (slot >= nslots) return -1;
            uint32_t bit = 1u << slot;
            if (!(bound_mask & bit)) return -1;
            uint64_t cur = (fresh_mask & bit) ? local_vals[slot] : in_vals[slot];
            if (cur != term) return 0;
        } else if (at->kind == CETTA_NQ_NODE_VARIABLE) {
            uint32_t slot = at->slot;
            if (slot >= nslots) return -1;
            uint32_t bit = 1u << slot;
            if (bound_mask & bit) {
                uint64_t cur = (fresh_mask & bit) ? local_vals[slot] : in_vals[slot];
                if (cur != term) return 0;
            } else {
                if (term >= len) return -1;
                uint32_t vrec = entries[term].record;
                if (vrec == CETTA_TERM_ENTRY_BLOB_NONE) return -1;
                size_t vw = (size_t)vrec * 2u;
                if (vw + 4u > blob_words) return -1;
                uint32_t vw0 = blob_u32[vw];
                uint32_t vtag = vw0 & 0xffu;
                if (vtag == CETTA_ATOM_GROUNDED) {
                    uint32_t vsub = (vw0 >> 8u) & 0xffu;
                    if (vsub != CETTA_GV_INT && vsub != CETTA_GV_BOOL && vsub != CETTA_GV_STRING) return -1;
                } else if (vtag == CETTA_ATOM_EXPR) {
                    uint32_t vaux = blob_u32[vw + 2u];
                    if (vaux & CETTA_TERM_HDR_HAS_VARS) return -1;
                    if (!cetta_tu_host_exact_value(snap,term)) return -1;
                } else if (vtag != CETTA_ATOM_SYMBOL) {
                    return -1;
                }
                local_vals[slot] = term;
                bound_mask |= bit;
                fresh_mask |= bit;
                local_fresh[fresh_len++] = (uint8_t)slot;
            }
        } else if (at->kind == CETTA_NQ_NODE_EXPRESSION) {
            if (term >= len) return -1;
            uint32_t rec = entries[term].record;
            if (rec == CETTA_TERM_ENTRY_BLOB_NONE) return -1;
            size_t w = (size_t)rec * 2u;
            if (w + 4u > blob_words) return -1;
            uint32_t w0 = blob_u32[w];
            uint32_t tag = w0 & 0xffu;
            uint32_t arity = blob_u32[w + 2u] & CETTA_TERM_HDR_DATA_MASK;
            uint32_t want_arity = at->arity;
            if (tag != CETTA_ATOM_EXPR || arity != want_arity) return 0;
            if (want_arity > 0u) {
                size_t need = fmt == CETTA_STORE_COMPACT32_V1 ? (size_t)want_arity : (size_t)want_arity * 2u;
                if (w + 4u + need > blob_words) return -1;
                CettaAtomId c0 = fmt == CETTA_STORE_COMPACT32_V1
                    ? (CettaAtomId)blob_u32[w + 4u]
                    : ((CettaAtomId)blob_u32[w + 4u] | ((CettaAtomId)blob_u32[w + 5u] << 32u));
                if (snap_is_internal_tag_inline(entries,len,blob_u32,blob_words,c0)) return -1;
                if (sp + (size_t)want_arity > 16u) return -1;
                for (uint32_t rev = want_arity; rev > 0u; --rev) {
                    uint32_t idx = rev - 1u;
                    CettaAtomId child = fmt == CETTA_STORE_COMPACT32_V1
                        ? (CettaAtomId)blob_u32[w + 4u + (size_t)idx]
                        : ((CettaAtomId)blob_u32[w + 4u + (size_t)idx * 2u] |
                           ((CettaAtomId)blob_u32[w + 5u + (size_t)idx * 2u] << 32u));
                    stack[sp++] = child;
                }
            }
        } else {
            return -1;
        }
    }
    if (sp != 0u) return -1;
    uint64_t *out_vals = call->out_values;
    uint8_t *out_fresh = call->out_fresh;
    for (uint32_t i = 0u; i < fresh_len; ++i) {
        uint8_t s = local_fresh[i];
        out_vals[s] = local_vals[s];
        out_fresh[i] = s;
    }
    call->out_bound_mask = bound_mask;
    call->out_fresh_len = fresh_len;
    return 1;
}

__attribute__((noinline))
static int32_t generic_eq_ids(int32_t dialect, const CettaTuSnapshot *snap,
                              CettaAtomId lhs, CettaAtomId rhs) {
    if (!snap || lhs >= snap->len || rhs >= snap->len) return 0;
    if (dialect != CETTA_EQ_HE && dialect != CETTA_EQ_PETTA) return -1;
    CettaAtomId ls[32], rs[32];
    size_t sp = 1;
    ls[0] = lhs; rs[0] = rhs;
    while (sp > 0) {
        --sp;
        CettaAtomId a = ls[sp], b = rs[sp];
        uint32_t ra = snap->entries[a].record, rb = snap->entries[b].record;
        if (ra == CETTA_TERM_ENTRY_BLOB_NONE || rb == CETTA_TERM_ENTRY_BLOB_NONE) return -1;
        if (dialect != CETTA_EQ_HE && a == b) continue;
        size_t wa = (size_t)ra * 2u, wb = (size_t)rb * 2u;
        uint32_t wa0 = snap->blob_u32[wa], wb0 = snap->blob_u32[wb];
        uint32_t ta = wa0 & 0xffu, tb = wb0 & 0xffu;
        if (ta != tb) return 0;
        if (ta == CETTA_ATOM_SYMBOL || ta == CETTA_ATOM_VAR) {
            if (a != b) return 0;
        } else if (ta == CETTA_ATOM_GROUNDED) {
            uint32_t ka = (wa0 >> 8u) & 0xffu, kb = (wb0 >> 8u) & 0xffu;
            if (ka == CETTA_GV_INT && kb == CETTA_GV_INT) {
                if (cetta_tu_host_int(snap,a) != cetta_tu_host_int(snap,b)) return 0;
            } else if (ka == CETTA_GV_FLOAT && kb == CETTA_GV_FLOAT) {
                double x = cetta_tu_host_float(snap,a), y = cetta_tu_host_float(snap,b);
                if (dialect == CETTA_EQ_HE) {
                    if (!(x == y)) return 0;
                } else {
                    uint64_t ba = 0, bb = 0;
                    memcpy(&ba,&x,8); memcpy(&bb,&y,8);
                    if (ba != bb) return 0;
                }
            } else return -1;
        } else if (ta == CETTA_ATOM_EXPR) {
            uint32_t aa = snap->blob_u32[wa + 2u] & CETTA_TERM_HDR_DATA_MASK;
            uint32_t ab = snap->blob_u32[wb + 2u] & CETTA_TERM_HDR_DATA_MASK;
            if (aa != ab) return 0;
            if (sp + aa > 32u) return -1;
            for (uint32_t i = aa; i > 0u; --i) {
                uint32_t idx = i - 1u;
                ls[sp] = snap->store_format == CETTA_STORE_COMPACT32_V1
                    ? (CettaAtomId)snap->blob_u32[wa + 4u + idx]
                    : ((CettaAtomId)snap->blob_u32[wa + 4u + 2u * idx] |
                       ((CettaAtomId)snap->blob_u32[wa + 5u + 2u * idx] << 32u));
                rs[sp] = snap->store_format == CETTA_STORE_COMPACT32_V1
                    ? (CettaAtomId)snap->blob_u32[wb + 4u + idx]
                    : ((CettaAtomId)snap->blob_u32[wb + 4u + 2u * idx] |
                       ((CettaAtomId)snap->blob_u32[wb + 5u + 2u * idx] << 32u));
                ++sp;
            }
        } else return -1;
    }
    return 1;
}

/* ---- Custom host-callback wrapper verification (proving opt can bind native_query_id_exact directly) ---- */
static uint64_t g_custom_exact_calls = 0;
static int32_t custom_exact_callback_wrapper(const CettaTuSnapshot *snap, CettaAtomId id) {
    ++g_custom_exact_calls;
    return cetta_tu_host_exact_value(snap,id);
}

/* ---- Slice (2) Regional Admission integration ---- */
typedef enum {
    CETTA_REG_NM_ENTER = 0,
    CETTA_REG_NM_ADMITTED,
    CETTA_REG_NM_DECLINED,
    CETTA_REG_NM_FALLBACK,
    CETTA_REG_EQ_ENTER,
    CETTA_REG_EQ_ADMITTED,
    CETTA_REG_EQ_DECLINED,
    CETTA_REG_EQ_FALLBACK,
    CETTA_REG_STAT_COUNT
} CettaRegStat;

static uint64_t g_reg_stats[CETTA_REG_STAT_COUNT];

typedef struct CettaNestedMatchCtx {
    CettaTuSnapshot snap;
    CettaAtomId term;
    uint32_t expected_store_format;
    uint32_t slot_count;
    CettaNestedMatchCall call;
    int32_t match_status;
    NestedMatchFn fast_fn;
    const GenericPatNode *fallback_nodes;
    size_t fallback_len;
} CettaNestedMatchCtx;

typedef struct CettaEqIdsCtx {
    CettaTuSnapshot snap;
    CettaAtomId lhs;
    CettaAtomId rhs;
    int32_t dialect;
    uint32_t expected_store_format;
    int32_t eq_result;
    EqIdsFn fast_fn;
} CettaEqIdsCtx;

static bool cetta_nested_match_guard(const CettaNestedMatchCtx *ctx) {
    if (!ctx || !ctx->call.in_values || !ctx->call.out_values ||
        !ctx->call.out_fresh || ctx->slot_count > 16u || !ctx->fast_fn)
        return false;
    if (ctx->snap.abi_version != CETTA_TU_HOST_ABI_VERSION) return false;
    if (cetta_tu_host_abi_version() != CETTA_TU_HOST_ABI_VERSION) return false;
    if (ctx->snap.store_format != ctx->expected_store_format) return false;
    if (!ctx->snap.entries || !ctx->snap.blob_u32) return false;
    return ctx->term < ctx->snap.len;
}

static bool cetta_nested_match_fast(CettaNestedMatchCtx *ctx) {
    int32_t st = ctx->fast_fn(&ctx->snap,&ctx->call,ctx->term);
    if (st < 0) {
        ++g_reg_stats[CETTA_REG_NM_DECLINED];
        ++g_reg_stats[CETTA_REG_NM_FALLBACK];
        ctx->match_status = opt_recursive_nested_match(&ctx->snap,ctx->fallback_nodes,ctx->fallback_len,
                                                       ctx->slot_count,&ctx->call,ctx->term);
        return true;
    }
    ctx->match_status = st;
    return true;
}

static bool cetta_nested_match_fallback(CettaNestedMatchCtx *ctx) {
    ctx->match_status = opt_recursive_nested_match(&ctx->snap,ctx->fallback_nodes,ctx->fallback_len,
                                                   ctx->slot_count,&ctx->call,ctx->term);
    return true;
}

static bool cetta_eq_ids_guard(const CettaEqIdsCtx *ctx) {
    if (!ctx || !ctx->fast_fn) return false;
    if (ctx->dialect != CETTA_EQ_HE && ctx->dialect != CETTA_EQ_PETTA) return false;
    if (ctx->snap.abi_version != CETTA_TU_HOST_ABI_VERSION) return false;
    if (cetta_tu_host_abi_version() != CETTA_TU_HOST_ABI_VERSION) return false;
    if (ctx->snap.store_format != ctx->expected_store_format) return false;
    if (!ctx->snap.entries || !ctx->snap.blob_u32) return false;
    return ctx->lhs < ctx->snap.len && ctx->rhs < ctx->snap.len;
}

static bool cetta_eq_ids_fast(CettaEqIdsCtx *ctx) {
    int32_t st = ctx->fast_fn(&ctx->snap,ctx->rhs);
    if (st < 0) {
        ++g_reg_stats[CETTA_REG_EQ_DECLINED];
        ++g_reg_stats[CETTA_REG_EQ_FALLBACK];
        ctx->eq_result = generic_eq_ids(ctx->dialect,&ctx->snap,ctx->lhs,ctx->rhs);
        return true;
    }
    ctx->eq_result = st;
    return true;
}

static bool cetta_eq_ids_fallback(CettaEqIdsCtx *ctx) {
    ctx->eq_result = generic_eq_ids(ctx->dialect,&ctx->snap,ctx->lhs,ctx->rhs);
    return true;
}

#define cetta_nested_match_COUNT_EVENT(ctx, c) ((void)(ctx), ++g_reg_stats[(c)])
#define cetta_eq_ids_COUNT_EVENT(ctx, c) ((void)(ctx), ++g_reg_stats[(c)])

#include "cetta_regions.generated.h"

static bool load_file(const char *path, char **out_buf, size_t *out_len) {
    FILE *f = fopen(path,"rb");
    if (!f) return false;
    fseek(f,0,SEEK_END);
    long n = ftell(f);
    rewind(f);
    if (n < 0) { fclose(f); return false; }
    char *b = malloc((size_t)n + 1u);
    if (!b) { fclose(f); return false; }
    size_t got = fread(b,1,(size_t)n,f);
    fclose(f);
    b[got] = '\0';
    *out_buf = b;
    *out_len = got;
    return got == (size_t)n;
}

static const void *resolve_mir_thunk(const void *ptr) {
    const uint8_t *p = (const uint8_t *)ptr;
    if (!p) return ptr;
    /* MIR x86-64 thunk: jmp rel32 (e9 xx xx xx xx) */
    if (p[0] == 0xe9u) {
        int32_t rel = 0;
        memcpy(&rel,p + 1,4);
        return (const void *)(p + 5 + (intptr_t)rel);
    }
    /* MIR x86-64 far thunk: movabs r11, imm64; jmp r11 (49 bb <imm64> 41 ff e3) */
    if (p[0] == 0x49u && p[1] == 0xbbu && p[10] == 0x41u && p[11] == 0xffu && p[12] == 0xe3u) {
        uintptr_t target = 0;
        memcpy(&target,p + 2,sizeof(target));
        return (const void *)target;
    }
    /* movabs rax, imm64; jmp rax (48 b8 <imm64> ff e0) */
    if (p[0] == 0x48u && p[1] == 0xb8u && p[10] == 0xffu && p[11] == 0xe0u) {
        uintptr_t target = 0;
        memcpy(&target,p + 2,sizeof(target));
        return (const void *)target;
    }
    return ptr;
}

static bool dump_bytes(const char *path, const void *ptr, size_t max_bytes) {
    const void *code = resolve_mir_thunk(ptr);
    uintptr_t addr = (uintptr_t)code;
    size_t to_page_end = 4096u - (size_t)(addr & 4095u);
    size_t nbytes = max_bytes < to_page_end ? max_bytes : to_page_end;
    FILE *f = fopen(path,"wb");
    if (!f) return false;
    bool ok = fwrite(code,1,nbytes,f) == nbytes;
    return fclose(f) == 0 && ok;
}

static bool compile_inst_pair(const char *body, size_t blen,
                              const char *man, size_t mlen,
                              const char *name, const char *sym_name,
                              const CeMirOptions *base_opts,
                              const CeMirParam *params, size_t nparams,
                              const char *ref_c_path, const char *bin_path,
                              CeMirModule **out_jit, CeMirModule **out_interp,
                              NestedMatchFn *out_fn, NestedMatchFn *out_ifn,
                              CeMirStats *out_stats) {
    char err[512] = {0};
    if (ref_c_path) {
        char *ref_buf = NULL, *ren_buf = NULL;
        size_t ref_len = 0, ren_len = 0;
        if (!load_file(ref_c_path,&ref_buf,&ref_len)) {
            fprintf(stderr,"failed to load ref %s\n",ref_c_path);
            return false;
        }
        bool rok = ce_mir_render_instance(body,blen,man,mlen,params,nparams,&ren_buf,&ren_len,err,sizeof(err));
        bool eq = rok && ren_len == ref_len && memcmp(ren_buf,ref_buf,ref_len) == 0;
        free(ref_buf); free(ren_buf);
        if (!eq) {
            fprintf(stderr,"%s byte-identity vs jit-check --param FAILED (%s)\n",name,err);
            return false;
        }
    }
    CeMirOptions jopts = *base_opts;
    jopts.interpret = false;
    jopts.params = params;
    jopts.nparams = nparams;
    CeMirOptions iopts = jopts;
    iopts.interpret = true;
    CeMirStats is = {0};
    bool ok = ce_mir_compile_instance(body,blen,man,mlen,name,&jopts,out_jit,out_stats,err,sizeof(err)) &&
              ce_mir_compile_instance(body,blen,man,mlen,name,&iopts,out_interp,&is,err,sizeof(err));
    if (!ok) {
        fprintf(stderr,"MIR compile_instance %s failed: %s\n",name,err);
        return false;
    }
    size_t hb = 0, cb = 0;
    if (ce_mir_memory_bytes(*out_jit,&hb,&cb) != hb + cb || hb == 0 || cb == 0) {
        fprintf(stderr,"MIR memory accounting invalid for %s (hb=%zu cb=%zu)\n",name,hb,cb);
        return false;
    }
    void *a = ce_mir_lookup(*out_jit,sym_name);
    void *ia = ce_mir_lookup(*out_interp,sym_name);
    if (!a || !ia) {
        fprintf(stderr,"MIR lookup %s failed\n",sym_name);
        return false;
    }
    memcpy(out_fn,&a,sizeof(*out_fn));
    memcpy(out_ifn,&ia,sizeof(*out_ifn));
    if (bin_path) dump_bytes(bin_path,a,4096);
    return true;
}

typedef struct {
    uint32_t kind;
    uint32_t parent;
    uint32_t child;
    uint32_t arity;
    uint32_t slot;
    uint64_t id;
} UnrollNode;

static size_t build_loop_params(uint32_t slot_count, const GenericPatNode *nodes, size_t nlen,
                                CeMirParam out[6], char bufs[6][256]) {
    snprintf(bufs[0],256,"1");
    snprintf(bufs[1],256,"%u",slot_count);
    bufs[2][0] = bufs[3][0] = bufs[4][0] = bufs[5][0] = '\0';
    for (size_t i = 0; i < nlen; ++i) {
        char t[32];
        snprintf(t,sizeof(t),"%s%u",i ? "," : "",nodes[i].kind); strcat(bufs[2],t);
        snprintf(t,sizeof(t),"%s%llu",i ? "," : "",(unsigned long long)nodes[i].id); strcat(bufs[3],t);
        snprintf(t,sizeof(t),"%s%u",i ? "," : "",nodes[i].arity); strcat(bufs[4],t);
        snprintf(t,sizeof(t),"%s%u",i ? "," : "",nodes[i].slot); strcat(bufs[5],t);
    }
    out[0] = (CeMirParam){"STORE_FMT",bufs[0]};
    out[1] = (CeMirParam){"SLOT_COUNT",bufs[1]};
    out[2] = (CeMirParam){"PAT_KINDS",bufs[2]};
    out[3] = (CeMirParam){"PAT_IDS",bufs[3]};
    out[4] = (CeMirParam){"PAT_ARITIES",bufs[4]};
    out[5] = (CeMirParam){"PAT_SLOTS",bufs[5]};
    return 6u;
}

static size_t build_unroll_params(uint32_t slot_count, const UnrollNode *nodes, size_t nlen,
                                  CeMirParam out[104], char kbufs[104][24], char vbufs[104][32]) {
    size_t k = 0;
    snprintf(kbufs[k],24,"STORE_FMT"); snprintf(vbufs[k],32,"1"); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
    snprintf(kbufs[k],24,"SLOT_COUNT"); snprintf(vbufs[k],32,"%u",slot_count); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
    snprintf(kbufs[k],24,"NODE_COUNT"); snprintf(vbufs[k],32,"%zu",nlen); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
    for (size_t i = 0; i < nlen; ++i) {
        snprintf(kbufs[k],24,"N%zu_KIND",i); snprintf(vbufs[k],32,"%u",nodes[i].kind); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
        if (i > 0) {
            snprintf(kbufs[k],24,"N%zu_PARENT",i); snprintf(vbufs[k],32,"%u",nodes[i].parent); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
            snprintf(kbufs[k],24,"N%zu_CHILD",i); snprintf(vbufs[k],32,"%u",nodes[i].child); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
        }
        if (nodes[i].kind == CETTA_NQ_NODE_EXPRESSION) {
            snprintf(kbufs[k],24,"N%zu_ARITY",i); snprintf(vbufs[k],32,"%u",nodes[i].arity); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
        } else if (nodes[i].kind == CETTA_NQ_NODE_VARIABLE || nodes[i].kind == CETTA_NQ_NODE_VAR_REPEAT) {
            snprintf(kbufs[k],24,"N%zu_SLOT",i); snprintf(vbufs[k],32,"%u",nodes[i].slot); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
        } else if (nodes[i].kind == CETTA_NQ_NODE_CONSTANT) {
            snprintf(kbufs[k],24,"N%zu_ID",i); snprintf(vbufs[k],32,"%llu",(unsigned long long)nodes[i].id); out[k] = (CeMirParam){kbufs[k],vbufs[k]}; ++k;
        }
    }
    return k;
}

static bool verify_nm_case(const char *label, size_t idx,
                           const CettaTuSnapshot *snap,
                           const GenericPatNode *nodes, size_t nlen, uint32_t nslots,
                           const uint64_t *in_vals, uint32_t in_bm, CettaAtomId term,
                           int32_t expect_rc, uint32_t expect_fresh_len,
                           NestedMatchFn aot_fn, NestedMatchFn jit_fn, NestedMatchFn interp_fn,
                           NestedMatchFn extra_aot, NestedMatchFn extra_jit) {
    uint64_t v_ref[16], v_iter[16], v_aot[16], v_jit[16], v_int[16], v_ea[16], v_ej[16];
    uint8_t f_ref[16], f_iter[16], f_aot[16], f_jit[16], f_int[16], f_ea[16], f_ej[16];
    for (int i = 0; i < 16; ++i) {
        v_ref[i] = v_iter[i] = v_aot[i] = v_jit[i] = v_int[i] = v_ea[i] = v_ej[i] = 777000u + (uint64_t)i;
        f_ref[i] = f_iter[i] = f_aot[i] = f_jit[i] = f_int[i] = f_ea[i] = f_ej[i] = 0xabu;
    }
    CettaNestedMatchCall c_ref  = { in_vals, v_ref,  f_ref,  nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_iter = { in_vals, v_iter, f_iter, nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_aot  = { in_vals, v_aot,  f_aot,  nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_jit  = { in_vals, v_jit,  f_jit,  nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_int  = { in_vals, v_int,  f_int,  nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_ea   = { in_vals, v_ea,   f_ea,   nslots, in_bm, 0xdeadbeefu, 99u };
    CettaNestedMatchCall c_ej   = { in_vals, v_ej,   f_ej,   nslots, in_bm, 0xdeadbeefu, 99u };

    int32_t r_ref  = opt_recursive_nested_match(snap,nodes,nlen,nslots,&c_ref,term);
    int32_t r_iter = fair_iter_nested_match(snap,nodes,nlen,nslots,&c_iter,term);
    int32_t r_aot  = aot_fn(snap,&c_aot,term);
    int32_t r_jit  = jit_fn(snap,&c_jit,term);
    int32_t r_int  = interp_fn(snap,&c_int,term);
    int32_t r_ea   = extra_aot ? extra_aot(snap,&c_ea,term) : r_ref;
    int32_t r_ej   = extra_jit ? extra_jit(snap,&c_ej,term) : r_ref;

    if (r_ref != expect_rc || r_iter != r_ref || r_aot != r_ref || r_jit != r_ref ||
        r_int != r_ref || r_ea != r_ref || r_ej != r_ref) {
        fprintf(stderr,"%s case %zu rc mismatch: exp=%d ref=%d iter=%d aot=%d jit=%d int=%d ea=%d ej=%d\n",
                label,idx,expect_rc,r_ref,r_iter,r_aot,r_jit,r_int,r_ea,r_ej);
        return false;
    }
    if (r_ref == 1) {
        uint32_t fl_ref = c_ref.out_fresh_len, bm_ref = c_ref.out_bound_mask;
        if (fl_ref != expect_fresh_len || c_iter.out_bound_mask != bm_ref || c_aot.out_bound_mask != bm_ref ||
            c_jit.out_bound_mask != bm_ref || c_int.out_bound_mask != bm_ref ||
            c_iter.out_fresh_len != fl_ref || c_aot.out_fresh_len != fl_ref ||
            c_jit.out_fresh_len != fl_ref || c_int.out_fresh_len != fl_ref ||
            memcmp(v_ref,v_iter,sizeof(v_ref)) != 0 || memcmp(v_ref,v_aot,sizeof(v_ref)) != 0 ||
            memcmp(v_ref,v_jit,sizeof(v_ref)) != 0 || memcmp(v_ref,v_int,sizeof(v_ref)) != 0 ||
            memcmp(f_ref,f_iter,fl_ref) != 0 || memcmp(f_ref,f_aot,fl_ref) != 0 ||
            memcmp(f_ref,f_jit,fl_ref) != 0 || memcmp(f_ref,f_int,fl_ref) != 0) {
            fprintf(stderr,"%s case %zu binding/fresh drift (fl_ref=%u exp=%u)\n",label,idx,fl_ref,expect_fresh_len);
            return false;
        }
        if (extra_aot && (c_ea.out_bound_mask != bm_ref || c_ea.out_fresh_len != fl_ref ||
                          memcmp(v_ref,v_ea,sizeof(v_ref)) != 0 || memcmp(f_ref,f_ea,fl_ref) != 0)) {
            fprintf(stderr,"%s case %zu extra_aot drift\n",label,idx);
            return false;
        }
        if (extra_jit && (c_ej.out_bound_mask != bm_ref || c_ej.out_fresh_len != fl_ref ||
                          memcmp(v_ref,v_ej,sizeof(v_ref)) != 0 || memcmp(f_ref,f_ej,fl_ref) != 0)) {
            fprintf(stderr,"%s case %zu extra_jit drift\n",label,idx);
            return false;
        }
    } else {
        /* Zero mutation on mismatch (0) or decline (-1)! */
        if (c_jit.out_bound_mask != 0xdeadbeefu || c_jit.out_fresh_len != 99u ||
            c_iter.out_bound_mask != 0xdeadbeefu || c_iter.out_fresh_len != 99u ||
            v_jit[0] != 777000u || f_jit[0] != 0xabu) {
            fprintf(stderr,"%s case %zu mutated caller outputs on rc=%d\n",label,idx,r_ref);
            return false;
        }
        if (extra_jit && (c_ej.out_bound_mask != 0xdeadbeefu || c_ej.out_fresh_len != 99u ||
                          v_ej[0] != 777000u || f_ej[0] != 0xabu)) {
            fprintf(stderr,"%s case %zu extra_jit mutated outputs on rc=%d\n",label,idx,r_ref);
            return false;
        }
    }
    return true;
}

typedef struct {
    const char *label;
    double rec_ns;
    double fair_ns;
    double mir_loop_ns;
    double mir_unroll_ns;
    double aot_unroll_ns;
    double aot_loop_ns;
    double mir_loop_c2mir_us;
    double mir_loop_gen_us;
    double mir_unroll_c2mir_us;
    double mir_unroll_gen_us;
} PatternBenchRow;

static bool bench_pattern_5runs(const char *label, const CettaTuSnapshot *snap,
                                const GenericPatNode *nodes, size_t nlen, uint32_t nslots,
                                const CettaAtomId ring[4], const uint64_t in_vals[4][16],
                                const uint32_t in_bms[4], uint64_t iters,
                                NestedMatchFn loop_jit, NestedMatchFn loop_aot,
                                NestedMatchFn unroll_jit, NestedMatchFn unroll_aot,
                                PatternBenchRow *row) {
    double t_rec[5], t_fair[5], t_mloop[5], t_aloop[5], t_munroll[5], t_aunroll[5];
    uint64_t c_rec = 0, c_fair = 0, c_mloop = 0, c_aloop = 0, c_munroll = 0, c_aunroll = 0;

    for (int run = 0; run < 5; ++run) {
        uint64_t ov[16] = {0}; uint8_t ofr[16] = {0};
        CettaNestedMatchCall calls[4];
        for (int k = 0; k < 4; ++k) {
            calls[k] = (CettaNestedMatchCall){ in_vals[k], ov, ofr, nslots, in_bms[k], 0u, 0u };
        }
        double t0;

        c_rec = 0;
        t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) {
            size_t k = (size_t)(i & 3u);
            int32_t r = opt_recursive_nested_match(snap,nodes,nlen,nslots,&calls[k],ring[k]);
            c_rec += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
        }
        t_rec[run] = (now_us() - t0) * 1000.0 / (double)iters;

        c_fair = 0;
        t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) {
            size_t k = (size_t)(i & 3u);
            int32_t r = fair_iter_nested_match(snap,nodes,nlen,nslots,&calls[k],ring[k]);
            c_fair += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
        }
        t_fair[run] = (now_us() - t0) * 1000.0 / (double)iters;

        c_mloop = 0;
        t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) {
            size_t k = (size_t)(i & 3u);
            int32_t r = loop_jit(snap,&calls[k],ring[k]);
            c_mloop += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
        }
        t_mloop[run] = (now_us() - t0) * 1000.0 / (double)iters;

        if (loop_aot) {
            c_aloop = 0;
            t0 = now_us();
            for (uint64_t i = 0; i < iters; ++i) {
                size_t k = (size_t)(i & 3u);
                int32_t r = loop_aot(snap,&calls[k],ring[k]);
                c_aloop += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
            }
            t_aloop[run] = (now_us() - t0) * 1000.0 / (double)iters;
        } else {
            c_aloop = c_rec;
            t_aloop[run] = 0.0;
        }

        c_munroll = 0;
        t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) {
            size_t k = (size_t)(i & 3u);
            int32_t r = unroll_jit(snap,&calls[k],ring[k]);
            c_munroll += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
        }
        t_munroll[run] = (now_us() - t0) * 1000.0 / (double)iters;

        c_aunroll = 0;
        t0 = now_us();
        for (uint64_t i = 0; i < iters; ++i) {
            size_t k = (size_t)(i & 3u);
            int32_t r = unroll_aot(snap,&calls[k],ring[k]);
            c_aunroll += (uint64_t)(r + 2) + (r == 1 ? ov[ofr[0]] + calls[k].out_bound_mask + calls[k].out_fresh_len : 0u);
        }
        t_aunroll[run] = (now_us() - t0) * 1000.0 / (double)iters;

        if (c_rec != c_fair || c_rec != c_mloop || c_rec != c_aloop ||
            c_rec != c_munroll || c_rec != c_aunroll) {
            fprintf(stderr,"%s bench checksum mismatch: rec=%llu fair=%llu mloop=%llu aloop=%llu munroll=%llu aunroll=%llu\n",
                    label,(unsigned long long)c_rec,(unsigned long long)c_fair,
                    (unsigned long long)c_mloop,(unsigned long long)c_aloop,
                    (unsigned long long)c_munroll,(unsigned long long)c_aunroll);
            return false;
        }
    }
    row->label = label;
    row->rec_ns = median5(t_rec);
    row->fair_ns = median5(t_fair);
    row->mir_loop_ns = median5(t_mloop);
    row->aot_loop_ns = median5(t_aloop);
    row->mir_unroll_ns = median5(t_munroll);
    row->aot_unroll_ns = median5(t_aunroll);
    return true;
}

int main(int argc, char **argv) {
    if (argc != 14) {
        fprintf(stderr,"usage: %s WORK_DIR ITERS LOOP_BODY LOOP_MAN UNROLL_BODY UNROLL_MAN "
                       "EQ_BODY EQ_MAN REF7L REF7U REF12U REF16U REFEQ\n",argv[0]);
        return 2;
    }
    const char *work_dir = argv[1];
    uint64_t iters = strtoull(argv[2],NULL,10);
    const char *loop_body_p = argv[3], *loop_man_p = argv[4];
    const char *unroll_body_p = argv[5], *unroll_man_p = argv[6];
    const char *eq_body_p = argv[7], *eq_man_p = argv[8];
    const char *ref7l_p = argv[9], *ref7u_p = argv[10], *ref12u_p = argv[11];
    const char *ref16u_p = argv[12], *refeq_p = argv[13];

    if (!ce_mir_cetta_tu_abi_verify(CETTA_TU_HOST_ABI_VERSION) ||
        ce_mir_cetta_tu_abi_verify(CETTA_TU_HOST_ABI_VERSION + 1u)) {
        fputs("ABI version check failed\n",stderr);
        return 1;
    }

    char *loop_body = NULL, *loop_man = NULL, *unroll_body = NULL, *unroll_man = NULL;
    char *eq_body = NULL, *eq_man = NULL;
    size_t loop_blen = 0, loop_mlen = 0, unroll_blen = 0, unroll_mlen = 0, eq_blen = 0, eq_mlen = 0;
    if (!load_file(loop_body_p,&loop_body,&loop_blen) || !load_file(loop_man_p,&loop_man,&loop_mlen) ||
        !load_file(unroll_body_p,&unroll_body,&unroll_blen) || !load_file(unroll_man_p,&unroll_man,&unroll_mlen) ||
        !load_file(eq_body_p,&eq_body,&eq_blen) || !load_file(eq_man_p,&eq_man,&eq_mlen)) {
        fputs("failed to load instantiable region templates\n",stderr);
        return 1;
    }

    /* Build a realistic CeTTa TermUniverse snapshot (COMPACT32_V1). */
    CettaTuBuilder b;
    cetta_tu_builder_init(&b,CETTA_STORE_COMPACT32_V1);
    CettaAtomId sym_f = cetta_tu_add_symbol(&b,10u);        /* 0 */
    CettaAtomId sym_g = cetta_tu_add_symbol(&b,11u);        /* 1 */
    CettaAtomId sym_h = cetta_tu_add_symbol(&b,12u);        /* 2 */
    CettaAtomId sym_a = cetta_tu_add_symbol(&b,20u);        /* 3 */
    CettaAtomId sym_b = cetta_tu_add_symbol(&b,21u);        /* 4 */
    CettaAtomId sym_c = cetta_tu_add_symbol(&b,22u);        /* 5 */
    CettaAtomId sym_k = cetta_tu_add_symbol(&b,23u);        /* 6 */
    CettaAtomId sym_d = cetta_tu_add_symbol(&b,24u);        /* 7 */
    CettaAtomId int_42 = cetta_tu_add_int(&b,42);           /* 8 */
    CettaAtomId int_43 = cetta_tu_add_int(&b,43);           /* 9 */
    CettaAtomId flt_p0 = cetta_tu_add_float(&b,0.0);        /* 10 */
    CettaAtomId flt_m0 = cetta_tu_add_float(&b,-0.0);       /* 11 */
    CettaAtomId flt_nan = cetta_tu_add_float(&b,NAN);       /* 12 */
    CettaAtomId flt_nan2 = cetta_tu_add_float(&b,NAN);      /* 13 */
    CettaAtomId flt_pi1 = cetta_tu_add_float(&b,3.14159);   /* 14 */
    CettaAtomId flt_pi2 = cetta_tu_add_float(&b,3.14159);   /* 15 */
    CettaAtomId bool_t = cetta_tu_add_bool(&b,true);        /* 16 */
    CettaAtomId str_hi = cetta_tu_add_string(&b,"hi");      /* 17 */
    CettaAtomId var_v0 = cetta_tu_add_var(&b,100u);         /* 18 */
    CettaAtomId tag_list = cetta_tu_add_internal_tag(&b,6); /* 19 */
    CettaAtomId unrec = cetta_tu_add_unrecorded(&b);        /* 20 */

    /* ---- Pattern 7 terms: (f $0 (g $1 $0)) ---- */
    CettaAtomId g_ba = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b,sym_a},3u,false);
    CettaAtomId p7_good = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_ba},3u,false);

    CettaAtomId g_bc = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b,sym_c},3u,false);
    CettaAtomId p7_nonlin_bad = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_bc},3u,false);

    CettaAtomId g_short = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b},2u,false);
    CettaAtomId p7_arity_bad = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_short},3u,false);

    CettaAtomId p7_head_bad = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,sym_a,g_ba},3u,false);

    /* Exact nested expr value (k c) -> MUST MATCH (1) via host callback */
    CettaAtomId k_c = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,sym_c},2u,false);
    CettaAtomId g_kca = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,k_c,sym_a},3u,false);
    CettaAtomId p7_nested_val = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_kca},3u,false);

    /* Carrier decline: (f a (g (TAG_LIST c) a)) -> -1 */
    CettaAtomId carrier = cetta_tu_add_expr(&b,CETTA_SYMBOL_ID_NONE,(CettaAtomId[]){tag_list,sym_c},2u,false);
    CettaAtomId g_car = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,carrier,sym_a},3u,false);
    CettaAtomId p7_carrier = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_car},3u,false);

    /* Int & string exact values: (f 42 (g "hi" 42)) -> MUST MATCH (1) */
    CettaAtomId g_hi42 = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,str_hi,int_42},3u,false);
    CettaAtomId p7_int_str_ok = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,int_42,g_hi42},3u,false);

    /* Bool & int exact values: (f true (g 42 true)) -> MUST MATCH (1) */
    CettaAtomId g_42t = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,int_42,bool_t},3u,false);
    CettaAtomId p7_bool_ok = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,bool_t,g_42t},3u,false);

    /* Float decline: (f 3.14159 (g b 3.14159)) -> MUST DECLINE (-1) */
    CettaAtomId g_bpi = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b,flt_pi1},3u,false);
    CettaAtomId p7_float_dec = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,flt_pi1,g_bpi},3u,false);

    /* Stored var decline: (f $v0 (g b $v0)) -> MUST DECLINE (-1) when unbound, MISMATCH (0) when $0 pre-bound to sym_a */
    CettaAtomId g_bv0 = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b,var_v0},3u,true);
    CettaAtomId p7_var_dec = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,var_v0,g_bv0},3u,true);

    /* Expression holding variable: (f a (g (k $v0) a)) -> MUST DECLINE (-1) */
    CettaAtomId k_v0 = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,var_v0},2u,true);
    CettaAtomId g_kv0a = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,k_v0,sym_a},3u,true);
    CettaAtomId p7_expr_var_dec = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_kv0a},3u,true);

    /* Expression holding float child: (f a (g (k 3.14159) a)) -> MUST DECLINE (-1) via host callback */
    CettaAtomId k_pi = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,flt_pi1},2u,false);
    CettaAtomId g_kpia = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,k_pi,sym_a},3u,false);
    CettaAtomId p7_expr_flt_dec = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g_kpia},3u,false);

    /* Unrecorded decline: (f unrec (g b unrec)) -> -1 */
    CettaAtomId g_bun = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,sym_b,unrec},3u,false);
    CettaAtomId p7_unrec = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,unrec,g_bun},3u,false);

    /* ---- Pattern 12 terms: (f $0 (g (k $1 $2) (h $0))) ---- */
    CettaAtomId k_bc = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,sym_b,sym_c},3u,false);
    CettaAtomId h_a = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,sym_a},2u,false);
    CettaAtomId h_d = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,sym_d},2u,false);
    CettaAtomId g12_good = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,k_bc,h_a},3u,false);
    CettaAtomId p12_good = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g12_good},3u,false);
    CettaAtomId g12_bad = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,k_bc,h_d},3u,false);
    CettaAtomId p12_late_bad = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,sym_a,g12_bad},3u,false);
    CettaAtomId p12_head_bad = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,sym_a,g12_good},3u,false);

    /* ---- Pattern 16 terms: (f (k $0 $1) (g (h $1 $2) (k $0 $3))) ---- */
    CettaAtomId k_ab = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,sym_a,sym_b},3u,false);
    CettaAtomId h_bc = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,sym_b,sym_c},3u,false);
    CettaAtomId k_ad = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,sym_a,sym_d},3u,false);
    CettaAtomId k_cd = cetta_tu_add_expr(&b,23u,(CettaAtomId[]){sym_k,sym_c,sym_d},3u,false);
    CettaAtomId g16_good = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,h_bc,k_ad},3u,false);
    CettaAtomId p16_good = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,k_ab,g16_good},3u,false);
    CettaAtomId g16_bad = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,h_bc,k_cd},3u,false);
    CettaAtomId p16_late_bad = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,k_ab,g16_bad},3u,false);
    CettaAtomId p16_head_bad = cetta_tu_add_expr(&b,12u,(CettaAtomId[]){sym_h,k_ab,g16_good},3u,false);

    /* ---- Region B terms: eq_ids on (f 42 (g 3.14159 a)) ---- */
    CettaAtomId g_pi1 = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,flt_pi1,sym_a},3u,false);
    CettaAtomId eq_lhs = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,int_42,g_pi1},3u,false);
    CettaAtomId g_pi2 = cetta_tu_add_expr(&b,11u,(CettaAtomId[]){sym_g,flt_pi2,sym_a},3u,false);
    CettaAtomId eq_rhs_same = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,int_42,g_pi2},3u,false);
    CettaAtomId eq_rhs_diff = cetta_tu_add_expr(&b,10u,(CettaAtomId[]){sym_f,int_43,g_pi2},3u,false);
    /* Direct expression-head carrier/unrecorded/zero-tag controls (appended after eq_lhs=68) */
    CettaAtomId tag_zero = cetta_tu_add_internal_tag(&b,0);
    CettaAtomId p7_expr_carrier = cetta_tu_add_expr(&b,CETTA_SYMBOL_ID_NONE,(CettaAtomId[]){tag_list,sym_a,g_ba},3u,false);
    CettaAtomId p7_expr_unrec_head = cetta_tu_add_expr(&b,CETTA_SYMBOL_ID_NONE,(CettaAtomId[]){unrec,sym_a,g_ba},3u,false);
    CettaAtomId p7_expr_tag0_head = cetta_tu_add_expr(&b,CETTA_SYMBOL_ID_NONE,(CettaAtomId[]){tag_zero,sym_a,g_ba},3u,false);
    /* Final 16-byte symbol right at blob_pool tail (w + 4 == blob_words):
       matching against arity-3 expr pattern must mismatch (0), never decline (-1). */
    CettaAtomId sym_tail = cetta_tu_add_symbol(&b,99u);
    (void)sym_d;

    CettaTuSnapshot snap = cetta_tu_builder_snapshot(&b);

    const GenericPatNode pat7[7] = {
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_f, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 0u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_g, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 1u},
        {CETTA_NQ_NODE_VAR_REPEAT, 0, 0u, 0u},
    };
    const GenericPatNode pat12[12] = {
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_f, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 0u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_g, 0u, 0u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_k, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 1u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 2u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 2u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_h, 0u, 0u},
        {CETTA_NQ_NODE_VAR_REPEAT, 0, 0u, 0u},
    };
    const GenericPatNode pat16[16] = {
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_f, 0u, 0u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_k, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 1u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_g, 0u, 0u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_h, 0u, 0u},
        {CETTA_NQ_NODE_VAR_REPEAT, 0, 0u, 1u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 2u},
        {CETTA_NQ_NODE_EXPRESSION, 0, 3u, 0u},
        {CETTA_NQ_NODE_CONSTANT, sym_k, 0u, 0u},
        {CETTA_NQ_NODE_VAR_REPEAT, 0, 0u, 0u},
        {CETTA_NQ_NODE_VARIABLE, 0, 0u, 3u},
    };

    /* Bind host callback via ce_mir_cetta_tu_fill_symbols (verifying opt's direct binding seam). */
    CeMirSymbol syms[8];
    size_t nsyms = ce_mir_cetta_tu_fill_symbols(syms,8,custom_exact_callback_wrapper);
    size_t nallow = 0;
    const char *const *allow = ce_mir_cetta_tu_allow_foreign(&nallow);

    const char *opt_env = getenv("CESTA_MIR_OPT_LEVEL");
    unsigned mir_opt = opt_env ? (unsigned)strtoul(opt_env,NULL,10) : 2u;
    CeMirOptions nm_opts = {
        .mode = "host", .no_globals = true,
        .allow_foreign = allow, .nallow_foreign = nallow,
        .symbols = syms, .nsymbols = nsyms,
        .opt_level = mir_opt, .max_pp_lines = 1200, .max_header_inlines = 12,
        .gen_debug_level = 1
    };

    char b7l[512], b7u[512], b16u[512];
    snprintf(b7l,sizeof(b7l),"%s/mir_nm7_loop.bin",work_dir);
    snprintf(b7u,sizeof(b7u),"%s/mir_nm7_unroll.bin",work_dir);
    snprintf(b16u,sizeof(b16u),"%s/mir_nm16_unroll.bin",work_dir);

    const UnrollNode upat7[7] = {
        {2,0,0,3,0,0}, {0,0,0,0,0,sym_f}, {1,0,1,0,0,0}, {2,0,2,3,0,0},
        {0,3,0,0,0,sym_g}, {1,3,1,0,1,0}, {3,3,2,0,0,0},
    };
    const UnrollNode upat12[12] = {
        {2,0,0,3,0,0}, {0,0,0,0,0,sym_f}, {1,0,1,0,0,0}, {2,0,2,3,0,0},
        {0,3,0,0,0,sym_g}, {2,3,1,3,0,0}, {0,5,0,0,0,sym_k}, {1,5,1,0,1,0},
        {1,5,2,0,2,0}, {2,3,2,2,0,0}, {0,9,0,0,0,sym_h}, {3,9,1,0,0,0},
    };
    const UnrollNode upat16[16] = {
        {2,0,0,3,0,0}, {0,0,0,0,0,sym_f}, {2,0,1,3,0,0}, {0,2,0,0,0,sym_k},
        {1,2,1,0,0,0}, {1,2,2,0,1,0}, {2,0,2,3,0,0}, {0,6,0,0,0,sym_g},
        {2,6,1,3,0,0}, {0,8,0,0,0,sym_h}, {3,8,1,0,1,0}, {1,8,2,0,2,0},
        {2,6,2,3,0,0}, {0,12,0,0,0,sym_k}, {3,12,1,0,0,0}, {1,12,2,0,3,0},
    };

    CeMirParam lp7[6], lp12[6], lp16[6]; char lbuf7[6][256], lbuf12[6][256], lbuf16[6][256];
    CeMirParam up7[104], up12[104], up16[104];
    char uk7[104][24], uv7[104][32], uk12[104][24], uv12[104][32], uk16[104][24], uv16[104][32];
    size_t nlp7 = build_loop_params(2u,pat7,7u,lp7,lbuf7);
    size_t nlp12 = build_loop_params(3u,pat12,12u,lp12,lbuf12);
    size_t nlp16 = build_loop_params(4u,pat16,16u,lp16,lbuf16);
    size_t nup7 = build_unroll_params(2u,upat7,7u,up7,uk7,uv7);
    size_t nup12 = build_unroll_params(3u,upat12,12u,up12,uk12,uv12);
    size_t nup16 = build_unroll_params(4u,upat16,16u,up16,uk16,uv16);

    CeMirModule *m7l_j = NULL, *m7l_i = NULL, *m7u_j = NULL, *m7u_i = NULL;
    CeMirModule *m12l_j = NULL, *m12l_i = NULL, *m12u_j = NULL, *m12u_i = NULL;
    CeMirModule *m16l_j = NULL, *m16l_i = NULL, *m16u_j = NULL, *m16u_i = NULL;
    NestedMatchFn fn7l, ifn7l, fn7u, ifn7u, fn12l, ifn12l, fn12u, ifn12u, fn16l, ifn16l, fn16u, ifn16u;
    CeMirStats st7l = {0}, st7u = {0}, st12l = {0}, st12u = {0}, st16l = {0}, st16u = {0};

    if (!compile_inst_pair(loop_body,loop_blen,loop_man,loop_mlen,"NM7Loop","cetta_nested_match_spec",&nm_opts,lp7,nlp7,ref7l_p,b7l,&m7l_j,&m7l_i,&fn7l,&ifn7l,&st7l) ||
        !compile_inst_pair(unroll_body,unroll_blen,unroll_man,unroll_mlen,"NM7Unroll","cetta_nested_match_unrolled",&nm_opts,up7,nup7,ref7u_p,b7u,&m7u_j,&m7u_i,&fn7u,&ifn7u,&st7u) ||
        !compile_inst_pair(loop_body,loop_blen,loop_man,loop_mlen,"NM12Loop","cetta_nested_match_spec",&nm_opts,lp12,nlp12,NULL,NULL,&m12l_j,&m12l_i,&fn12l,&ifn12l,&st12l) ||
        !compile_inst_pair(unroll_body,unroll_blen,unroll_man,unroll_mlen,"NM12Unroll","cetta_nested_match_unrolled",&nm_opts,up12,nup12,ref12u_p,NULL,&m12u_j,&m12u_i,&fn12u,&ifn12u,&st12u) ||
        !compile_inst_pair(loop_body,loop_blen,loop_man,loop_mlen,"NM16Loop","cetta_nested_match_spec",&nm_opts,lp16,nlp16,NULL,NULL,&m16l_j,&m16l_i,&fn16l,&ifn16l,&st16l) ||
        !compile_inst_pair(unroll_body,unroll_blen,unroll_man,unroll_mlen,"NM16Unroll","cetta_nested_match_unrolled",&nm_opts,up16,nup16,ref16u_p,b16u,&m16u_j,&m16u_i,&fn16u,&ifn16u,&st16u))
        return 1;

    /* ---- 1. Exact Differential Suite for Pattern 7 (all 20 semantic + tail/head controls) ---- */
    uint64_t zero_in[16] = {0};
    uint64_t pre_a[16] = {sym_a, 0};
    uint64_t pre_c[16] = {sym_c, 0};
    struct { CettaAtomId term; const uint64_t *inv; uint32_t bm; int32_t exp_rc; uint32_t exp_fl; } p7_suite[20] = {
        { p7_good,            zero_in, 0u,  1, 2u }, /* 0: fresh match */
        { p7_nonlin_bad,      zero_in, 0u,  0, 0u }, /* 1: nonlinear mismatch */
        { p7_arity_bad,       zero_in, 0u,  0, 0u }, /* 2: arity mismatch */
        { p7_head_bad,        zero_in, 0u,  0, 0u }, /* 3: head mismatch */
        { p7_nested_val,      zero_in, 0u,  1, 2u }, /* 4: exact expr via host callback */
        { p7_carrier,         zero_in, 0u, -1, 0u }, /* 5: internal-tag carrier inside var slot decline */
        { p7_int_str_ok,      zero_in, 0u,  1, 2u }, /* 6: GV_INT + GV_STRING accepted */
        { p7_bool_ok,         zero_in, 0u,  1, 2u }, /* 7: GV_BOOL + GV_INT accepted */
        { p7_float_dec,       zero_in, 0u, -1, 0u }, /* 8: GV_FLOAT declined */
        { p7_var_dec,         zero_in, 0u, -1, 0u }, /* 9: stored ATOM_VAR declined */
        { p7_expr_var_dec,    zero_in, 0u, -1, 0u }, /* 10: EXPR with HAS_VARS declined */
        { p7_expr_flt_dec,    zero_in, 0u, -1, 0u }, /* 11: EXPR with float child declined via callback */
        { p7_unrec,           zero_in, 0u, -1, 0u }, /* 12: unrecorded declined */
        { p7_good,            pre_a,   1u,  1, 1u }, /* 13: pre-bound slot 0 matches, fresh=[1] */
        { p7_good,            pre_c,   1u,  0, 0u }, /* 14: pre-bound slot 0 mismatches */
        { p7_var_dec,         pre_a,   1u,  0, 0u }, /* 15: pre-bound slot 0 vs stored var => 0 not -1 */
        { p7_expr_carrier,    zero_in, 0u, -1, 0u }, /* 16: direct expr-head GV_INTERNAL_TAG(6) carrier decline */
        { p7_expr_unrec_head, zero_in, 0u, -1, 0u }, /* 17: direct expr-head unrecorded c0 decline */
        { p7_expr_tag0_head,  zero_in, 0u,  0, 0u }, /* 18: direct expr-head GV_INTERNAL_TAG(0) non-carrier mismatch */
        { sym_tail,           zero_in, 0u,  0, 0u }, /* 19: 16-byte leaf at blob_pool tail mismatches (never declines) */
    };
    uint64_t cb_before = g_custom_exact_calls;
    for (size_t i = 0; i < 20; ++i) {
        if (!verify_nm_case("PAT7",i,&snap,pat7,7u,2u,p7_suite[i].inv,p7_suite[i].bm,
                            p7_suite[i].term,p7_suite[i].exp_rc,p7_suite[i].exp_fl,
                            cetta_nm7_loop_aot,fn7l,ifn7l,cetta_nm7_unroll_aot,fn7u))
            return 1;
    }
    if (g_custom_exact_calls == cb_before) {
        fputs("custom host exact-value callback wrapper was never invoked!\n",stderr);
        return 1;
    }

    /* Verify Pattern 12 & Pattern 16 differential cases (unbound & pre-bound). */
    if (!verify_nm_case("PAT12",0,&snap,pat12,12u,3u,zero_in,0u,p12_good,1,3u,cetta_nm12_unroll_aot,fn12u,ifn12u,NULL,fn12l) ||
        !verify_nm_case("PAT12",1,&snap,pat12,12u,3u,pre_a,1u,p12_good,1,2u,cetta_nm12_unroll_aot,fn12u,ifn12u,NULL,fn12l) ||
        !verify_nm_case("PAT12",2,&snap,pat12,12u,3u,pre_c,1u,p12_good,0,0u,cetta_nm12_unroll_aot,fn12u,ifn12u,NULL,fn12l) ||
        !verify_nm_case("PAT12",3,&snap,pat12,12u,3u,zero_in,0u,p12_late_bad,0,0u,cetta_nm12_unroll_aot,fn12u,ifn12u,NULL,fn12l) ||
        !verify_nm_case("PAT12",4,&snap,pat12,12u,3u,zero_in,0u,p12_head_bad,0,0u,cetta_nm12_unroll_aot,fn12u,ifn12u,NULL,fn12l))
        return 1;
    if (!verify_nm_case("PAT16",0,&snap,pat16,16u,4u,zero_in,0u,p16_good,1,4u,cetta_nm16_unroll_aot,fn16u,ifn16u,NULL,fn16l) ||
        !verify_nm_case("PAT16",1,&snap,pat16,16u,4u,pre_a,1u,p16_good,1,3u,cetta_nm16_unroll_aot,fn16u,ifn16u,NULL,fn16l) ||
        !verify_nm_case("PAT16",2,&snap,pat16,16u,4u,pre_c,1u,p16_good,0,0u,cetta_nm16_unroll_aot,fn16u,ifn16u,NULL,fn16l) ||
        !verify_nm_case("PAT16",3,&snap,pat16,16u,4u,zero_in,0u,p16_late_bad,0,0u,cetta_nm16_unroll_aot,fn16u,ifn16u,NULL,fn16l) ||
        !verify_nm_case("PAT16",4,&snap,pat16,16u,4u,zero_in,0u,p16_head_bad,0,0u,cetta_nm16_unroll_aot,fn16u,ifn16u,NULL,fn16l))
        return 1;

    /* ---- 2. Slice (2) Regional Admission Protocol Check ---- */
    uint64_t dv[16] = {0}; uint8_t dfr[16] = {0};
    CettaNestedMatchCtx nm_ctx = {
        .snap = snap, .term = p7_good, .expected_store_format = CETTA_STORE_COMPACT32_V1,
        .slot_count = 2u,
        .call = { pre_a, dv, dfr, 2u, 1u, 0u, 0u },
        .fast_fn = fn7u, .fallback_nodes = pat7, .fallback_len = 7u
    };
    if (cetta_nested_match_dispatch(&nm_ctx) != cetta_nested_match_admit_answered ||
        nm_ctx.match_status != 1 || nm_ctx.call.out_bound_mask != 3u ||
        nm_ctx.call.out_fresh_len != 1u || dfr[0] != 1u || dv[1] != sym_b) {
        fprintf(stderr,"Region A dispatch admitted failed (st=%d bm=%u fl=%u)\n",
                nm_ctx.match_status,nm_ctx.call.out_bound_mask,nm_ctx.call.out_fresh_len);
        return 1;
    }
    nm_ctx.call.in_values = zero_in; nm_ctx.call.in_bound_mask = 0u; nm_ctx.term = p7_var_dec;
    if (cetta_nested_match_dispatch(&nm_ctx) != cetta_nested_match_admit_answered || nm_ctx.match_status != -1) {
        fprintf(stderr,"Region A dispatch stored-var decline failed\n"); return 1;
    }
    nm_ctx.expected_store_format = CETTA_STORE_WIDE64_V1; nm_ctx.term = p7_good;
    if (cetta_nested_match_dispatch(&nm_ctx) != cetta_nested_match_admit_done || nm_ctx.match_status != 1) {
        fprintf(stderr,"Region A dispatch guard decline failed\n"); return 1;
    }
    if (g_reg_stats[CETTA_REG_NM_ENTER] != 3 || g_reg_stats[CETTA_REG_NM_ADMITTED] != 2 ||
        g_reg_stats[CETTA_REG_NM_DECLINED] != 2 || g_reg_stats[CETTA_REG_NM_FALLBACK] != 2) {
        fprintf(stderr,"Region A protocol counters unexpected\n"); return 1;
    }

    /* ---- 2b. WIDE64_V1 negative control: COMPACT32-specialized MIR must decline WIDE64 snapshot! ---- */
    CettaTuBuilder bw;
    cetta_tu_builder_init(&bw,CETTA_STORE_WIDE64_V1);
    CettaAtomId wf = cetta_tu_add_symbol(&bw,10u);
    CettaAtomId wg = cetta_tu_add_symbol(&bw,11u);
    CettaAtomId wa = cetta_tu_add_symbol(&bw,20u);
    CettaAtomId wb = cetta_tu_add_symbol(&bw,21u);
    CettaAtomId wg_ba = cetta_tu_add_expr(&bw,11u,(CettaAtomId[]){wg,wb,wa},3u,false);
    CettaAtomId wp7 = cetta_tu_add_expr(&bw,10u,(CettaAtomId[]){wf,wa,wg_ba},3u,false);
    CettaTuSnapshot wsnap = cetta_tu_builder_snapshot(&bw);
    CettaNestedMatchCall wcall = { zero_in, dv, dfr, 2u, 0u, 0xdeadbeefu, 99u };
    if (fn7u(&wsnap,&wcall,wp7) != -1 || fn7l(&wsnap,&wcall,wp7) != -1 ||
        wcall.out_bound_mask != 0xdeadbeefu || wcall.out_fresh_len != 99u) {
        fputs("COMPACT32-specialized MIR failed to decline WIDE64_V1 snapshot\n",stderr);
        cetta_tu_builder_free(&bw);
        return 1;
    }
    cetta_tu_builder_free(&bw);

    /* ---- 3. Region B (EqIds, pure in-memory ce_mir_compile_instance: HE=0 & PeTTa=1 only; EQ_DIALECT=2 refused!) ---- */
    char lhs_eq_buf[24];
    snprintf(lhs_eq_buf,sizeof(lhs_eq_buf),"%llu",(unsigned long long)eq_lhs);
    CeMirParam eq_p[3] = {{"EQ_DIALECT","1"},{"STORE_FMT","1"},{"FIXED_LHS",lhs_eq_buf}};
    char err[512] = {0};
    {
        char *ref_eq = NULL, *ren_eq = NULL; size_t ref_eql = 0, ren_eql = 0;
        if (!load_file(refeq_p,&ref_eq,&ref_eql) ||
            !ce_mir_render_instance(eq_body,eq_blen,eq_man,eq_mlen,eq_p,3,&ren_eq,&ren_eql,err,sizeof(err)) ||
            ren_eql != ref_eql || memcmp(ren_eq,ref_eq,ref_eql) != 0) {
            fprintf(stderr,"Region B byte-identity vs jit-check --param FAILED (%s)\n",err);
            free(ref_eq); free(ren_eq); return 1;
        }
        free(ref_eq); free(ren_eq);
    }
    CeMirOptions eq_opts = {.mode="pure",.no_globals=true,.opt_level=2,.max_pp_lines=500,.max_header_inlines=12,
                            .params=eq_p,.nparams=3};
    CeMirModule *eq_jit = NULL, *eq_interp = NULL, *eq_bad = NULL;
    CeMirStats eq_js = {0}, eq_is = {0};
    if (!ce_mir_compile_instance(eq_body,eq_blen,eq_man,eq_mlen,"CettaEqIds",&eq_opts,&eq_jit,&eq_js,err,sizeof(err))) {
        fprintf(stderr,"MIR compile_instance Region B failed: %s\n",err); return 1;
    }
    CeMirOptions eq_iopts = eq_opts; eq_iopts.interpret = true;
    if (!ce_mir_compile_instance(eq_body,eq_blen,eq_man,eq_mlen,"CettaEqIds",&eq_iopts,&eq_interp,&eq_is,err,sizeof(err))) {
        fprintf(stderr,"MIR interp Region B failed: %s\n",err); return 1;
    }
    /* Negative control: pure in-memory ce_mir_compile_instance must refuse EQ_DIALECT=2! */
    CeMirParam eq_p_bad[3] = {{"EQ_DIALECT","2"},{"STORE_FMT","1"},{"FIXED_LHS",lhs_eq_buf}};
    CeMirOptions eq_bopts = eq_opts; eq_bopts.params = eq_p_bad;
    if (ce_mir_compile_instance(eq_body,eq_blen,eq_man,eq_mlen,"CettaEqIdsBad",&eq_bopts,&eq_bad,NULL,err,sizeof(err))) {
        fputs("ce_mir_compile_instance must refuse EQ_DIALECT=2\n",stderr); return 1;
    }
    if (!ce_mir_is_pure(eq_jit,"cetta_eq_ids_spec")) { fputs("Region B must be pure\n",stderr); return 1; }
    EqIdsFn eq_fn, eq_ifn;
    void *ea = ce_mir_lookup(eq_jit,"cetta_eq_ids_spec");
    void *eia = ce_mir_lookup(eq_interp,"cetta_eq_ids_spec");
    memcpy(&eq_fn,&ea,sizeof(eq_fn)); memcpy(&eq_ifn,&eia,sizeof(eq_ifn));

    const CettaAtomId eq_cases[6] = { eq_lhs, eq_rhs_same, eq_rhs_diff, sym_a, bool_t, unrec };
    const int32_t eq_expect[6] = { 1, 1, 0, 0, 0, -1 };
    for (size_t i = 0; i < 6; ++i) {
        int32_t rg = generic_eq_ids(CETTA_EQ_PETTA,&snap,eq_lhs,eq_cases[i]);
        int32_t ra = cetta_eq_ids_aot(&snap,eq_cases[i]);
        int32_t rj = eq_fn(&snap,eq_cases[i]);
        int32_t ri = eq_ifn(&snap,eq_cases[i]);
        if (rg != eq_expect[i] || ra != rg || rj != rg || ri != rg) {
            fprintf(stderr,"Region B mismatch case %zu: exp=%d gen=%d aot=%d jit=%d int=%d\n",
                    i,eq_expect[i],rg,ra,rj,ri);
            return 1;
        }
    }
    /* Verify HE (0) vs PeTTa (1) float semantics (+0/-0, NaN) purely in memory (zero subprocesses)! */
    {
        int32_t zero_expect[2] = { 1, 0 };
        int32_t nan_expect[2] = { 0, 1 };
        for (int d = 0; d < 2; ++d) {
            char dbuf[8], lhs_z[16], lhs_n[16];
            snprintf(dbuf,sizeof(dbuf),"%d",d);
            snprintf(lhs_z,sizeof(lhs_z),"%llu",(unsigned long long)flt_p0);
            snprintf(lhs_n,sizeof(lhs_n),"%llu",(unsigned long long)flt_nan);
            CeMirParam pz[3] = {{"EQ_DIALECT",dbuf},{"STORE_FMT","1"},{"FIXED_LHS",lhs_z}};
            CeMirParam pn[3] = {{"EQ_DIALECT",dbuf},{"STORE_FMT","1"},{"FIXED_LHS",lhs_n}};
            CeMirOptions lo = {.mode="pure",.no_globals=true,.opt_level=2,
                               .max_pp_lines=500,.max_header_inlines=12,.params=pz,.nparams=3};
            CeMirModule *mz = NULL, *mn = NULL; CeMirStats sz = {0}, sn = {0};
            if (!ce_mir_compile_instance(eq_body,eq_blen,eq_man,eq_mlen,"EqZero",&lo,&mz,&sz,err,sizeof(err))) {
                fprintf(stderr,"dialect %d (+0/-0) compile_instance failed: %s\n",d,err); return 1;
            }
            lo.params = pn;
            if (!ce_mir_compile_instance(eq_body,eq_blen,eq_man,eq_mlen,"EqNaN",&lo,&mn,&sn,err,sizeof(err))) {
                fprintf(stderr,"dialect %d (NaN) compile_instance failed: %s\n",d,err); return 1;
            }
            EqIdsFn fz, fn;
            void *az = ce_mir_lookup(mz,"cetta_eq_ids_spec"), *an = ce_mir_lookup(mn,"cetta_eq_ids_spec");
            memcpy(&fz,&az,sizeof(fz)); memcpy(&fn,&an,sizeof(fn));
            if (fz(&snap,flt_m0) != zero_expect[d] || fn(&snap,flt_nan2) != nan_expect[d]) {
                fprintf(stderr,"dialect %d float semantics mismatch\n",d); return 1;
            }
            ce_mir_unload(mz); ce_mir_unload(mn);
        }
    }
    /* Guard must decline CETTA_EQ_TCALC (2). */
    CettaEqIdsCtx eq_ctx = {.snap=snap,.lhs=eq_lhs,.rhs=eq_rhs_same,.dialect=CETTA_EQ_TCALC,
                            .expected_store_format=CETTA_STORE_COMPACT32_V1,.fast_fn=eq_fn};
    if (cetta_eq_ids_guard(&eq_ctx)) { fputs("Region B guard must decline EQ_TCALC\n",stderr); return 1; }

    /* ---- 4. Fair 5-Run Median Benchmarks: 7-, 12-, and 16-node patterns with pre-bound slots ---- */
    uint64_t in_mix[4][16] = {{0},{sym_a},{0},{sym_c}};
    uint32_t bm_mix[4] = {0u, 1u, 0u, 1u};
    uint64_t in_hit[4][16] = {{0},{sym_a},{0},{sym_a}};
    uint32_t bm_hit[4] = {0u, 1u, 0u, 1u};

    const CettaAtomId r7_mix[4]  = { p7_good,  p7_good,  p7_nonlin_bad, p7_good };
    const CettaAtomId r7_hit[4]  = { p7_good,  p7_good,  p7_int_str_ok, p7_good };
    const CettaAtomId r12_mix[4] = { p12_good, p12_good, p12_late_bad,  p12_good };
    const CettaAtomId r12_hit[4] = { p12_good, p12_good, p12_good,      p12_good };
    const CettaAtomId r16_mix[4] = { p16_good, p16_good, p16_late_bad,  p16_good };
    const CettaAtomId r16_hit[4] = { p16_good, p16_good, p16_good,      p16_good };

    PatternBenchRow rows[6] = {0};
    if (!bench_pattern_5runs("PAT7_MIX", &snap,pat7, 7u, 2u,r7_mix, in_mix,bm_mix,iters,fn7l, cetta_nm7_loop_aot,fn7u, cetta_nm7_unroll_aot, &rows[0]) ||
        !bench_pattern_5runs("PAT7_HIT", &snap,pat7, 7u, 2u,r7_hit, in_hit,bm_hit,iters,fn7l, cetta_nm7_loop_aot,fn7u, cetta_nm7_unroll_aot, &rows[1]) ||
        !bench_pattern_5runs("PAT12_MIX",&snap,pat12,12u,3u,r12_mix,in_mix,bm_mix,iters,fn12l,NULL,              fn12u,cetta_nm12_unroll_aot,&rows[2]) ||
        !bench_pattern_5runs("PAT12_HIT",&snap,pat12,12u,3u,r12_hit,in_hit,bm_hit,iters,fn12l,NULL,              fn12u,cetta_nm12_unroll_aot,&rows[3]) ||
        !bench_pattern_5runs("PAT16_MIX",&snap,pat16,16u,4u,r16_mix,in_mix,bm_mix,iters,fn16l,NULL,              fn16u,cetta_nm16_unroll_aot,&rows[4]) ||
        !bench_pattern_5runs("PAT16_HIT",&snap,pat16,16u,4u,r16_hit,in_hit,bm_hit,iters,fn16l,NULL,              fn16u,cetta_nm16_unroll_aot,&rows[5]))
        return 1;

    rows[0].mir_loop_c2mir_us = rows[1].mir_loop_c2mir_us = st7l.c2mir_us;
    rows[0].mir_loop_gen_us   = rows[1].mir_loop_gen_us   = st7l.link_gen_us;
    rows[0].mir_unroll_c2mir_us = rows[1].mir_unroll_c2mir_us = st7u.c2mir_us;
    rows[0].mir_unroll_gen_us   = rows[1].mir_unroll_gen_us   = st7u.link_gen_us;
    rows[2].mir_loop_c2mir_us = rows[3].mir_loop_c2mir_us = st12l.c2mir_us;
    rows[2].mir_loop_gen_us   = rows[3].mir_loop_gen_us   = st12l.link_gen_us;
    rows[2].mir_unroll_c2mir_us = rows[3].mir_unroll_c2mir_us = st12u.c2mir_us;
    rows[2].mir_unroll_gen_us   = rows[3].mir_unroll_gen_us   = st12u.link_gen_us;
    rows[4].mir_loop_c2mir_us = rows[5].mir_loop_c2mir_us = st16l.c2mir_us;
    rows[4].mir_loop_gen_us   = rows[5].mir_loop_gen_us   = st16l.link_gen_us;
    rows[4].mir_unroll_c2mir_us = rows[5].mir_unroll_c2mir_us = st16u.c2mir_us;
    rows[4].mir_unroll_gen_us   = rows[5].mir_unroll_gen_us   = st16u.link_gen_us;

    for (int i = 0; i < 6; ++i) {
        printf("BENCH %-9s opt_rec=%.2f fair_iter=%.2f mir_loop=%.2f mir_unroll=%.2f aot_unroll=%.2f "
               "unroll_vs_fair=%.2fx unroll_vs_rec=%.2fx loop_vs_fair=%.2fx "
               "c2mir_u_us=%.0f gen_u_us=%.0f c2mir_l_us=%.0f gen_l_us=%.0f\n",
               rows[i].label,rows[i].rec_ns,rows[i].fair_ns,rows[i].mir_loop_ns,
               rows[i].mir_unroll_ns,rows[i].aot_unroll_ns,
               rows[i].fair_ns / rows[i].mir_unroll_ns,
               rows[i].rec_ns / rows[i].mir_unroll_ns,
               rows[i].fair_ns / rows[i].mir_loop_ns,
               rows[i].mir_unroll_c2mir_us,rows[i].mir_unroll_gen_us,
               rows[i].mir_loop_c2mir_us,rows[i].mir_loop_gen_us);
    }
    printf("PROTOCOL_THEOREMS nm=%s eq=%s\n",
           cesta_region_theorem(CESTA_REGION_cetta_nested_match),
           cesta_region_theorem(CESTA_REGION_cetta_eq_ids));
    printf("SEMANTIC_CHECKS pat7=20/20 pat12=5/5 pat16=5/5 eq=6/6 custom_cb_calls=%llu inst_mem_pat7u=%zu+%zuB inst_mem_pat16u=%zu+%zuB inst_mem_eq=%zu+%zuB\n",
           (unsigned long long)g_custom_exact_calls,
           st7u.heap_bytes,st7u.code_bytes,st16u.heap_bytes,st16u.code_bytes,eq_js.heap_bytes,eq_js.code_bytes);

    ce_mir_unload(m7l_j); ce_mir_unload(m7l_i); ce_mir_unload(m7u_j); ce_mir_unload(m7u_i);
    ce_mir_unload(m12l_j); ce_mir_unload(m12l_i); ce_mir_unload(m12u_j); ce_mir_unload(m12u_i);
    ce_mir_unload(m16l_j); ce_mir_unload(m16l_i); ce_mir_unload(m16u_j); ce_mir_unload(m16u_i);
    ce_mir_unload(eq_jit); ce_mir_unload(eq_interp);
    free(loop_body); free(loop_man); free(unroll_body); free(unroll_man); free(eq_body); free(eq_man);
    cetta_tu_builder_free(&b);
    return 0;
}
