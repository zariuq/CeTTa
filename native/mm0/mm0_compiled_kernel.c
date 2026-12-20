/* mm0_compiled_kernel.c - in-process C host driving MMBStream.module (cetta_mmb_reader)
 * and MM0Kernel.module over RcKernelHost with zero-copy MbExpr/MbExprList host views,
 * rc_kernel_mode.h (compiled default; checked and fast through the entry kernel.mm0 of
 * checked execution), and RcHoleLedger integration.
 *
 * Included at the end of native/mm0/mm0_kernel_instance.c (after rc_kernel_instance.inc).
 */
#include "mm0_kernel.h"
#include "mm0_internal.h"
#include "../rule_module/rc_instance_api.h"

#include <inttypes.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void mmk_retain_active_tables_locked(T *extra0, T *extra1, T *extra2);
static void mmk_ensure_table_headroom_locked(size_t need_tables);
static void mmk_theory_invalidate_cache(Mm0Theory *theory);

static inline uint64_t mmk_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static struct {
    uint64_t init_ns, mrm_stmt_ns, mrm_meta_ns, mrm_proof_ns, mrm_unify_ns;
    uint64_t mmk_begin_ns, mmk_proof_ns, mmk_finish_ns, spec_ns, cleanup_ns;
    uint64_t pcmds_n, ucmds_n;
} g_mmk_prof;

extern const RcInstanceApi cetta_mmb_reader;

#define MM0_HOLE_ID_BASE UINT32_C(0x1000000)
#define MM0_MRM_BATCH 256u

/* ── mode (compiled default; the entry kernel.mm0 of checked execution) ── */

static RcKernelMode mm0_resolve_mode(void) {
    return rc_kernel_mode_of(CETTA_CHECK_KERNEL_MM0);
}

RcKernelMode mm0_kernel_get_mode(void) {
    return mm0_resolve_mode();
}

/* ── cetta_mmb_reader (MMBStream.module) cached IDs ───────────────────── */

static struct {
    bool ready;
    int j_header, j_sorts, j_term_entry, j_thm_entry, j_type_words, j_stmt, j_cmds;
    int s_state, s_hdr, s_tys, s_cmds, s_sorts, s_nat, s_byte, s_bit, s_reason;
    int c_hdr_ok, c_hdr_data, c_sorts_ok, c_sorts_nil, c_sorts_cons;
    int c_term_ok, c_thm_ok, c_tys_ok, c_tys_nil, c_tys_cons;
    int c_stmt_end, c_stmt_ok, c_cmds_done, c_cmds_nil, c_cmds_cons, c_cmds_err;
    int c_cmd_chunk_push, c_malformed, c_bit0, c_bit1;
} g_mrm;

static int mrm_req_ctor(const RcInstanceApi *R, const char *name) {
    int id = R->ctor_named(name);
    if (id < 0) rc_kh_fail("MMBStream missing constructor");
    return id;
}

static int mrm_req_sort(const RcInstanceApi *R, const char *name) {
    int id = R->sort_named(name);
    if (id < 0) rc_kh_fail("MMBStream missing sort");
    return id;
}

static void mrm_init_ids(const RcInstanceApi *R) {
    if (g_mrm.ready) return;
    g_mrm.j_header     = mrm_req_ctor(R, "MMBReadHeader");
    g_mrm.j_sorts      = mrm_req_ctor(R, "MMBReadSorts");
    g_mrm.j_term_entry = mrm_req_ctor(R, "MMBReadTermEntry");
    g_mrm.j_thm_entry  = mrm_req_ctor(R, "MMBReadThmEntry");
    g_mrm.j_type_words = mrm_req_ctor(R, "MMBReadTypeWords");
    g_mrm.j_stmt       = mrm_req_ctor(R, "MMBReadStmt");
    g_mrm.j_cmds       = mrm_req_ctor(R, "MMBReadCmds");

    g_mrm.s_state  = mrm_req_sort(R, "CodecState");
    g_mrm.s_hdr    = mrm_req_sort(R, "MMBHeaderVal");
    g_mrm.s_tys    = mrm_req_sort(R, "MMBTypeWords");
    g_mrm.s_cmds   = mrm_req_sort(R, "MMBCmds");
    g_mrm.s_sorts  = mrm_req_sort(R, "MMBSorts");
    g_mrm.s_nat    = mrm_req_sort(R, "Nat");
    g_mrm.s_byte   = mrm_req_sort(R, "Byte");
    g_mrm.s_bit    = mrm_req_sort(R, "Bit");
    g_mrm.s_reason = mrm_req_sort(R, "MMBReason");

    g_mrm.c_hdr_ok     = mrm_req_ctor(R, "MMBHeaderOK");
    g_mrm.c_hdr_data   = mrm_req_ctor(R, "MMBHeaderData");
    g_mrm.c_sorts_ok   = mrm_req_ctor(R, "MMBSortsOK");
    g_mrm.c_sorts_nil  = mrm_req_ctor(R, "MMBSortsNil");
    g_mrm.c_sorts_cons = mrm_req_ctor(R, "MMBSortsCons");
    g_mrm.c_term_ok    = mrm_req_ctor(R, "MMBTermEntryOK");
    g_mrm.c_thm_ok     = mrm_req_ctor(R, "MMBThmEntryOK");
    g_mrm.c_tys_ok     = mrm_req_ctor(R, "MMBTypeWordsOK");
    g_mrm.c_tys_nil    = mrm_req_ctor(R, "MMBTysNil");
    g_mrm.c_tys_cons   = mrm_req_ctor(R, "MMBTysCons");
    g_mrm.c_stmt_end   = mrm_req_ctor(R, "MMBStmtEnd");
    g_mrm.c_stmt_ok    = mrm_req_ctor(R, "MMBStmtOK");
    g_mrm.c_cmds_done  = mrm_req_ctor(R, "MMBCmdStreamDone");
    g_mrm.c_cmds_nil   = mrm_req_ctor(R, "MMBCmdsNil");
    g_mrm.c_cmds_cons  = mrm_req_ctor(R, "MMBCmdsCons");
    g_mrm.c_cmds_err   = mrm_req_ctor(R, "MMBCmdsErr");
    g_mrm.c_cmd_chunk_push = mrm_req_ctor(R, "MMBCmdChunkPush");
    g_mrm.c_malformed  = mrm_req_ctor(R, "MMBMalformed");
    g_mrm.c_bit0       = mrm_req_ctor(R, "Bit0");
    g_mrm.c_bit1       = mrm_req_ctor(R, "Bit1");
    g_mrm.ready = true;
}

static size_t g_mrm_stop_base = 0;

static void mrm_on_fail(const char *what) {
    rc_kh_fail(what ? what : "MMB reader failure");
}

static bool mrm_stop_batch(void) {
    return (*cetta_mmb_reader.depth - g_mrm_stop_base) >= 1u;
}

/* ── budget / poll bridge ─────────────────────────────────────────────── */

static uint8_t g_mmk_weights[RC_NRULES];
static bool g_mmk_weights_ready = false;
static Mm0PollFn g_mmk_poll_fn = NULL;
static void *g_mmk_poll_ctx = NULL;

static bool mmk_interrupt_hook(void) {
    return g_mmk_poll_fn ? g_mmk_poll_fn(g_mmk_poll_ctx) : false;
}

static void mmk_init_weights(void) {
    if (g_mmk_weights_ready) return;
    memset(g_mmk_weights, 0, sizeof g_mmk_weights);
    for (int r = 0; r < RC_NRULES; ++r) {
        if (rc_rule_head[r] == C_mmb_run_unify ||
            (rc_rule_head[r] == C_mmb_step_proofs_go &&
             strcmp(rc_rule_label(r), "sp-go-nil") != 0)) {
            g_mmk_weights[r] = 1u;
        }
    }
    g_mmk_weights_ready = true;
}

static void mmk_budget_arm(Mm0Steps *steps, uint64_t *used_out) {
    *used_out = 0;
    if (steps->budget == UINT64_MAX && !steps->poll) {
        rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
        return;
    }
    mmk_init_weights();
    g_mmk_poll_fn = steps->poll;
    g_mmk_poll_ctx = steps->poll_context;
    uint64_t limit = 0;
    if (steps->budget != UINT64_MAX) {
        if (steps->used >= steps->budget)
            rc_kh_fail("budget exhausted");
        limit = steps->budget - steps->used;
    }
    rc_kh_budget_setup(used_out, limit, 0, g_mmk_weights,
                       steps->poll ? mmk_interrupt_hook : NULL);
}

static void mmk_budget_commit(Mm0Steps *steps, uint64_t delta) {
    rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
    g_mmk_poll_fn = NULL;
    g_mmk_poll_ctx = NULL;
    if (!delta) return;
    steps->used += delta;
    if (steps->budget != UINT64_MAX) {
        uint64_t rem = steps->used < steps->budget ? steps->budget - steps->used : 0;
        if (rem < (uint64_t)steps->until_check)
            steps->until_check = (uint32_t)(rem + 1u);
    }
}

/* ── MM0Kernel.module term construction helpers ───────────────────────── */

static inline T *mmk_bool(bool v) {
    return RC_NUL_symbolic(v ? C_bool_t : C_bool_f);
}

static inline T *mmk_nat(uint64_t v) {
    return RC_IMM(v);
}

static inline T *mmk_deps(uint64_t v) {
    return rc_bn_from_u64(v);
}

static inline T *mmk_sort_mods(uint8_t m) {
    uint64_t v = ((m & MM0_SORT_PURE) ? 8u : 0u)
               | ((m & MM0_SORT_STRICT) ? 4u : 0u)
               | ((m & MM0_SORT_PROVABLE) ? 2u : 0u)
               | ((m & MM0_SORT_FREE) ? 1u : 0u);
    return RC_IMM(v);
}

static void mmk_set_err(Mm0Error *dst, T *err, Mm0Status fallback_st,
                        const char *fallback_reason, int64_t stmt_off) {
    Mm0Status st = fallback_st;
    const char *reason = fallback_reason;
    if (err) {
        switch (RC_TAG_symbolic(err)) {
        case C_err_malformed:        st = MM0_MALFORMED; reason = "malformed MMB"; break;
        case C_err_next_stmt:        st = MM0_MALFORMED; reason = "Next statement incorrect"; break;
        case C_err_sort_ovf:         st = MM0_MALFORMED; reason = "sort table overflow"; break;
        case C_err_term_ovf:         st = MM0_MALFORMED; reason = "term table overflow"; break;
        case C_err_thm_ovf:          st = MM0_MALFORMED; reason = "theorem table overflow"; break;
        case C_err_local_term:       st = MM0_MALFORMED; reason = "local term not permitted"; break;
        case C_err_bad_opcode:       st = MM0_MALFORMED; reason = "unknown opcode"; break;
        case C_err_trunc_stream:     st = MM0_MALFORMED; reason = "truncated command stream"; break;
        case C_err_missing_sorts:    st = MM0_MALFORMED; reason = "not all sorts proved"; break;
        case C_err_missing_terms:    st = MM0_MALFORMED; reason = "not all terms proved"; break;
        case C_err_missing_thms:     st = MM0_MALFORMED; reason = "not all theorems proved"; break;
        case C_err_bad_ret_sort:     st = MM0_REFUSED;   reason = "bad return type"; break;
        case C_err_term_pure:        st = MM0_REFUSED;   reason = "term in pure sort"; break;
        case C_err_bad_binder_sort:  st = MM0_REFUSED;   reason = "bad binder sort"; break;
        case C_err_bound_strict:     st = MM0_REFUSED;   reason = "bound variable in strict sort"; break;
        case C_err_bad_binder_deps:  st = MM0_REFUSED;   reason = "bad binder deps"; break;
        case C_err_bad_ret_type:     st = MM0_REFUSED;   reason = "bad return type"; break;
        case C_err_stack_not_one:    st = MM0_REFUSED;   reason = "stack has != one element"; break;
        case C_err_bad_stack_slot:   st = MM0_REFUSED;   reason = "bad stack slot"; break;
        case C_err_type_mismatch:    st = MM0_REFUSED;   reason = "type mismatch"; break;
        case C_err_unaccounted_deps: st = MM0_REFUSED;   reason = "type has unaccounted dependencies"; break;
        case C_err_not_provable:     st = MM0_REFUSED;   reason = "sort is not a provable sort"; break;
        case C_err_bad_ref:          st = MM0_REFUSED;   reason = "bad ref step"; break;
        case C_err_conv_ref:         st = MM0_REFUSED;   reason = "ConvRef unify error"; break;
        case C_err_refl:             st = MM0_REFUSED;   reason = "Refl unify failure"; break;
        case C_err_cong:             st = MM0_REFUSED;   reason = "Cong unify error"; break;
        case C_err_not_def:          st = MM0_REFUSED;   reason = "not a definition"; break;
        case C_err_save_oblig:       st = MM0_REFUSED;   reason = "Can't save proof obligation"; break;
        case C_err_bad_dummy_sort:   st = MM0_REFUSED;   reason = "bad dummy sort"; break;
        case C_err_dummy_strict:     st = MM0_REFUSED;   reason = "dummy variable in strict sort"; break;
        case C_err_dummy_free:       st = MM0_REFUSED;   reason = "dummy variable in free sort"; break;
        case C_err_dummy_limit:      st = MM0_REFUSED;   reason = "too many bound variables (MMB limit 55)"; break;
        case C_err_def_opcode:       st = MM0_REFUSED;   reason = "invalid opcode in def"; break;
        case C_err_sorry:            st = MM0_REFUSED;   reason = "proof uses Sorry"; break;
        case C_err_term_oob:         st = MM0_REFUSED;   reason = "term out of range"; break;
        case C_err_thm_oob:          st = MM0_REFUSED;   reason = "theorem out of range"; break;
        case C_err_dv:               st = MM0_REFUSED;   reason = "disjoint variable violation"; break;
        case C_err_u_unfinished:     st = MM0_REFUSED;   reason = "unfinished unify stack"; break;
        case C_err_u_hyps_left:      st = MM0_REFUSED;   reason = "unfinished hypothesis stack"; break;
        case C_err_u_ref:            st = MM0_REFUSED;   reason = "unify failure at ref"; break;
        case C_err_u_term:           st = MM0_REFUSED;   reason = "unify failure at term"; break;
        case C_err_u_dummy_thm:      st = MM0_REFUSED;   reason = "Dummy command not allowed in theorem statements"; break;
        case C_err_u_dummy:          st = MM0_REFUSED;   reason = "unify failure at dummy"; break;
        case C_err_u_dummy_dv:       st = MM0_REFUSED;   reason = "dummy disjoint variable violation"; break;
        case C_err_u_hyp_def:        st = MM0_REFUSED;   reason = "Hyp command not allowed in definition statements"; break;
        case C_err_u_hyp_underflow:  st = MM0_REFUSED;   reason = "hypothesis stack underflow"; break;
        case C_err_hole_cycle:       st = MM0_REFUSED;   reason = "circular hole dependency"; break;
        case C_err_hole_not_open:    st = MM0_REFUSED;   reason = "hole is not open"; break;
        case C_err_sem_unknown_var:  st = MM0_MALFORMED; reason = "unknown variable"; break;
        case C_err_sem_unknown_term: st = MM0_MALFORMED; reason = "unknown term"; break;
        case C_err_sem_unknown_thm:  st = MM0_MALFORMED; reason = "unknown theorem"; break;
        case C_err_sem_arity:        st = MM0_REFUSED;   reason = "wrong number of arguments"; break;
        case C_err_sem_bound_deps:   st = MM0_REFUSED;   reason = "bound variables should not have dependencies"; break;
        case C_err_sem_stmt_dummy:   st = MM0_REFUSED;   reason = "a statement may not use proof dummies"; break;
        case C_err_sem_trans:        st = MM0_REFUSED;   reason = "conversion transitivity: the middle expressions differ"; break;
        case C_err_sem_unfold_dummies: st = MM0_REFUSED; reason = "unfold: wrong number of dummy images"; break;
        case C_err_sem_unfold_sort:  st = MM0_REFUSED;   reason = "unfold: a dummy image is not a bound variable of its sort"; break;
        case C_err_sem_unfold_fresh: st = MM0_REFUSED;   reason = "unfold: a dummy image is not fresh"; break;
        case C_err_sem_bad_hyp:      st = MM0_REFUSED;   reason = "no such hypothesis"; break;
        case C_err_sem_parent_mismatch: st = MM0_REFUSED; reason = "parent row does not prove the hypothesis"; break;
        case C_err_sem_claim_mismatch: st = MM0_REFUSED; reason = "the row's claim differs from its conclusion"; break;
        case C_err_sem_conv_parent:  st = MM0_REFUSED;   reason = "parent row does not prove the conversion's left side"; break;
        case C_err_sem_root_mismatch: st = MM0_REFUSED;  reason = "the proof does not conclude the statement"; break;
        default:                     st = MM0_REFUSED;   reason = fallback_reason; break;
        }
    }
    mm0_error_set(dst, st, reason);
    if (dst && dst->offset < 0) dst->offset = stmt_off;
}

static inline uint64_t mmk_pack_pcmd_word(uint64_t op, uint64_t data) {
    static const uint16_t ctor_tab[64] = {
        [MMB_PROOF_TERM]      = C_pc_term + 1u,
        [MMB_PROOF_TERM_SAVE] = C_pc_term_save + 1u,
        [MMB_PROOF_REF]       = C_pc_ref + 1u,
        [MMB_PROOF_DUMMY]     = C_pc_dummy + 1u,
        [MMB_PROOF_THM]       = C_pc_thm + 1u,
        [MMB_PROOF_THM_SAVE]  = C_pc_thm_save + 1u,
        [MMB_PROOF_HYP]       = C_pc_hyp + 1u,
        [MMB_PROOF_CONV]      = C_pc_conv + 1u,
        [MMB_PROOF_REFL]      = C_pc_refl + 1u,
        [MMB_PROOF_SYMM]      = C_pc_symm + 1u,
        [MMB_PROOF_CONG]      = C_pc_cong + 1u,
        [MMB_PROOF_UNFOLD]    = C_pc_unfold + 1u,
        [MMB_PROOF_CONV_CUT]  = C_pc_conv_cut + 1u,
        [MMB_PROOF_CONV_SAVE] = C_pc_conv_save + 1u,
        [MMB_PROOF_SAVE]      = C_pc_save + 1u,
        [MMB_PROOF_SORRY]     = C_pc_sorry + 1u,
    };
    static const uint64_t mask_tab[64] = {
        [MMB_PROOF_TERM]      = UINT64_MAX,
        [MMB_PROOF_TERM_SAVE] = UINT64_MAX,
        [MMB_PROOF_REF]       = UINT64_MAX,
        [MMB_PROOF_DUMMY]     = UINT64_MAX,
        [MMB_PROOF_THM]       = UINT64_MAX,
        [MMB_PROOF_THM_SAVE]  = UINT64_MAX,
    };
    if (__builtin_expect(op < 64u, 1)) {
        uint16_t tag = ctor_tab[op];
        if (__builtin_expect(tag != 0u, 1))
            return ((data & mask_tab[op]) << 16) | (uint64_t)tag;
    }
    return mmk_pack_cmd(C_pc_bad, 0u);
}

static inline uint32_t mmk_pack_ucmd_word(uint64_t op, uint64_t data) {
    static const uint8_t tag_tab[64] = {
        [MMB_UNIFY_TERM]      = 1u,
        [MMB_UNIFY_TERM_SAVE] = 2u,
        [MMB_UNIFY_REF]       = 3u,
        [MMB_UNIFY_DUMMY]     = 4u,
        [MMB_UNIFY_HYP]       = 5u,
    };
    static const uint32_t mask_tab[64] = {
        [MMB_UNIFY_TERM]      = UINT32_MAX,
        [MMB_UNIFY_TERM_SAVE] = UINT32_MAX,
        [MMB_UNIFY_REF]       = UINT32_MAX,
        [MMB_UNIFY_DUMMY]     = UINT32_MAX,
    };
    if (__builtin_expect(op < 64u, 1)) {
        uint8_t tag = tag_tab[op];
        if (__builtin_expect(tag != 0u, 1)) {
            uint64_t d = data & (uint64_t)mask_tab[op];
            if (__builtin_expect(d >= (UINT64_C(1) << 29), 0))
                d = (UINT64_C(1) << 29) - 1u;
            return ((uint32_t)d << 3) | (uint32_t)tag;
        }
    }
    return mmk_pack_ucmd32(C_uc_bad, 0u);
}

static inline void *mmk_decl_pack_alloc(size_t bytes, size_t align) {
    return mmk_decl_store_alloc(mmk_decl_store(), bytes, align);
}

/* Convert MMBStream's MMBTypeWords into a compact uint32_t MbTyList host view in decl_store.
 * If split_last != NULL, pops the last element into *split_last (for term retTy). */
static T *mmk_convert_type_words(const RcInstanceApi *R, struct T *r_list, T **split_last) {
    size_t cap = 16, n = 0;
    uint64_t small[16];
    uint64_t *buf = small;
    struct T *cur = r_list;
    for (;;) {
        size_t got = R->list_u64_1(g_mrm.s_tys, &cur, g_mrm.c_tys_cons, g_mrm.s_nat, buf + n, cap - n);
        n += got;
        if (n < cap) break;
        size_t ncap = cap * 2u;
        uint64_t *nb = (buf == small) ? (uint64_t *)malloc(ncap * sizeof(uint64_t))
                                      : (uint64_t *)realloc(buf, ncap * sizeof(uint64_t));
        if (!nb) {
            if (buf != small) free(buf);
            rc_kh_fail("out of memory converting MMB type words");
        }
        if (buf == small) memcpy(nb, small, n * sizeof(uint64_t));
        buf = nb;
        cap = ncap;
    }
    if (R->view(g_mrm.s_tys, cur, NULL) != g_mrm.c_tys_nil) {
        if (buf != small) free(buf);
        rc_kh_fail("MMBStream malformed type word list");
    }
    if (split_last) {
        if (n == 0) {
            if (buf != small) free(buf);
            rc_kh_fail("missing return type word");
        }
        size_t nargs = n - 1u;
        size_t nwords = 1u; /* sentinel */
        for (size_t i = 0; i < n; ++i)
            nwords += ((buf[i] & MMB_TYPE_DEPS_MASK) < (UINT64_C(1) << 23)) ? 1u : 3u;
        uint32_t *dst = (uint32_t *)mmk_decl_pack_alloc(nwords * sizeof(uint32_t), sizeof(uint32_t));
        if (!dst) {
            if (buf != small) free(buf);
            rc_kh_fail("out of memory storing MMB type words");
        }
        size_t pos = 0;
        for (size_t i = 0; i < nargs; ++i)
            pos += mmk_mbty_write(dst + pos, buf[i]);
        dst[pos++] = MMK_TY_SENTINEL32;
        uint32_t *ret_slot = dst + pos;
        mmk_mbty_write(ret_slot, buf[nargs]);
        *split_last = RC_IMM((uintptr_t)ret_slot);
        if (buf != small) free(buf);
        return nargs ? RC_IMM((uintptr_t)dst) : RC_IMM((uintptr_t)g_mmk_empty_tys);
    }
    if (n == 0) {
        if (buf != small) free(buf);
        return RC_IMM((uintptr_t)g_mmk_empty_tys);
    }
    size_t nwords = 1u;
    for (size_t i = 0; i < n; ++i)
        nwords += ((buf[i] & MMB_TYPE_DEPS_MASK) < (UINT64_C(1) << 23)) ? 1u : 3u;
    uint32_t *dst = (uint32_t *)mmk_decl_pack_alloc(nwords * sizeof(uint32_t), sizeof(uint32_t));
    if (!dst) {
        if (buf != small) free(buf);
        rc_kh_fail("out of memory storing MMB type words");
    }
    size_t pos = 0;
    for (size_t i = 0; i < n; ++i)
        pos += mmk_mbty_write(dst + pos, buf[i]);
    dst[pos] = MMK_TY_SENTINEL32;
    if (buf != small) free(buf);
    return RC_IMM((uintptr_t)dst);
}

/* Append one MMBStream MMBCmds list into packed u32 unify commands via bulk R->list_u64_2. */
static void mmk_append_ucmd_list(const RcInstanceApi *R, struct T *cur, size_t pend_base,
                                 uint32_t **packed, uint32_t *small_buf, size_t *n, size_t *cap) {
    uint64_t ops[MM0_MRM_BATCH], datas[MM0_MRM_BATCH];
    for (;;) {
        size_t got = R->list_u64_2(g_mrm.s_cmds, &cur, g_mrm.c_cmds_cons,
                                   g_mrm.s_nat, g_mrm.s_nat, ops, datas, MM0_MRM_BATCH);
        if (got == 0u) break;
        if (*n + got > *cap) {
            size_t ncap = *cap * 2u;
            while (ncap < *n + got) ncap *= 2u;
            uint32_t *nb = *packed == small_buf
                         ? (uint32_t *)malloc(ncap * sizeof(uint32_t))
                         : (uint32_t *)realloc(*packed, ncap * sizeof(uint32_t));
            if (!nb) {
                if (*packed != small_buf) free(*packed);
                R->pend_drop(pend_base);
                rc_kh_fail("out of memory decoding unify frames");
            }
            if (*packed == small_buf) memcpy(nb, small_buf, *n * sizeof(uint32_t));
            *packed = nb;
            *cap = ncap;
        }
        for (size_t i = 0; i < got; ++i)
            (*packed)[(*n)++] = mmk_pack_ucmd_word(ops[i], datas[i]);
    }
    if (R->view(g_mrm.s_cmds, cur, NULL) == g_mrm.c_cmds_err) {
        if (*n + 1u > *cap) {
            size_t ncap = *cap * 2u;
            uint32_t *nb = *packed == small_buf
                         ? (uint32_t *)malloc(ncap * sizeof(uint32_t))
                         : (uint32_t *)realloc(*packed, ncap * sizeof(uint32_t));
            if (!nb) {
                if (*packed != small_buf) free(*packed);
                R->pend_drop(pend_base);
                rc_kh_fail("out of memory decoding unify frames");
            }
            if (*packed == small_buf) memcpy(nb, small_buf, *n * sizeof(uint32_t));
            *packed = nb;
            *cap = ncap;
        }
        (*packed)[(*n)++] = mmk_pack_ucmd32(C_uc_err, 0u);
    }
}

/* Decode an MMB unify stream via cetta_mmb_reader (chunked MMBReadCmdChunk + bulk list_u64_2)
 * into a compact uint16_t UCmdList host view. */
static T *mmk_read_unify_cmds(const RcInstanceApi *R, struct T *full, uint64_t off) {
    size_t base = *R->depth;
    R->set_stop_hook(NULL);
    struct T *r_off = R->value_of_u64(g_mrm.s_nat, off);
    struct T *args[2] = {full, r_off};
    struct T *res = R->start(g_mrm.j_cmds, args);
    struct T *dk[2];
    if (!res || R->view(g_mrm.s_state, res, dk) != g_mrm.c_cmds_done) {
        R->pend_drop(base);
        rc_kh_fail("MMBStream unify read failed");
    }

    size_t depth = *R->depth;
    if (depth == base && R->view(g_mrm.s_cmds, dk[0], NULL) == g_mrm.c_cmds_nil) {
        return RC_IMM((uintptr_t)g_mmk_empty_ucmds);
    }

    uint32_t packed_small[MM0_MRM_BATCH + 4u];
    uint32_t *packed = packed_small;
    size_t n = 0, cap = MM0_MRM_BATCH + 4u;
    for (size_t fr = base; fr < depth; ++fr) {
        const RcPend *pf = &(*R->frames)[fr];
        if (__builtin_expect(pf->w != (uint16_t)g_mrm.c_cmd_chunk_push || pf->n < 1u, 0)) {
            if (packed != packed_small) free(packed);
            R->pend_drop(base);
            rc_kh_fail("MMBStream unexpected unify chunk frame");
        }
        mmk_append_ucmd_list(R, pf->a[0], base, &packed, packed_small, &n, &cap);
    }
    mmk_append_ucmd_list(R, dk[0], base, &packed, packed_small, &n, &cap);
    R->pend_drop(base);

    if (n == 0u) {
        if (packed != packed_small) free(packed);
        return RC_IMM((uintptr_t)g_mmk_empty_ucmds);
    }

    size_t n16 = 1u; /* trailing 0u sentinel */
    for (size_t i = 0; i < n; ++i)
        n16 += (packed[i] <= 0xFFFFu && (packed[i] & 7u) != 0u) ? 1u : 3u;
    uint16_t *dst = (uint16_t *)mmk_decl_pack_alloc(n16 * sizeof(uint16_t), sizeof(uint16_t));
    if (!dst) {
        if (packed != packed_small) free(packed);
        rc_kh_fail("out of memory storing unify stream");
    }
    size_t pos = 0;
    for (size_t i = 0; i < n; ++i)
        pos += mmk_ucmd_write16(dst + pos, packed[i]);
    dst[pos] = 0u;
    if (packed != packed_small) free(packed);
    return RC_IMM((uintptr_t)dst);
}

/* Feed one MMBStream MMBCmds chunk into MM0Kernel.module's mmb.step-proofs via bulk R->list_u64_2. */
static T *mmk_feed_proof_chunk(const RcInstanceApi *R, struct T *cur, T *sres, Mm0Steps *steps, bool *err_out) {
    uint64_t batch[MM0_MRM_BATCH + 2u];
    uint64_t ops[MM0_MRM_BATCH];
    uint64_t datas[MM0_MRM_BATCH];
    for (;;) {
        size_t got = R->list_u64_2(g_mrm.s_cmds, &cur, g_mrm.c_cmds_cons,
                                   g_mrm.s_nat, g_mrm.s_nat, ops, datas, MM0_MRM_BATCH);
        size_t n = 0;
        for (size_t i = 0; i < got; ++i)
            batch[n++] = mmk_pack_pcmd_word(ops[i], datas[i]);
        bool saw_err = false;
        if (got < MM0_MRM_BATCH && R->view(g_mrm.s_cmds, cur, NULL) == g_mrm.c_cmds_err) {
            batch[n++] = mmk_pack_cmd(C_pc_err, 0u);
            saw_err = true;
        }
        if (n == 0u) break;
        batch[n] = 0u;
        uint64_t t_kp = rc_kh_timing ? mmk_now_ns() : 0;
        uint64_t delta = 0;
        mmk_budget_arm(steps, &delta);
        T *ka[2] = {sres, RC_HOST_VAL(batch)};
        sres = rc_call(C_mmb_step_proofs, ka);
        mmk_budget_commit(steps, delta);
        if (rc_kh_timing) g_mmk_prof.mmk_proof_ns += mmk_now_ns() - t_kp;
        if (!sres) {
            R->set_stop_hook(NULL);
            rc_kh_fail("MM0Kernel step-proofs returned NULL");
        }
        if (RC_TAG_symbolic(sres) == C_sres_err) {
            *err_out = true;
            return sres;
        }
        if (got < MM0_MRM_BATCH || saw_err) break;
    }
    return sres;
}

/* Stream an MMB proof command sequence from cetta_mmb_reader in bounded 256-cmd chunks
 * (MMBReadCmdChunk) into MM0Kernel.module's mmb.step-proofs. */
static T *mmk_run_proof_stream(const RcInstanceApi *R, struct T *full, uint64_t body_off,
                               T *sres, Mm0Steps *steps, uint64_t *end_off_out) {
    *end_off_out = body_off;
    g_mrm_stop_base = *R->depth;
    R->set_stop_hook(mrm_stop_batch);
    struct T *r_off = R->value_of_u64(g_mrm.s_nat, body_off);
    struct T *r_args[2] = {full, r_off};
    struct T *r_val = R->start(g_mrm.j_cmds, r_args);
    for (;;) {
        bool stopped = (r_val == RC_STOPPED_VALUE);
        size_t depth = *R->depth;
        bool err = false;

        for (size_t fr = g_mrm_stop_base; fr < depth; ++fr) {
            const RcPend *pf = &(*R->frames)[fr];
            if (__builtin_expect(pf->w != (uint16_t)g_mrm.c_cmd_chunk_push || pf->n < 1u, 0)) {
                R->pend_drop(g_mrm_stop_base);
                R->set_stop_hook(NULL);
                rc_kh_fail("MMBStream unexpected pending chunk frame");
            }
            sres = mmk_feed_proof_chunk(R, pf->a[0], sres, steps, &err);
            if (err) {
                R->pend_drop(g_mrm_stop_base);
                R->set_stop_hook(NULL);
                return sres;
            }
        }

        if (!stopped) {
            struct T *dk[2];
            if (!r_val || R->view(g_mrm.s_state, r_val, dk) != g_mrm.c_cmds_done) {
                R->pend_drop(g_mrm_stop_base);
                R->set_stop_hook(NULL);
                rc_kh_fail("MMBStream proof stream failed");
            }
            if (!R->value_u64(g_mrm.s_nat, dk[1], end_off_out)) {
                R->pend_drop(g_mrm_stop_base);
                R->set_stop_hook(NULL);
                rc_kh_fail("MMBStream end offset out of u64");
            }
            sres = mmk_feed_proof_chunk(R, dk[0], sres, steps, &err);
            R->pend_drop(g_mrm_stop_base);
            R->set_stop_hook(NULL);
            if (err) return sres;
            /* Match mm0_mmb.c:419 charging 1 step for MMB_CMD_END. */
            Mm0Status st = mm0_step(steps);
            if (st == MM0_LIMIT) rc_kh_fail("budget exhausted");
            if (st == MM0_INTERRUPTED) rc_kh_fail("budget interrupted");
            return sres;
        }
        R->pend_drop(g_mrm_stop_base);
        r_val = R->resume();
    }
}

/* ── IdSet / Deps helpers for hole ledger synchronization ─────────────── */

static void mmk_idset_collect_rec(T *s, uint32_t bit, uint32_t prefix,
                                  uint32_t **buf, uint32_t *len, uint32_t *cap) {
    T *k[3];
    if (rc_view(S_IdSet, s, k) != C_ns_node) return;
    if (RC_TAG_symbolic(k[0]) == C_bool_t) {
        if (*len == *cap) {
            uint32_t ncap = *cap ? (*cap * 2u) : 16u;
            uint32_t *nb = (uint32_t *)realloc(*buf, (size_t)ncap * sizeof(uint32_t));
            if (!nb) rc_kh_fail("out of memory collecting IdSet");
            *buf = nb;
            *cap = ncap;
        }
        (*buf)[(*len)++] = prefix;
    }
    if (bit < 31u) {
        mmk_idset_collect_rec(k[1], bit + 1u, prefix, buf, len, cap);
        mmk_idset_collect_rec(k[2], bit + 1u, prefix | (UINT32_C(1) << bit), buf, len, cap);
    }
}

static T *mmk_idset_from_array(const uint32_t *ids, uint32_t n) {
    T *acc = rc_construct(C_ns_nil, NULL);
    for (uint32_t i = 0; i < n; ++i) {
        T *a1[1] = {mmk_nat(ids[i])};
        T *one = rc_call(C_ns_single, a1);
        T *a2[2] = {acc, one};
        acc = rc_call(C_ns_union, a2);
    }
    return acc;
}

/* ── Mm0CompiledSession (retains Thy for hole queries & fills) ────────── */

struct Mm0CompiledSession {
    RcKhClient client;
    RcHoleLedger *ledger;
    Mm0DeclStore decl_store;
    Mm0ThmInodeNode *thm_inode_head;
    T *st, *tt, *kt, *ht;
    bool has_thy;
    uint32_t next_hole_id;
    bool registered;
    struct Mm0CompiledSession *next_sess;
};

static Mm0CompiledSession *g_mmk_sessions = NULL;

static size_t mm0_session_mark_roots(void *state, void (*mark)(T *v)) {
    Mm0CompiledSession *s = (Mm0CompiledSession *)state;
    if (!s) return 0u;
    size_t n = 0u;
    if (s->has_thy && s->ht) {
        if (mark) mark(s->ht);
        ++n;
    }
    for (Mm0ThmInodeNode *v = s->thm_inode_head; v; v = v->next) {
        if (mark) mark(v->deps);
        ++n;
    }
    return n;
}

typedef struct {
    uint32_t hid;
    uint32_t owner_id;
    uint32_t idx;
    uint64_t offset;
    char hname[160];
    char owner_buf[96];
    char stmt_buf[160];
} Mm0PendingHole;

typedef struct {
    T *thy;
    T *st, *tt, *kt, *ht;
    Mm0Arena store;
    Mm0DeclStore decl_store;
    Mm0DeclMark decl_mark;
    Mm0ThmInodeNode *thm_inode_head;
    Mm0ThmInodeNode *saved_sess_inode_head;
    Mm0Spec *spec;
    Mm0MmbRetainer *retainer;
    uint8_t sort_mods[128];
    bool reader_begun;
    bool locked;
    bool client_reg;
    RcKhClient temp_client;
    Mm0CompiledSession *session;
    const Mm0Options *opts;
    Mm0Error *err;
    int64_t cur_stmt_off;
    uint32_t nsorts, nterms, nthms;
    Mm0ArenaMark theory_start;
    Mm0PendingHole *pending_holes;
    uint32_t npending_holes;
    uint32_t cap_pending_holes;
} Mm0LoadCtx;

static void mmk_register_holes(Mm0LoadCtx *ctx, T **thy_io, T *hrs,
                               uint32_t owner_id, const char *owner_name,
                               uint64_t offset, uint32_t *next_hole_io) {
    /* hrs is reversed elaboration order; collect then iterate forward. */
    uint32_t count = 0;
    for (T *cur = hrs; RC_TAG_symbolic(cur) == C_hrs_cons; cur = RC_KID_symbolic(cur, 1))
        ++count;
    if (!count) return;
    T *small[16];
    T **items = count <= 16u ? small : (T **)malloc((size_t)count * sizeof(T *));
    if (!items) rc_kh_fail("out of memory recording MM0 holes");
    uint32_t pos = count;
    for (T *cur = hrs; RC_TAG_symbolic(cur) == C_hrs_cons; cur = RC_KID_symbolic(cur, 1))
        items[--pos] = RC_KID_symbolic(cur, 0);

    for (uint32_t i = 0; i < count; ++i) {
        T *hr = items[i];
        uint32_t hid = (uint32_t)RC_IMM_VAL(RC_KID_symbolic(hr, 0));
        const Mm0MbExpr *goal = (const Mm0MbExpr *)RC_HOST_PTR(RC_KID_symbolic(hr, 1));
        T *hyps_list = RC_KID_symbolic(hr, 2);
        uint32_t nhyps = 0;
        for (T *hc = hyps_list; mmk_mbelist_tag(hc) == C_mbe_cons; hc = mmk_mbelist_kid(hc, 1))
            ++nhyps;

        /* Insert ka.hole entry at kt[hid] in Thy without shifting nk. */
        T *pa[2] = {*thy_io, mmk_nat(hid)};
        *thy_io = rc_call(C_thy_put_hole, pa);
        if (!*thy_io) {
            if (items != small) free(items);
            rc_kh_fail("thy.put-hole failed");
        }
        if (hid >= *next_hole_io) *next_hole_io = hid + 1u;

        if (ctx->npending_holes == ctx->cap_pending_holes) {
            uint32_t ncap = ctx->cap_pending_holes ? (ctx->cap_pending_holes * 2u) : 8u;
            Mm0PendingHole *nb = (Mm0PendingHole *)realloc(ctx->pending_holes, (size_t)ncap * sizeof *nb);
            if (!nb) {
                if (items != small) free(items);
                rc_kh_fail("out of memory buffering MM0 holes");
            }
            ctx->pending_holes = nb;
            ctx->cap_pending_holes = ncap;
        }
        Mm0PendingHole *ph = &ctx->pending_holes[ctx->npending_holes++];
        memset(ph, 0, sizeof *ph);
        ph->hid = hid;
        ph->owner_id = owner_id;
        ph->idx = i;
        ph->offset = offset;
        if (owner_name && owner_name[0]) {
            snprintf(ph->owner_buf, sizeof ph->owner_buf, "%s", owner_name);
            snprintf(ph->hname, sizeof ph->hname, "%s.hole.%u", owner_name, i);
        } else {
            snprintf(ph->owner_buf, sizeof ph->owner_buf, "#thm.%u", owner_id);
            snprintf(ph->hname, sizeof ph->hname, "#thm.%u.hole.%u", owner_id, i);
        }
        snprintf(ph->stmt_buf, sizeof ph->stmt_buf, "(mmb-sorry sort=%u hyps=%u head=%u app=%u)",
                 (unsigned)MMB_TYPE_SORT(goal->type), nhyps, (unsigned)goal->id, (unsigned)goal->app);
    }
    if (items != small) free(items);
}

static size_t mm0_temp_mark_roots(void *state, void (*mark)(T *v)) {
    Mm0LoadCtx *ctx = (Mm0LoadCtx *)state;
    if (!ctx) return 0u;
    size_t n = 0u;
    if (ctx->ht) {
        if (mark) mark(ctx->ht);
        ++n;
    }
    for (Mm0ThmInodeNode *v = ctx->thm_inode_head; v; v = v->next) {
        if (mark) mark(v->deps);
        ++n;
    }
    return n;
}

static bool mmk_spec_status(Mm0Error *error, Mm0Status status, int64_t stmt_off) {
    if (status == MM0_OK) return true;
    mm0_error_set(error, status, "specification");
    if (error && error->offset < 0) error->offset = stmt_off;
    return false;
}

static Mm0Status mm0_load_mmb_compiled_impl(Mm0CompiledSession *sess, Mm0Theory *theory,
                                            const uint8_t *mmb, size_t mmb_len,
                                            const char *spec, size_t spec_len,
                                            const Mm0Options *options_in, Mm0Error *error_in) {
    Mm0Options defaults;
    mm0_options_init(&defaults);
    Mm0Error local_error = {.status = MM0_OK, .offset = -1};

    Mm0LoadCtx ctx = {0};
    ctx.opts = options_in ? options_in : &defaults;
    ctx.err = error_in ? error_in : &local_error;
    *ctx.err = (Mm0Error){.status = MM0_OK, .offset = -1};
    ctx.cur_stmt_off = -1;

    if (!theory || !mmb) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "missing theory or file");
        return ctx.err->status;
    }
    if (theory->norder) {
        mm0_error_set(ctx.err, MM0_REFUSED, "an MMB file loads into an empty theory");
        return ctx.err->status;
    }
    if (!spec && !ctx.opts->without_spec) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "missing specification");
        return ctx.err->status;
    }

    Mm0Steps steps;
    mm0_steps_init(&steps, ctx.opts);
    ctx.theory_start = mm0_arena_mark(&theory->arena);
    ctx.session = sess;
    mm0_arena_init(&ctx.store);
    if (sess) {
        ctx.decl_mark = mmk_decl_store_mark(&sess->decl_store);
        ctx.saved_sess_inode_head = sess->thm_inode_head;
    } else {
        mmk_decl_store_init(&ctx.decl_store);
    }

    const RcInstanceApi *R = &cetta_mmb_reader;

    rc_kh_lock();
    ctx.locked = true;
    if (setjmp(rc_kh_jmp)) {
        const char *msg = rc_kh_fail_msg();
        if (msg && strstr(msg, "exhausted"))
            mm0_error_set(ctx.err, MM0_LIMIT, "step budget exhausted");
        else if (msg && strstr(msg, "interrupted"))
            mm0_error_set(ctx.err, MM0_INTERRUPTED, "interrupted");
        else if (msg && (strstr(msg, "memory") || strstr(msg, "allocation")))
            mm0_error_set(ctx.err, MM0_NOMEM, msg);
        else
            mm0_error_set(ctx.err, MM0_MALFORMED, msg ? msg : "compiled kernel failure");
        goto cleanup_fail;
    }
    rc_kh_jmp_arm_locked();

    uint64_t t_all = mmk_now_ns();
    memset(&g_mmk_prof, 0, sizeof g_mmk_prof);
    RcKhConfig cfg = {.relation_hook = NULL, .use_tables = true};
    rc_kh_init_locked(&cfg);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    ctx.temp_client.mark_roots = mm0_temp_mark_roots;
    ctx.temp_client.state = &ctx;
    rc_kh_register_client_locked(&ctx.temp_client);
    ctx.client_reg = true;
    if (sess && !sess->registered) {
        sess->client.mark_roots = mm0_session_mark_roots;
        sess->client.state = sess;
        rc_kh_register_client_locked(&sess->client);
        sess->registered = true;
    }

    R->set_fail_hook(mrm_on_fail);
    R->run_begin();
    ctx.reader_begun = true;
    mrm_init_ids(R);
    if (rc_kh_timing) g_mmk_prof.init_ns += mmk_now_ns() - t_all;

    if (!ctx.opts->without_spec) {
        ctx.spec = mm0_spec_new(spec, spec_len, &steps);
        if (!ctx.spec) {
            mm0_error_set(ctx.err, MM0_NOMEM, "specification allocation");
            goto cleanup_fail;
        }
    }

    struct T *full = R->bytes_input(mmb, mmb_len);
    if (!full) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "MMB file exceeds 2 GiB slice bound");
        goto cleanup_fail;
    }

    /* 1. Header check via MMBStream.module */
    struct T *h_args[1] = {full};
    struct T *h_res = R->call(g_mrm.j_header, h_args);
    struct T *hk[1];
    if (!h_res || R->view(g_mrm.s_state, h_res, hk) != g_mrm.c_hdr_ok) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "invalid MMB header");
        goto cleanup_fail;
    }
    struct T *hd[7];
    if (R->view(g_mrm.s_hdr, hk[0], hd) != g_mrm.c_hdr_data) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "invalid MMB header payload");
        goto cleanup_fail;
    }
    uint64_t num_sorts = 0, num_terms = 0, num_thms = 0, p_terms = 0, p_thms = 0, p_proof = 0;
    if (!R->value_u64(g_mrm.s_nat, hd[0], &num_sorts) ||
        !R->value_u64(g_mrm.s_nat, hd[1], &num_terms) ||
        !R->value_u64(g_mrm.s_nat, hd[2], &num_thms) ||
        !R->value_u64(g_mrm.s_nat, hd[3], &p_terms) ||
        !R->value_u64(g_mrm.s_nat, hd[4], &p_thms) ||
        !R->value_u64(g_mrm.s_nat, hd[5], &p_proof)) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "MMB header field overflow");
        goto cleanup_fail;
    }

    /* 2. Sort modifier table via MMBStream.module */
    struct T *s_args[2] = {full, R->value_of_u64(g_mrm.s_nat, num_sorts)};
    struct T *s_res = R->call(g_mrm.j_sorts, s_args);
    struct T *sk[1];
    if (!s_res || R->view(g_mrm.s_state, s_res, sk) != g_mrm.c_sorts_ok) {
        mm0_error_set(ctx.err, MM0_MALFORMED, "invalid MMB sort table");
        goto cleanup_fail;
    }
    struct T *scur = sk[0];
    for (uint32_t i = 0; i < (uint32_t)num_sorts; ++i) {
        struct T *sck[2];
        if (R->view(g_mrm.s_sorts, scur, sck) != g_mrm.c_sorts_cons) {
            mm0_error_set(ctx.err, MM0_MALFORMED, "short MMB sort table");
            goto cleanup_fail;
        }
        uint64_t mb = 0;
        if (!R->value_u64(g_mrm.s_byte, sck[0], &mb)) {
            mm0_error_set(ctx.err, MM0_MALFORMED, "bad sort modifier byte");
            goto cleanup_fail;
        }
        ctx.sort_mods[i] = (uint8_t)mb;
        scur = sck[1];
    }

    MmbTables tables = {
        .file = mmb,
        .end = mmb + mmb_len,
        .num_sorts = (uint32_t)num_sorts,
        .sorts = mmb + 40,
        .nterms = 0,
        .term_table = mmb + p_terms,
        .nthms = 0,
        .thm_table = mmb + p_thms,
    };
    if (!ctx.opts->check_only) {
        ctx.retainer = mm0_mmb_retainer_new(theory, &tables, ctx.err);
        if (!ctx.retainer) {
            mm0_error_set(ctx.err, MM0_NOMEM, "retainer allocation");
            goto cleanup_fail;
        }
    }

    /* 3. Initialize MM0Kernel.module Thy */
    mmk_ensure_table_headroom_locked(3u);
    ctx.thy = rc_call(C_thy_empty, NULL);
    if (!ctx.thy) {
        mm0_error_set(ctx.err, MM0_NOMEM, "theory init");
        goto cleanup_fail;
    }
    ctx.st = RC_KID_symbolic(ctx.thy, 0);
    ctx.tt = RC_KID_symbolic(ctx.thy, 1);
    ctx.kt = RC_KID_symbolic(ctx.thy, 2);
    ctx.ht = RC_KID_symbolic(ctx.thy, 3);

    bool allow_holes = ctx.opts->allow_holes && (ctx.opts->hole_ledger != NULL || sess != NULL);
    RcHoleLedger *ledger = ctx.opts->hole_ledger ? ctx.opts->hole_ledger : (sess ? sess->ledger : NULL);
    T *pol = RC_NUL_symbolic(allow_holes ? C_pol_holes : C_pol_strict);
    uint32_t next_hole_id = sess ? sess->next_hole_id : MM0_HOLE_ID_BASE;

    /* 4. Statement loop driven by MMBStream.module + MM0Kernel.module */
    uint64_t off = p_proof;
    g_mmk_store = &ctx.store;
    g_mmk_decl_store = sess ? &sess->decl_store : &ctx.decl_store;
    g_mmk_thm_inode_head = sess ? &sess->thm_inode_head : &ctx.thm_inode_head;
    for (;;) {
        ctx.cur_stmt_off = (int64_t)off;
        struct T *st_args[2] = {full, R->value_of_u64(g_mrm.s_nat, off)};
        struct T *st_res = R->call(g_mrm.j_stmt, st_args);
        struct T *stk[5];
        int st_tag = st_res ? R->view(g_mrm.s_state, st_res, stk) : -1;
        if (st_tag == g_mrm.c_stmt_end) break;
        if (st_tag != g_mrm.c_stmt_ok) {
            mm0_error_set(ctx.err, MM0_MALFORMED, "proof command out of range");
            ctx.err->offset = ctx.cur_stmt_off;
            goto cleanup_fail;
        }
        uint64_t op = 0, sz = 0, data = 0, body_off = 0, next_off = 0;
        if (!R->value_u64(g_mrm.s_byte, stk[0], &op) ||
            !R->value_u64(g_mrm.s_nat, stk[1], &sz) ||
            !R->value_u64(g_mrm.s_nat, stk[2], &data) ||
            !R->value_u64(g_mrm.s_nat, stk[3], &body_off) ||
            !R->value_u64(g_mrm.s_nat, stk[4], &next_off)) {
            mm0_error_set(ctx.err, MM0_MALFORMED, "bad statement fields");
            ctx.err->offset = ctx.cur_stmt_off;
            goto cleanup_fail;
        }

        Mm0ArenaMark stmt_mark = mm0_arena_mark(&ctx.store);
        Mm0SpecNames spec_names = {0};

        if (op == MMB_STMT_SORT) {
            uint8_t mods = ctx.nsorts < num_sorts ? ctx.sort_mods[ctx.nsorts] : 0;
            T *ka[5] = {ctx.thy, mmk_nat(num_sorts), mmk_nat(sz), mmk_nat(data), mmk_sort_mods(mods)};
            T *tr = rc_call(C_mmb_stmt_sort, ka);
            if (!tr || RC_TAG_symbolic(tr) != C_tres_ok) {
                mmk_set_err(ctx.err, tr ? RC_KID_symbolic(tr, 0) : NULL,
                            MM0_MALFORMED, "sort verification failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            if (ctx.spec) {
                tables.nterms = ctx.nterms;
                tables.nthms = ctx.nthms;
                if (!mmk_spec_status(ctx.err, mm0_spec_sort(ctx.spec, &tables, ctx.nsorts, &spec_names, ctx.err), ctx.cur_stmt_off))
                    goto cleanup_fail;
            }
            if (ctx.retainer && !mm0_mmb_retainer_sort(ctx.retainer, ctx.nsorts, &spec_names))
                goto cleanup_fail;
            if (ctx.spec) mm0_spec_release(ctx.spec);
            ctx.thy = RC_KID_symbolic(tr, 0);
            ++ctx.nsorts;
        } else if (op == MMB_STMT_DEF || op == MMB_STMT_LOCAL_DEF) {
            bool is_local = (op == MMB_STMT_LOCAL_DEF);
            uint64_t nargs = 0, ret_sort = 0, p_args = 0;
            bool is_def = false;
            if (ctx.nterms < num_terms) {
                struct T *te_args[3] = {full, R->value_of_u64(g_mrm.s_nat, p_terms), R->value_of_u64(g_mrm.s_nat, ctx.nterms)};
                struct T *te_res = R->call(g_mrm.j_term_entry, te_args);
                struct T *tek[4];
                if (!te_res || R->view(g_mrm.s_state, te_res, tek) != g_mrm.c_term_ok) {
                    mm0_error_set(ctx.err, MM0_MALFORMED, "term table out of range");
                    ctx.err->offset = ctx.cur_stmt_off;
                    goto cleanup_fail;
                }
                int btag = R->view(g_mrm.s_bit, tek[1], NULL);
                is_def = (btag == g_mrm.c_bit1);
                if (!R->value_u64(g_mrm.s_nat, tek[0], &nargs) ||
                    !R->value_u64(g_mrm.s_nat, tek[2], &ret_sort) ||
                    !R->value_u64(g_mrm.s_nat, tek[3], &p_args)) {
                    mm0_error_set(ctx.err, MM0_MALFORMED, "bad term entry");
                    ctx.err->offset = ctx.cur_stmt_off;
                    goto cleanup_fail;
                }
            }
            T *pa[3] = {ctx.thy, mmk_nat(num_terms), mmk_nat(ret_sort)};
            T *pr = rc_call(C_mmb_term_precheck, pa);
            if (!pr || RC_TAG_symbolic(pr) != C_bres_ok) {
                mmk_set_err(ctx.err, pr ? RC_KID_symbolic(pr, 0) : NULL,
                            MM0_REFUSED, "term precheck failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            struct T *tw_args[3] = {full, R->value_of_u64(g_mrm.s_nat, p_args), R->value_of_u64(g_mrm.s_nat, nargs + 1u)};
            struct T *tw_res = R->call(g_mrm.j_type_words, tw_args);
            struct T *twk[2];
            if (!tw_res || R->view(g_mrm.s_state, tw_res, twk) != g_mrm.c_tys_ok) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "bad args pointer or reserved type bit");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            uint64_t unify_off = 0;
            if (!R->value_u64(g_mrm.s_nat, twk[1], &unify_off)) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "bad unify offset");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            T *ret_ty = NULL;
            T *arg_tys = mmk_convert_type_words(R, twk[0], &ret_ty);

            T *tr = NULL;
            if (!is_def) {
                T *ta[7] = {ctx.thy, mmk_nat(body_off), mmk_nat(next_off), mmk_bool(is_local),
                            mmk_nat(ret_sort), arg_tys, ret_ty};
                tr = rc_call(C_mmb_stmt_term_prim, ta);
            } else {
                T *ba[5] = {ctx.thy, pol, mmk_nat(ret_sort), arg_tys, ret_ty};
                T *sr = rc_call(C_mmb_def_begin, ba);
                if (!sr || RC_TAG_symbolic(sr) != C_sres_ok) {
                    mmk_set_err(ctx.err, sr ? RC_KID_symbolic(sr, 0) : NULL,
                                MM0_REFUSED, "def binder check failed", ctx.cur_stmt_off);
                    goto cleanup_fail;
                }
                uint64_t end_off = body_off;
                uint64_t t_ps = rc_kh_timing ? mmk_now_ns() : 0;
                uint64_t kp0 = g_mmk_prof.mmk_proof_ns;
                sr = mmk_run_proof_stream(R, full, body_off, sr, &steps, &end_off);
                if (rc_kh_timing) g_mmk_prof.mrm_proof_ns += (mmk_now_ns() - t_ps) - (g_mmk_prof.mmk_proof_ns - kp0);
                if (!sr || RC_TAG_symbolic(sr) != C_sres_ok) {
                    mmk_set_err(ctx.err, sr ? RC_KID_symbolic(sr, 0) : NULL,
                                MM0_REFUSED, "def proof failed", ctx.cur_stmt_off);
                    goto cleanup_fail;
                }
                uint64_t t_u = rc_kh_timing ? mmk_now_ns() : 0;
                T *ucmds = mmk_read_unify_cmds(R, full, unify_off);
                if (rc_kh_timing) g_mmk_prof.mrm_unify_ns += mmk_now_ns() - t_u;
                uint64_t t_f = rc_kh_timing ? mmk_now_ns() : 0;
                uint64_t delta = 0;
                mmk_budget_arm(&steps, &delta);
                T *fa[8] = {RC_KID_symbolic(sr, 0), mmk_nat(end_off), mmk_nat(next_off),
                            mmk_bool(is_local), mmk_nat(ret_sort), arg_tys, ret_ty, ucmds};
                tr = rc_call(C_mmb_def_finish, fa);
                mmk_budget_commit(&steps, delta);
                if (rc_kh_timing) g_mmk_prof.mmk_finish_ns += mmk_now_ns() - t_f;
            }
            if (!tr || RC_TAG_symbolic(tr) != C_tres_ok) {
                mmk_set_err(ctx.err, tr ? RC_KID_symbolic(tr, 0) : NULL,
                            MM0_REFUSED, "term/def verification failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            if (ctx.spec && !is_local) {
                tables.nterms = ctx.nterms;
                tables.nthms = ctx.nthms;
                if (!mmk_spec_status(ctx.err, mm0_spec_term(ctx.spec, &tables, ctx.nterms, &spec_names, ctx.err), ctx.cur_stmt_off))
                    goto cleanup_fail;
            }
            if (ctx.retainer && !mm0_mmb_retainer_term(ctx.retainer, ctx.nterms, is_local, &spec_names))
                goto cleanup_fail;
            if (ctx.spec) mm0_spec_release(ctx.spec);
            ctx.thy = RC_KID_symbolic(tr, 0);
            ++ctx.nterms;
        } else if (op == MMB_STMT_AXIOM || op == MMB_STMT_THM || op == MMB_STMT_LOCAL_THM) {
            bool is_thm = (op == MMB_STMT_THM || op == MMB_STMT_LOCAL_THM);
            bool is_axiom = (op == MMB_STMT_AXIOM);
            bool is_local = (op == MMB_STMT_LOCAL_THM);

            T *pa[2] = {ctx.thy, mmk_nat(num_thms)};
            T *pr = rc_call(C_mmb_thm_precheck, pa);
            if (!pr || RC_TAG_symbolic(pr) != C_bres_ok) {
                mmk_set_err(ctx.err, pr ? RC_KID_symbolic(pr, 0) : NULL,
                            MM0_MALFORMED, "theorem overflow", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            struct T *ke_args[3] = {full, R->value_of_u64(g_mrm.s_nat, p_thms), R->value_of_u64(g_mrm.s_nat, ctx.nthms)};
            struct T *ke_res = R->call(g_mrm.j_thm_entry, ke_args);
            struct T *kek[2];
            if (!ke_res || R->view(g_mrm.s_state, ke_res, kek) != g_mrm.c_thm_ok) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "theorem table out of range");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            uint64_t nargs = 0, p_args = 0;
            if (!R->value_u64(g_mrm.s_nat, kek[0], &nargs) ||
                !R->value_u64(g_mrm.s_nat, kek[1], &p_args)) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "bad theorem entry");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            struct T *tw_args[3] = {full, R->value_of_u64(g_mrm.s_nat, p_args), R->value_of_u64(g_mrm.s_nat, nargs)};
            struct T *tw_res = R->call(g_mrm.j_type_words, tw_args);
            struct T *twk[2];
            if (!tw_res || R->view(g_mrm.s_state, tw_res, twk) != g_mrm.c_tys_ok) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "bad args pointer or reserved type bit");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            uint64_t unify_off = 0;
            if (!R->value_u64(g_mrm.s_nat, twk[1], &unify_off)) {
                mm0_error_set(ctx.err, MM0_MALFORMED, "bad unify offset");
                ctx.err->offset = ctx.cur_stmt_off;
                goto cleanup_fail;
            }
            T *arg_tys = mmk_convert_type_words(R, twk[0], NULL);

            T *stmt_pol = (is_thm && allow_holes) ? pol : RC_NUL_symbolic(C_pol_strict);
            T *ba[4] = {ctx.thy, stmt_pol, arg_tys, mmk_nat(next_hole_id)};
            T *sr = rc_call(C_mmb_thm_begin, ba);
            if (!sr || RC_TAG_symbolic(sr) != C_sres_ok) {
                mmk_set_err(ctx.err, sr ? RC_KID_symbolic(sr, 0) : NULL,
                            MM0_REFUSED, "theorem binder check failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            uint64_t end_off = body_off;
            uint64_t t_ps = rc_kh_timing ? mmk_now_ns() : 0;
            uint64_t kp0 = g_mmk_prof.mmk_proof_ns;
            sr = mmk_run_proof_stream(R, full, body_off, sr, &steps, &end_off);
            if (rc_kh_timing) g_mmk_prof.mrm_proof_ns += (mmk_now_ns() - t_ps) - (g_mmk_prof.mmk_proof_ns - kp0);
            if (!sr || RC_TAG_symbolic(sr) != C_sres_ok) {
                mmk_set_err(ctx.err, sr ? RC_KID_symbolic(sr, 0) : NULL,
                            MM0_REFUSED, "theorem proof failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            uint64_t t_u = rc_kh_timing ? mmk_now_ns() : 0;
            T *ucmds = mmk_read_unify_cmds(R, full, unify_off);
            if (rc_kh_timing) g_mmk_prof.mrm_unify_ns += mmk_now_ns() - t_u;
            uint64_t t_f = rc_kh_timing ? mmk_now_ns() : 0;
            uint64_t delta = 0;
            mmk_budget_arm(&steps, &delta);
            T *fa[8] = {RC_KID_symbolic(sr, 0), mmk_nat(end_off), mmk_nat(next_off),
                        mmk_bool(is_thm), mmk_bool(is_axiom), mmk_bool(is_local), arg_tys, ucmds};
            T *tr = rc_call(C_mmb_thm_finish, fa);
            mmk_budget_commit(&steps, delta);
            if (rc_kh_timing) g_mmk_prof.mmk_finish_ns += mmk_now_ns() - t_f;
            if (!tr || RC_TAG_symbolic(tr) != C_tres_ok_holes) {
                mmk_set_err(ctx.err, tr ? RC_KID_symbolic(tr, 0) : NULL,
                            MM0_REFUSED, "theorem verification failed", ctx.cur_stmt_off);
                goto cleanup_fail;
            }
            if (ctx.spec && !is_local) {
                tables.nterms = ctx.nterms;
                tables.nthms = ctx.nthms;
                if (!mmk_spec_status(ctx.err, mm0_spec_thm(ctx.spec, &tables, ctx.nthms, is_axiom, &spec_names, ctx.err), ctx.cur_stmt_off))
                    goto cleanup_fail;
            }
            if (ctx.retainer && !mm0_mmb_retainer_thm(ctx.retainer, ctx.nthms, is_axiom, is_local, &spec_names))
                goto cleanup_fail;
            T *new_thy = RC_KID_symbolic(tr, 0);
            T *hrs = RC_KID_symbolic(tr, 1);
            if (RC_TAG_symbolic(hrs) == C_hrs_cons) {
                char owner_tmp[96] = {0};
                if (!is_local && spec_names.name) {
                    size_t nlen = spec_names.name_len < sizeof(owner_tmp) - 1u
                                  ? spec_names.name_len : sizeof(owner_tmp) - 1u;
                    memcpy(owner_tmp, spec_names.name, nlen);
                    owner_tmp[nlen] = '\0';
                }
                mmk_register_holes(&ctx, &new_thy, hrs, ctx.nthms, owner_tmp, (uint64_t)ctx.cur_stmt_off, &next_hole_id);
            }
            if (ctx.spec) mm0_spec_release(ctx.spec);
            ctx.thy = new_thy;
            ++ctx.nthms;
        } else {
            mm0_error_set(ctx.err, MM0_MALFORMED, "bad statement command");
            ctx.err->offset = ctx.cur_stmt_off;
            goto cleanup_fail;
        }

        /* Reclaim ALL per-statement temporary allocations in place (zero malloc/free per statement). */
        ctx.st = RC_KID_symbolic(ctx.thy, 0);
        ctx.tt = RC_KID_symbolic(ctx.thy, 1);
        ctx.kt = RC_KID_symbolic(ctx.thy, 2);
        ctx.ht = RC_KID_symbolic(ctx.thy, 3);
        mmk_retain_active_tables_locked(ctx.st, ctx.tt, ctx.kt);
        rc_runtime_reset();
        R->reset();
        mm0_arena_reset(&ctx.store, stmt_mark);
        ctx.thy = rc_mk4(C_thy, ctx.st, ctx.tt, ctx.kt, ctx.ht);
        off = next_off;
    }

    /* 5. End-of-file completeness check via MM0Kernel.module + spec_finish */
    T *ff_args[4] = {ctx.thy, mmk_nat(num_sorts), mmk_nat(num_terms), mmk_nat(num_thms)};
    T *ff_res = rc_call(C_mmb_finish_file, ff_args);
    if (!ff_res || RC_TAG_symbolic(ff_res) != C_bres_ok) {
        mmk_set_err(ctx.err, ff_res ? RC_KID_symbolic(ff_res, 0) : NULL,
                    MM0_MALFORMED, "not all declarations proved", ctx.cur_stmt_off);
        goto cleanup_fail;
    }
    if (ctx.spec) {
        tables.nterms = ctx.nterms;
        tables.nthms = ctx.nthms;
        if (!mmk_spec_status(ctx.err, mm0_spec_finish(ctx.spec, &tables, ctx.err), -1))
            goto cleanup_fail;
    }

    /* Commit holes atomically to RcHoleLedger and session ONLY on full MM0_OK. */
    if (ledger && ctx.npending_holes) {
        for (uint32_t i = 0; i < ctx.npending_holes; ++i) {
            const Mm0PendingHole *ph = &ctx.pending_holes[i];
            uint32_t lid = 0;
            if (!rc_hole_ledger_add(ledger, ph->hid, ph->hname, ph->owner_buf, ph->owner_id,
                                    ph->idx, ph->offset, "sorry", ph->stmt_buf, NULL, 0u, &lid)) {
                mm0_error_set(ctx.err, MM0_NOMEM, "out of memory committing holes");
                goto cleanup_fail;
            }
        }
    }
    if (sess) {
        sess->st = ctx.st;
        sess->tt = ctx.tt;
        sess->kt = ctx.kt;
        sess->ht = ctx.ht;
        sess->has_thy = true;
        sess->next_hole_id = next_hole_id;
    }

    /* Success cleanup */
    uint64_t t_cl = rc_kh_timing ? mmk_now_ns() : 0;
    if (rc_kh_timing) {
        uint64_t t_arr = 0, t_cells = 0;
        rc_table_stats(&t_arr, &t_cells);
        fprintf(stderr, "mm0_mem: store=%zu decl_store=%zu tables=%llu cells=%llu\n",
                ctx.store.held, (sess ? sess->decl_store.held : ctx.decl_store.held),
                (unsigned long long)t_arr, (unsigned long long)t_cells);
        rc_kh_dump_profile(stderr);
    }
    g_mmk_store = NULL;
    g_mmk_decl_store = NULL;
    g_mmk_thm_inode_head = NULL;
    free(ctx.pending_holes);
    ctx.pending_holes = NULL;
    R->set_stop_hook(NULL);
    R->set_fail_hook(NULL);
    R->run_end();
    ctx.reader_begun = false;
    mm0_spec_free(ctx.spec);
    mm0_mmb_retainer_free(ctx.retainer);
    mm0_arena_free(&ctx.store);
    if (!sess)
        mmk_decl_store_free(&ctx.decl_store);
    mmk_retain_active_tables_locked(NULL, NULL, NULL);
    if (ctx.client_reg) {
        rc_kh_unregister_client_locked(&ctx.temp_client);
        ctx.client_reg = false;
    }
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    mmk_theory_invalidate_cache(theory);
    if (rc_kh_timing) {
        g_mmk_prof.cleanup_ns += mmk_now_ns() - t_cl;
        uint64_t tot = mmk_now_ns() - t_all;
        fprintf(stderr,
                "mm0_prof: total=%.2fms init=%.2f mrm_proof=%.2f mrm_unify=%.2f "
                "mmk_proof=%.2f mmk_finish=%.2f cleanup=%.2f rest=%.2fms\n",
                (double)tot / 1e6, (double)g_mmk_prof.init_ns / 1e6,
                (double)g_mmk_prof.mrm_proof_ns / 1e6, (double)g_mmk_prof.mrm_unify_ns / 1e6,
                (double)g_mmk_prof.mmk_proof_ns / 1e6, (double)g_mmk_prof.mmk_finish_ns / 1e6,
                (double)g_mmk_prof.cleanup_ns / 1e6,
                (double)(tot - g_mmk_prof.init_ns - g_mmk_prof.mrm_proof_ns - g_mmk_prof.mrm_unify_ns
                         - g_mmk_prof.mmk_proof_ns - g_mmk_prof.mmk_finish_ns - g_mmk_prof.cleanup_ns) / 1e6);
    }
    return MM0_OK;

cleanup_fail:
    g_mmk_store = NULL;
    g_mmk_decl_store = NULL;
    g_mmk_thm_inode_head = NULL;
    free(ctx.pending_holes);
    ctx.pending_holes = NULL;
    rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
    g_mmk_poll_fn = NULL;
    g_mmk_poll_ctx = NULL;
    if (ctx.reader_begun) {
        R->set_stop_hook(NULL);
        R->set_fail_hook(NULL);
        R->run_end();
        R->retain(0);
        R->free_store();
        ctx.reader_begun = false;
    } else {
        R->set_fail_hook(NULL);
    }
    mm0_spec_free(ctx.spec);
    mm0_mmb_retainer_free(ctx.retainer);
    mm0_arena_free(&ctx.store);
    if (sess) {
        sess->thm_inode_head = ctx.saved_sess_inode_head;
        mmk_decl_store_reset(&sess->decl_store, ctx.decl_mark);
    } else {
        mmk_decl_store_free(&ctx.decl_store);
    }
    mm0_theory_rollback(theory, 0, ctx.theory_start);
    if (ctx.err->status == MM0_OK)
        mm0_error_set(ctx.err, MM0_REFUSED, "verification failed");
    if (ctx.err->decl[0] == 0 && ctx.cur_stmt_off >= 0) {
        const char *kind = ctx.nthms || ctx.nterms || ctx.nsorts ? "statement" : "header";
        snprintf(ctx.err->decl, sizeof ctx.err->decl, "%s at %lld (sorts %u, terms %u, theorems %u)",
                 kind, (long long)ctx.cur_stmt_off, ctx.nsorts, ctx.nterms, ctx.nthms);
    }
    mmk_retain_active_tables_locked(NULL, NULL, NULL);
    if (ctx.client_reg) {
        rc_kh_unregister_client_locked(&ctx.temp_client);
        ctx.client_reg = false;
    }
    rc_kh_finish_locked(true);
    rc_kh_unlock();
    mmk_theory_invalidate_cache(theory);
    return ctx.err->status;
}

/* ── Differential check against native/mm0 oracle ─────────────────────── */

static bool mm0_str_eq(const char *a, const char *b) {
    if (!a && !b) return true;
    if (!a || !b) return false;
    return strcmp(a, b) == 0;
}

static bool mm0_theories_match(const Mm0Theory *a, const Mm0Theory *b, char *diag, size_t dlen) {
    if (a->nsorts != b->nsorts || a->nterms != b->nterms ||
        a->nthms != b->nthms || a->norder != b->norder) {
        snprintf(diag, dlen, "counts differ: compiled=(%zu,%zu,%zu,%zu) oracle=(%zu,%zu,%zu,%zu)",
                 a->nsorts, a->nterms, a->nthms, a->norder,
                 b->nsorts, b->nterms, b->nthms, b->norder);
        return false;
    }
    for (size_t i = 0; i < a->nsorts; ++i) {
        if (a->sorts[i].mods != b->sorts[i].mods || !mm0_str_eq(a->sorts[i].name, b->sorts[i].name)) {
            snprintf(diag, dlen, "sort %zu differs", i);
            return false;
        }
    }
    for (size_t i = 0; i < a->nterms; ++i) {
        const Mm0TermDecl *ta = &a->terms[i], *tb = &b->terms[i];
        if (ta->nargs != tb->nargs || ta->nbound != tb->nbound || ta->ret_sort != tb->ret_sort ||
            ta->flags != tb->flags || ta->ndummies != tb->ndummies || !mm0_str_eq(ta->name, tb->name)) {
            snprintf(diag, dlen, "term %zu differs", i);
            return false;
        }
    }
    for (size_t i = 0; i < a->nthms; ++i) {
        const Mm0ThmDecl *ka = &a->thms[i], *kb = &b->thms[i];
        if (ka->nargs != kb->nargs || ka->nbound != kb->nbound || ka->nhyps != kb->nhyps ||
            ka->flags != kb->flags || !mm0_str_eq(ka->name, kb->name)) {
            snprintf(diag, dlen, "thm %zu differs", i);
            return false;
        }
    }
    return true;
}

/* ── Public mm0_load_mmb entry point (compiled default; diff / native-oracle) */

Mm0Status mm0_load_mmb(Mm0Theory *theory, const uint8_t *mmb, size_t mmb_len,
                       const char *spec, size_t spec_len,
                       const Mm0Options *options, Mm0Error *error) {
    RcKernelMode mode = mm0_resolve_mode();
    if (options && options->allow_holes) {
        /* Hole-aware mode is supported only on the compiled kernel. */
        if (mode == RC_KERNEL_DIFF)
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD, CETTA_CHECK_CAUSE_HOLES);
        return mm0_load_mmb_compiled_impl(NULL, theory, mmb, mmb_len, spec, spec_len, options, error);
    }
    if (mode == RC_KERNEL_NATIVE_ORACLE) {
        return mm0_load_mmb_native_oracle(theory, mmb, mmb_len, spec, spec_len, options, error);
    }
    if (mode == RC_KERNEL_COMPILED) {
        return mm0_load_mmb_compiled_impl(NULL, theory, mmb, mmb_len, spec, spec_len, options, error);
    }

    /* RC_KERNEL_DIFF (kernel.mm0 checked): run compiled and native oracle side by side; abort on any
     * disagreement.  A load either kernel could not finish (memory, interruption) says nothing of
     * the other's and is not compared. */
    bool orig_nonempty = (theory && theory->norder != 0);
    Mm0Error comp_err = {0}, orac_err = {0};
    Mm0Status comp_st = mm0_load_mmb_compiled_impl(NULL, theory, mmb, mmb_len, spec, spec_len, options, &comp_err);
    if (comp_st == MM0_INTERRUPTED || comp_st == MM0_NOMEM) {
        cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD, CETTA_CHECK_CAUSE_RESOURCE);
        if (error) *error = comp_err;
        return comp_st;
    }
    Mm0Options orac_opts;
    const Mm0Options *orac_opt_ptr = options;
    if (options && options->poll) {
        orac_opts = *options;
        orac_opts.poll = NULL;
        orac_opts.poll_context = NULL;
        orac_opt_ptr = &orac_opts;
    }
    Mm0Theory *oracle_th = NULL;
    Mm0Status orac_st;
    if (!theory || orig_nonempty) {
        orac_st = mm0_load_mmb_native_oracle(theory, mmb, mmb_len, spec, spec_len, orac_opt_ptr, &orac_err);
    } else {
        oracle_th = mm0_theory_new();
        if (!oracle_th) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD,
                                  CETTA_CHECK_CAUSE_RESOURCE);
            if (error) *error = comp_err;
            return MM0_NOMEM;
        }
        orac_st = mm0_load_mmb_native_oracle(oracle_th, mmb, mmb_len, spec, spec_len, orac_opt_ptr, &orac_err);
    }
    if (orac_st == MM0_NOMEM) {
        cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD, CETTA_CHECK_CAUSE_RESOURCE);
        mm0_theory_free(oracle_th);
        if (error) *error = comp_err;
        return comp_st;
    }
    if (comp_st != orac_st) {
        cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD);
        fprintf(stderr, "mm0 diff mismatch: compiled=%s (%s) oracle=%s (%s)\n",
                mm0_status_name(comp_st), comp_err.reason ? comp_err.reason : "",
                mm0_status_name(orac_st), orac_err.reason ? orac_err.reason : "");
        mm0_theory_free(oracle_th);
        abort();
    }
    if (comp_st == MM0_OK && oracle_th && (!options || !options->check_only)) {
        char diag[256] = {0};
        if (!mm0_theories_match(theory, oracle_th, diag, sizeof diag)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD);
            fprintf(stderr, "mm0 diff theory mismatch: %s\n", diag);
            mm0_theory_free(oracle_th);
            abort();
        }
    }
    cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_LOAD);
    mm0_theory_free(oracle_th);
    if (error) *error = comp_err;
    return comp_st;
}

/* ── Compiled session & hole-ledger API (Phase A verification hooks) ──── */

Mm0CompiledSession *mm0_compiled_session_new(RcHoleLedger *ledger) {
    Mm0CompiledSession *s = (Mm0CompiledSession *)calloc(1, sizeof *s);
    if (!s) return NULL;
    s->ledger = ledger;
    s->next_hole_id = MM0_HOLE_ID_BASE;
    mmk_decl_store_init(&s->decl_store);
    rc_kh_lock();
    s->next_sess = g_mmk_sessions;
    g_mmk_sessions = s;
    rc_kh_unlock();
    return s;
}

void mm0_compiled_session_free(Mm0CompiledSession *sess) {
    if (!sess) return;
    rc_kh_lock();
    Mm0CompiledSession **pp = &g_mmk_sessions;
    while (*pp && *pp != sess) pp = &(*pp)->next_sess;
    if (*pp == sess) *pp = sess->next_sess;
    sess->next_sess = NULL;
    sess->st = sess->tt = sess->kt = sess->ht = NULL;
    sess->has_thy = false;
    if (sess->registered) {
        rc_kh_unregister_client_locked(&sess->client);
        sess->registered = false;
    }
    if (g_kh_clients)
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
    rc_kh_unlock();
    mmk_decl_store_free(&sess->decl_store);
    free(sess);
}

Mm0Status mm0_compiled_session_load_mmb(Mm0CompiledSession *sess, Mm0Theory *theory,
                                        const uint8_t *mmb, size_t mmb_len,
                                        const char *spec, size_t spec_len,
                                        const Mm0Options *options, Mm0Error *error) {
    if (!sess) return MM0_MALFORMED;
    return mm0_load_mmb_compiled_impl(sess, theory, mmb, mmb_len, spec, spec_len, options, error);
}

Mm0ThmVerdict mm0_compiled_session_thm_verdict(Mm0CompiledSession *sess, uint32_t thm_id,
                                               uint32_t *out_axiom_count,
                                               uint32_t *out_open_hole_count) {
    if (out_axiom_count) *out_axiom_count = 0;
    if (out_open_hole_count) *out_open_hole_count = 0;
    if (!sess || !sess->has_thy) return MM0_VERDICT_ABSENT;

    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        g_mmk_decl_store = NULL;
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return MM0_VERDICT_ABSENT;
    }
    rc_kh_jmp_arm_locked();
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    g_mmk_decl_store = &sess->decl_store;

    T *thy = rc_mk4(C_thy, sess->st, sess->tt, sess->kt, sess->ht);
    T *ka[2] = {thy, mmk_nat(thm_id)};
    T *meta = rc_call(C_thy_thm_meta, ka);
    T *mk[2];
    if (!meta || rc_view(S_ThmMeta, meta, mk) != C_tm_meta) {
        g_mmk_decl_store = NULL;
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return MM0_VERDICT_ABSENT;
    }
    int auth = RC_TAG_symbolic(mk[0]);
    T *dk[2];
    if (rc_view(S_Deps, mk[1], dk) != C_deps) {
        g_mmk_decl_store = NULL;
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return MM0_VERDICT_ABSENT;
    }
    uint32_t *axs = NULL, naxs = 0, caxs = 0;
    uint32_t *hs = NULL, nhs = 0, chs = 0;
    mmk_idset_collect_rec(dk[0], 0u, 0u, &axs, &naxs, &caxs);
    mmk_idset_collect_rec(dk[1], 0u, 0u, &hs, &nhs, &chs);

    if (out_axiom_count) *out_axiom_count = naxs;
    if (out_open_hole_count) *out_open_hole_count = nhs;

    Mm0ThmVerdict verdict = MM0_VERDICT_ABSENT;
    if (auth == C_ka_axiom) {
        verdict = MM0_VERDICT_AXIOM;
    } else if (auth == C_ka_hole) {
        verdict = MM0_VERDICT_ADMITTED;
    } else if (nhs == 0u) {
        verdict = MM0_VERDICT_VERIFIED;
    } else {
        bool own = false;
        if (sess->ledger) {
            for (uint32_t i = 0; i < nhs; ++i) {
                uint32_t lid = 0;
                RcHoleView hv;
                if (rc_hole_ledger_find_by_name_id(sess->ledger, hs[i], &lid) &&
                    rc_hole_ledger_get(sess->ledger, lid, &hv) &&
                    hv.owner_id == thm_id) {
                    own = true;
                    break;
                }
            }
        }
        verdict = own ? MM0_VERDICT_ADMITTED : MM0_VERDICT_DEPENDENT;
    }
    free(axs);
    free(hs);
    g_mmk_decl_store = NULL;
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return verdict;
}

bool mm0_compiled_session_admit_hole(Mm0CompiledSession *sess, const char *name,
                                     const char *statement, uint32_t *out_thm_id,
                                     uint32_t *out_hole_id) {
    if (!sess) return false;
    Mm0ThmInodeNode *saved_inode_head = sess->thm_inode_head;
    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        sess->thm_inode_head = saved_inode_head;
        g_mmk_decl_store = NULL;
        g_mmk_thm_inode_head = NULL;
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return false;
    }
    rc_kh_jmp_arm_locked();
    RcKhConfig cfg = {.relation_hook = NULL, .use_tables = true};
    rc_kh_init_locked(&cfg);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    g_mmk_decl_store = &sess->decl_store;
    g_mmk_thm_inode_head = &sess->thm_inode_head;
    if (!sess->registered) {
        sess->client.mark_roots = mm0_session_mark_roots;
        sess->client.state = sess;
        rc_kh_register_client_locked(&sess->client);
        sess->registered = true;
    }
    T *thy = NULL;
    if (!sess->has_thy) {
        thy = rc_call(C_thy_empty, NULL);
        if (!thy) {
            sess->thm_inode_head = saved_inode_head;
            g_mmk_decl_store = NULL;
            g_mmk_thm_inode_head = NULL;
            rc_kh_finish_locked(true);
            rc_kh_unlock();
            return false;
        }
        sess->st = RC_KID_symbolic(thy, 0);
        sess->tt = RC_KID_symbolic(thy, 1);
        sess->kt = RC_KID_symbolic(thy, 2);
        sess->ht = RC_KID_symbolic(thy, 3);
        sess->has_thy = true;
    } else {
        thy = rc_mk4(C_thy, sess->st, sess->tt, sess->kt, sess->ht);
    }
    uint32_t tid = (uint32_t)RC_IMM_VAL(rc_table_next(sess->kt));
    T *aa[5] = {thy, mmk_nat(0), RC_IMM((uintptr_t)g_mmk_empty_tys),
                RC_IMM((uintptr_t)g_mmk_empty_ucmds), mmk_bool(false)};
    T *res = rc_call(C_thy_admit_hole, aa);
    if (!res || RC_TAG_symbolic(res) != C_tres_ok) {
        sess->thm_inode_head = saved_inode_head;
        g_mmk_decl_store = NULL;
        g_mmk_thm_inode_head = NULL;
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return false;
    }
    T *new_thy = RC_KID_symbolic(res, 0);
    sess->st = RC_KID_symbolic(new_thy, 0);
    sess->tt = RC_KID_symbolic(new_thy, 1);
    sess->kt = RC_KID_symbolic(new_thy, 2);
    sess->ht = RC_KID_symbolic(new_thy, 3);
    if (out_thm_id) *out_thm_id = tid;
    if (sess->ledger) {
        uint32_t lid = 0;
        if (!rc_hole_ledger_add(sess->ledger, tid, name ? name : "hole",
                                name ? name : "hole", tid, 0u, 0u, "unfinished",
                                statement ? statement : "", NULL, 0u, &lid)) {
            sess->thm_inode_head = saved_inode_head;
            g_mmk_decl_store = NULL;
            g_mmk_thm_inode_head = NULL;
            rc_kh_finish_locked(true);
            rc_kh_unlock();
            return false;
        }
        if (out_hole_id) *out_hole_id = lid;
    }
    g_mmk_decl_store = NULL;
    g_mmk_thm_inode_head = NULL;
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return true;
}

bool mm0_compiled_session_fill_hole(Mm0CompiledSession *sess, uint32_t hole_id,
                                    const uint32_t *fill_axioms, uint32_t fill_axiom_count,
                                    const uint32_t *fill_holes, uint32_t fill_hole_count) {
    if (!sess || !sess->has_thy || !sess->ledger) return false;
    RcHoleView hv;
    if (!rc_hole_ledger_get(sess->ledger, hole_id, &hv) || hv.status != RC_HOLE_OPEN)
        return false;
    uint32_t kernel_id = hv.name_id;

    /* Map fill_holes (ledger hole_ids) -> kernel name_ids for MM0Kernel.module. */
    uint32_t *k_holes = NULL;
    if (fill_hole_count) {
        k_holes = (uint32_t *)malloc((size_t)fill_hole_count * sizeof(uint32_t));
        if (!k_holes) return false;
        for (uint32_t i = 0; i < fill_hole_count; ++i) {
            RcHoleView fh;
            if (!rc_hole_ledger_get(sess->ledger, fill_holes[i], &fh)) {
                free(k_holes);
                return false;
            }
            k_holes[i] = fh.name_id;
        }
    }

    Mm0ThmInodeNode *saved_inode_head = sess->thm_inode_head;
    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        free(k_holes);
        sess->thm_inode_head = saved_inode_head;
        g_mmk_decl_store = NULL;
        g_mmk_thm_inode_head = NULL;
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return false;
    }
    rc_kh_jmp_arm_locked();
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    g_mmk_decl_store = &sess->decl_store;
    g_mmk_thm_inode_head = &sess->thm_inode_head;

    T *ax_set = mmk_idset_from_array(fill_axioms, fill_axiom_count);
    T *hl_set = mmk_idset_from_array(k_holes, fill_hole_count);
    T *dk[2] = {ax_set, hl_set};
    T *deps = rc_construct(C_deps, dk);
    free(k_holes);

    T *thy = rc_mk4(C_thy, sess->st, sess->tt, sess->kt, sess->ht);
    T *fa[3] = {thy, mmk_nat(kernel_id), deps};
    T *res = rc_call(C_thy_fill_hole, fa);
    if (!res || RC_TAG_symbolic(res) != C_tres_ok) {
        sess->thm_inode_head = saved_inode_head;
        g_mmk_decl_store = NULL;
        g_mmk_thm_inode_head = NULL;
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    if (!rc_hole_ledger_fill(sess->ledger, hole_id, fill_axioms, fill_axiom_count,
                             fill_holes, fill_hole_count)) {
        sess->thm_inode_head = saved_inode_head;
        g_mmk_decl_store = NULL;
        g_mmk_thm_inode_head = NULL;
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    T *new_thy = RC_KID_symbolic(res, 0);
    sess->st = RC_KID_symbolic(new_thy, 0);
    sess->tt = RC_KID_symbolic(new_thy, 1);
    sess->kt = RC_KID_symbolic(new_thy, 2);
    sess->ht = RC_KID_symbolic(new_thy, 3);
    g_mmk_decl_store = NULL;
    g_mmk_thm_inode_head = NULL;
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return true;
}


/* =========================================================================
 * Phase B: Compiled Semantic Route Host Layer & kernel.mm0 checked Dispatcher
 *
 * All logical checking (binders, dummies, variable/app typing, statements,
 * conversions, unfolding, fresh dummies, admissible substitution / DV,
 * proof rows, free-variable checks, and pure theory admission) runs inside
 * the rulec-compiled MM0Kernel.module over the same Thy, with hash-consed
 * Expr strictly distinct from Phase A's allocation-sensitive MbExpr.
 *
 * This host layer owns only: incremental builder state (Mm0Decl), issued
 * Mm0Conv handle tables and MM0_FOREIGN refusals, step-budget resume after
 * MM0_LIMIT / MM0_INTERRUPTED, warm Thy LRU table retention, and atomic
 * commit/rollback of Mm0Theory alongside Thy.
 * ========================================================================= */

#define MMK_MAX_WARM_THEORIES 4u

typedef struct {
    uint32_t concl_nonvar;
    uint32_t nhyps;
    uint32_t *hyp_nonvar;
} Mm0ThmCost;

typedef struct Mm0CompiledThy Mm0CompiledThy;
struct Mm0CompiledThy {
    Mm0Theory *theory;
    RcKhClient client;
    bool registered;
    bool warm;
    size_t synced_sorts, synced_terms, synced_thms;
    T *st, *tt, *kt, *ht;
    uint64_t lru_tick;
    /* Cached distinct non-var node counts per term body / theorem hyps+concl */
    uint32_t *term_body_nonvar;
    size_t cap_term_cost;
    Mm0ThmCost *thm_costs;
    size_t cap_thm_cost;
    /* Shadow theory for kernel.mm0 checked (NULL in compiled / native-oracle) */
    Mm0Theory *diff_oracle_th;
    Mm0CompiledThy *next_thy;
};

static Mm0CompiledThy *g_mmk_theories = NULL;
static uint64_t g_mmk_lru_tick = 0;

/* Scratch heap pointers held across rc_call/rc_construct while rc_kh_lock is
 * held; freed automatically on longjmp so OOM injection leaks zero bytes. */
static void *g_mmk_scratch[16];

static int mmk_scratch_track(void *p) {
    if (!p) return -1;
    for (int i = 0; i < 16; ++i) {
        if (!g_mmk_scratch[i]) { g_mmk_scratch[i] = p; return i; }
    }
    return -1;
}

static void mmk_scratch_set(int slot, void *newp) {
    if (slot >= 0 && slot < 16) g_mmk_scratch[slot] = newp;
    else (void)mmk_scratch_track(newp);
}

static void mmk_scratch_untrack(void *p) {
    if (!p) return;
    for (int i = 0; i < 16; ++i) {
        if (g_mmk_scratch[i] == p) { g_mmk_scratch[i] = NULL; break; }
    }
}

static void mmk_scratch_free(void *p) {
    if (!p) return;
    mmk_scratch_untrack(p);
    free(p);
}

static void mmk_scratch_free_all_locked(void) {
    for (int i = 0; i < 16; ++i) {
        if (g_mmk_scratch[i]) {
            free(g_mmk_scratch[i]);
            g_mmk_scratch[i] = NULL;
        }
    }
}

static size_t mmk_thy_mark_roots(void *state, void (*mark)(T *v)) {
    Mm0CompiledThy *ct = (Mm0CompiledThy *)state;
    if (!ct || !ct->warm || !ct->ht) return 0u;
    if (mark) mark(ct->ht);
    return 1u;
}

static size_t mmk_collect_active_tables_locked(T *keep[16], T *extra0, T *extra1, T *extra2) {
    size_t n = 0;
    if (extra0 && n < 16u) keep[n++] = extra0;
    if (extra1 && n < 16u) keep[n++] = extra1;
    if (extra2 && n < 16u) keep[n++] = extra2;
    for (Mm0CompiledSession *s = g_mmk_sessions; s; s = s->next_sess) {
        if (!s->has_thy) continue;
        if (s->st && n < 16u) keep[n++] = s->st;
        if (s->tt && n < 16u) keep[n++] = s->tt;
        if (s->kt && n < 16u) keep[n++] = s->kt;
    }
    for (Mm0CompiledThy *ct = g_mmk_theories; ct; ct = ct->next_thy) {
        if (!ct->warm) continue;
        if (ct->st && n < 16u) keep[n++] = ct->st;
        if (ct->tt && n < 16u) keep[n++] = ct->tt;
        if (ct->kt && n < 16u) keep[n++] = ct->kt;
    }
    return n;
}

static void mmk_retain_active_tables_locked(T *extra0, T *extra1, T *extra2) {
    T *keep[16];
    size_t n = mmk_collect_active_tables_locked(keep, extra0, extra1, extra2);
    if (n == 0u) rc_table_reset();
    else rc_table_retain_only(keep, n);
}

static void mmk_evict_one_warm_thy_locked(Mm0CompiledThy *protect) {
    Mm0CompiledThy *victim = NULL;
    for (Mm0CompiledThy *ct = g_mmk_theories; ct; ct = ct->next_thy) {
        if (!ct->warm || ct == protect) continue;
        if (!victim || ct->lru_tick < victim->lru_tick)
            victim = ct;
    }
    if (!victim) return;
    victim->warm = false;
    victim->st = victim->tt = victim->kt = NULL;
    victim->synced_sorts = victim->synced_terms = victim->synced_thms = 0;
    mmk_retain_active_tables_locked(NULL, NULL, NULL);
}

static void mmk_ensure_table_headroom_locked(size_t need_tables) {
    for (;;) {
        T *keep[16];
        size_t n = mmk_collect_active_tables_locked(keep, NULL, NULL, NULL);
        size_t nwarm = 0;
        for (Mm0CompiledThy *ct = g_mmk_theories; ct; ct = ct->next_thy)
            if (ct->warm) ++nwarm;
        if (n + need_tables <= 16u && nwarm <= MMK_MAX_WARM_THEORIES) break;
        if (nwarm == 0u) break;
        mmk_evict_one_warm_thy_locked(NULL);
    }
}

static void mmk_free_thm_costs(Mm0CompiledThy *ct) {
    for (size_t i = 0; i < ct->cap_thm_cost; ++i)
        free(ct->thm_costs[i].hyp_nonvar);
    free(ct->thm_costs);
    ct->thm_costs = NULL;
    ct->cap_thm_cost = 0;
    free(ct->term_body_nonvar);
    ct->term_body_nonvar = NULL;
    ct->cap_term_cost = 0;
}

static void mmk_theory_invalidate_cache(Mm0Theory *theory) {
    if (!theory || !theory->compiled) return;
    Mm0CompiledThy *ct = (Mm0CompiledThy *)theory->compiled;
    rc_kh_lock();
    ct->warm = false;
    ct->st = ct->tt = ct->kt = NULL;
    ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
    if (g_kh_clients)
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
    rc_kh_unlock();
    if (ct->diff_oracle_th) {
        mm0_theory_free(ct->diff_oracle_th);
        ct->diff_oracle_th = NULL;
    }
}

void mm0_compiled_theory_free(Mm0Theory *theory) {
    if (!theory || !theory->compiled) return;
    Mm0CompiledThy *ct = (Mm0CompiledThy *)theory->compiled;
    theory->compiled = NULL;
    if (ct->diff_oracle_th) {
        Mm0Theory *oth = ct->diff_oracle_th;
        ct->diff_oracle_th = NULL;
        mm0_theory_free(oth);
    }
    rc_kh_lock();
    Mm0CompiledThy **pp = &g_mmk_theories;
    while (*pp && *pp != ct) pp = &(*pp)->next_thy;
    if (*pp == ct) *pp = ct->next_thy;
    ct->next_thy = NULL;
    ct->warm = false;
    ct->st = ct->tt = ct->kt = ct->ht = NULL;
    if (ct->registered) {
        rc_kh_unregister_client_locked(&ct->client);
        ct->registered = false;
    }
    if (g_kh_clients)
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
    rc_kh_unlock();
    mmk_free_thm_costs(ct);
    free(ct);
}

/* ── DepSet (arbitrary-width rc_bignat) helpers ───────────────────────── */

static T *mmk_deps_from_u64_words(const uint64_t *words, size_t nwords) {
    T *acc = RC_IMM(0);
    for (size_t i = nwords; i-- > 0;)
        acc = rc_bn_pack(acc, words[i], 64u);
    return acc;
}

static bool mmk_deps_has_bit(T *d, uint32_t p) {
    if (RC_IS_IMM(d)) return p < 62u && ((RC_IMM_VAL(d) >> p) & 1u) != 0u;
    size_t len = rc_ibytes_len(d);
    size_t byte = p >> 3;
    return byte < len && ((rc_ibytes(d)[byte] >> (p & 7u)) & 1u) != 0u;
}

/* Build a DepSet from a list of positions, clamping any position >= bound_limit
 * onto bit `bound_limit` so out-of-range positions are refused by MM0Kernel.module
 * without allocating huge bignats for malicious UINT32_MAX indices. */
static T *mmk_deps_from_positions(const uint32_t *pos, uint32_t npos, uint32_t bound_limit) {
    if (npos == 0u) return RC_IMM(0);
    uint32_t max_bit = 0;
    for (uint32_t i = 0; i < npos; ++i) {
        uint32_t b = pos[i] < bound_limit ? pos[i] : bound_limit;
        if (b > max_bit) max_bit = b;
    }
    if (max_bit < 62u) {
        uint64_t mask = 0;
        for (uint32_t i = 0; i < npos; ++i) {
            uint32_t b = pos[i] < bound_limit ? pos[i] : bound_limit;
            mask |= UINT64_C(1) << b;
        }
        return RC_IMM(mask);
    }
    size_t nwords = (size_t)(max_bit / 64u) + 1u;
    uint64_t small[16];
    uint64_t *words = nwords <= 16u ? small : (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!words) rc_kh_fail("out of memory building DepSet");
    if (words != small) mmk_scratch_track(words);
    if (nwords <= 16u) memset(small, 0, nwords * sizeof(uint64_t));
    for (uint32_t i = 0; i < npos; ++i) {
        uint32_t b = pos[i] < bound_limit ? pos[i] : bound_limit;
        words[b / 64u] |= UINT64_C(1) << (b % 64u);
    }
    T *res = mmk_deps_from_u64_words(words, nwords);
    if (words != small) mmk_scratch_free(words);
    return res;
}

/* Convert ordinal-indexed bitset words (Mm0Binder.deps / Mm0TermDecl.ret_deps)
 * into context-position-indexed DepSet using ord_to_pos[0..nbound-1]. */
static T *mmk_deps_from_ordinals(const uint64_t *ord_words, uint32_t nbound,
                                 const uint32_t *ord_to_pos, uint32_t nbinders) {
    if (nbound == 0u || !ord_words) return RC_IMM(0);
    if (nbinders <= 62u) {
        uint64_t mask = 0;
        for (uint32_t k = 0; k < nbound; ++k) {
            if ((ord_words[k / 64u] >> (k % 64u)) & 1u)
                mask |= UINT64_C(1) << ord_to_pos[k];
        }
        return RC_IMM(mask);
    }
    size_t nwords = (size_t)(nbinders / 64u) + 1u;
    uint64_t *words = (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!words) rc_kh_fail("out of memory converting ordinal DepSet");
    mmk_scratch_track(words);
    for (uint32_t k = 0; k < nbound; ++k) {
        if ((ord_words[k / 64u] >> (k % 64u)) & 1u) {
            uint32_t p = ord_to_pos[k];
            words[p / 64u] |= UINT64_C(1) << (p % 64u);
        }
    }
    T *res = mmk_deps_from_u64_words(words, nwords);
    mmk_scratch_free(words);
    return res;
}

/* ── Iterative Mm0Expr -> interned Expr conversion + distinct non-var count */

typedef struct { const Mm0Expr *key; T *val; } Mm0ExprMemo;
typedef struct { const Mm0Expr *e; uint32_t next; } Mm0ExprFrame;

static T *mmk_expr_from_theory_expr(const Mm0Expr *root, uint32_t *nonvar_count_out) {
    if (!root) rc_kh_fail("missing theory expression");
    if (root->var) {
        if (nonvar_count_out) *nonvar_count_out = 0u;
        T *a[1] = {mmk_nat(root->head)};
        return rc_construct(C_e_var, a);
    }
    size_t cap = 64u, count = 0u, sp = 0u, cap_sp = 64u;
    Mm0ExprMemo *memo = (Mm0ExprMemo *)calloc(cap, sizeof *memo);
    Mm0ExprFrame *stk = (Mm0ExprFrame *)malloc(cap_sp * sizeof *stk);
    if (!memo || !stk) {
        free(memo); free(stk);
        rc_kh_fail("out of memory converting theory expression");
    }
    int memo_slot = mmk_scratch_track(memo);
    int stk_slot = mmk_scratch_track(stk);
    uint32_t nonvars = 0u;
    stk[sp++] = (Mm0ExprFrame){root, 0u};
    T *result = NULL;
    while (sp) {
        const Mm0Expr *e = stk[sp - 1u].e;
        if (e->var) {
            T *a[1] = {mmk_nat(e->head)};
            result = rc_construct(C_e_var, a);
            --sp;
            continue;
        }
        size_t mask = cap - 1u;
        size_t idx = ((uintptr_t)e >> 3) & mask;
        while (memo[idx].key && memo[idx].key != e) idx = (idx + 1u) & mask;
        if (memo[idx].key) {
            result = memo[idx].val;
            --sp;
            continue;
        }
        uint32_t nxt = stk[sp - 1u].next;
        if (nxt < e->nargs) {
            stk[sp - 1u].next = nxt + 1u;
            const Mm0Expr *ch = e->args[nxt];
            if (!ch->var) {
                size_t ci = ((uintptr_t)ch >> 3) & mask;
                while (memo[ci].key && memo[ci].key != ch) ci = (ci + 1u) & mask;
                if (!memo[ci].key) {
                    if (sp == cap_sp) {
                        size_t ncap = cap_sp * 2u;
                        Mm0ExprFrame *ns = (Mm0ExprFrame *)realloc(stk, ncap * sizeof *ns);
                        if (!ns) { mmk_scratch_free(memo); mmk_scratch_free(stk); rc_kh_fail("out of memory converting expression"); }
                        mmk_scratch_set(stk_slot, ns);
                        stk = ns; cap_sp = ncap;
                    }
                    stk[sp++] = (Mm0ExprFrame){ch, 0u};
                }
            }
            continue;
        }
        T *alist = rc_construct(C_es_nil, NULL);
        for (uint32_t i = e->nargs; i-- > 0;) {
            const Mm0Expr *ch = e->args[i];
            T *cv;
            if (ch->var) {
                T *va[1] = {mmk_nat(ch->head)};
                cv = rc_construct(C_e_var, va);
            } else {
                size_t ci = ((uintptr_t)ch >> 3) & mask;
                while (memo[ci].key && memo[ci].key != ch) ci = (ci + 1u) & mask;
                cv = memo[ci].val;
            }
            T *ca[2] = {cv, alist};
            alist = rc_construct(C_es_cons, ca);
        }
        T *aa[2] = {mmk_nat(e->head), alist};
        T *val = rc_construct(C_e_app, aa);
        ++nonvars;
        if ((count + 1u) * 2u > cap) {
            size_t ncap = cap * 2u;
            Mm0ExprMemo *nm = (Mm0ExprMemo *)calloc(ncap, sizeof *nm);
            if (!nm) { mmk_scratch_free(memo); mmk_scratch_free(stk); rc_kh_fail("out of memory converting expression"); }
            for (size_t i = 0; i < cap; ++i) {
                if (!memo[i].key) continue;
                size_t j = ((uintptr_t)memo[i].key >> 3) & (ncap - 1u);
                while (nm[j].key) j = (j + 1u) & (ncap - 1u);
                nm[j] = memo[i];
            }
            mmk_scratch_set(memo_slot, nm);
            free(memo); memo = nm; cap = ncap; mask = cap - 1u;
        }
        idx = ((uintptr_t)e >> 3) & mask;
        while (memo[idx].key) idx = (idx + 1u) & mask;
        memo[idx] = (Mm0ExprMemo){e, val};
        ++count;
        result = val;
        --sp;
    }
    mmk_scratch_free(memo);
    mmk_scratch_free(stk);
    if (nonvar_count_out) *nonvar_count_out = nonvars;
    return result;
}

static T *mmk_binders_from_theory(const Mm0Binder *args, uint32_t nargs, uint32_t nbound,
                                  uint32_t *ord_to_pos_out) {
    uint32_t small[64];
    uint32_t *o2p = ord_to_pos_out;
    bool owned_o2p = false;
    if (!o2p && nbound > 0u) {
        o2p = nbound <= 64u ? small : (uint32_t *)malloc((size_t)nbound * sizeof(uint32_t));
        if (!o2p) rc_kh_fail("out of memory converting binders");
        owned_o2p = (o2p != small);
        if (owned_o2p) mmk_scratch_track(o2p);
    }
    for (uint32_t i = 0; i < nargs; ++i) {
        if (args[i].bound && args[i].ordinal < nbound)
            o2p[args[i].ordinal] = i;
    }
    T *list = rc_construct(C_sbs_nil, NULL);
    for (uint32_t i = nargs; i-- > 0;) {
        T *b;
        if (args[i].bound) {
            T *ba[1] = {mmk_nat(args[i].sort)};
            b = rc_construct(C_sb_bound, ba);
        } else {
            T *dv = mmk_deps_from_ordinals(args[i].deps, nbound, o2p, nargs);
            T *ba[2] = {mmk_nat(args[i].sort), dv};
            b = rc_construct(C_sb_reg, ba);
        }
        T *ca[2] = {b, list};
        list = rc_construct(C_sbs_cons, ca);
    }
    if (owned_o2p) mmk_scratch_free(o2p);
    return list;
}

static bool mmk_ensure_term_cost(Mm0CompiledThy *ct, size_t idx) {
    if (idx < ct->cap_term_cost) return true;
    size_t ncap = ct->cap_term_cost ? ct->cap_term_cost * 2u : 32u;
    while (ncap <= idx) ncap *= 2u;
    uint32_t *nv = (uint32_t *)realloc(ct->term_body_nonvar, ncap * sizeof *nv);
    if (!nv) return false;
    memset(nv + ct->cap_term_cost, 0, (ncap - ct->cap_term_cost) * sizeof *nv);
    ct->term_body_nonvar = nv;
    ct->cap_term_cost = ncap;
    return true;
}

static bool mmk_ensure_thm_cost(Mm0CompiledThy *ct, size_t idx) {
    if (idx < ct->cap_thm_cost) return true;
    size_t ncap = ct->cap_thm_cost ? ct->cap_thm_cost * 2u : 32u;
    while (ncap <= idx) ncap *= 2u;
    Mm0ThmCost *nv = (Mm0ThmCost *)realloc(ct->thm_costs, ncap * sizeof *nv);
    if (!nv) return false;
    memset(nv + ct->cap_thm_cost, 0, (ncap - ct->cap_thm_cost) * sizeof *nv);
    ct->thm_costs = nv;
    ct->cap_thm_cost = ncap;
    return true;
}

/* Synchronize theory->compiled (warm Thy over st/tt/kt/ht) with Mm0Theory.
 * Caller holds rc_kh_lock and has armed rc_kh_jmp. */
static Mm0CompiledThy *mmk_thy_sync_locked(Mm0Theory *theory) {
    RcKhConfig cfg = {.relation_hook = NULL, .use_tables = true};
    rc_kh_init_locked(&cfg);
    Mm0CompiledThy *ct = (Mm0CompiledThy *)theory->compiled;
    if (!ct) {
        ct = (Mm0CompiledThy *)calloc(1, sizeof *ct);
        if (!ct) rc_kh_fail("out of memory allocating compiled theory");
        ct->theory = theory;
        ct->next_thy = g_mmk_theories;
        g_mmk_theories = ct;
        theory->compiled = ct;
    }
    if (!ct->registered) {
        ct->client.mark_roots = mmk_thy_mark_roots;
        ct->client.state = ct;
        rc_kh_register_client_locked(&ct->client);
        ct->registered = true;
    }
    if (!ct->warm || ct->synced_sorts > theory->nsorts ||
        ct->synced_terms > theory->nterms || ct->synced_thms > theory->nthms) {
        if (ct->warm) {
            ct->warm = false;
            ct->st = ct->tt = ct->kt = NULL;
            mmk_retain_active_tables_locked(NULL, NULL, NULL);
        }
        mmk_ensure_table_headroom_locked(3u);
        T *empty = rc_call(C_thy_empty, NULL);
        if (!empty) rc_kh_fail("out of memory initializing Thy");
        ct->st = RC_KID_symbolic(empty, 0);
        ct->tt = RC_KID_symbolic(empty, 1);
        ct->kt = RC_KID_symbolic(empty, 2);
        ct->ht = RC_KID_symbolic(empty, 3);
        ct->synced_sorts = 0;
        ct->synced_terms = 0;
        ct->synced_thms = 0;
        ct->warm = true;
    }
    while (ct->synced_sorts < theory->nsorts) {
        T *thy = rc_mk4(C_thy, ct->st, ct->tt, ct->kt, ct->ht);
        T *a[2] = {thy, mmk_sort_mods(theory->sorts[ct->synced_sorts].mods)};
        T *r = rc_call(C_sem_admit_sort, a);
        if (!r || RC_TAG_symbolic(r) != C_tres_ok) rc_kh_fail("sort sync failed");
        T *nt = RC_KID_symbolic(r, 0);
        ct->st = RC_KID_symbolic(nt, 0);
        ++ct->synced_sorts;
    }
    while (ct->synced_terms < theory->nterms) {
        size_t i = ct->synced_terms;
        const Mm0TermDecl *t = &theory->terms[i];
        uint32_t small[64];
        uint32_t *o2p = t->nbound <= 64u ? small : (uint32_t *)malloc((size_t)t->nbound * sizeof(uint32_t));
        if (t->nbound > 64u && !o2p) rc_kh_fail("out of memory syncing term");
        if (t->nbound > 64u) mmk_scratch_track(o2p);
        T *args = mmk_binders_from_theory(t->args, t->nargs, t->nbound, o2p);
        T *rdeps = mmk_deps_from_ordinals(t->ret_deps, t->nbound, o2p, t->nargs);
        if (t->nbound > 64u) mmk_scratch_free(o2p);
        T *body;
        uint32_t bcost = 0u;
        if ((t->flags & MM0_DECL_DEF) && t->body) {
            T *dums = rc_construct(C_nl_nil, NULL);
            for (uint32_t k = t->ndummies; k-- > 0;) {
                T *da[2] = {mmk_nat(t->dummy_sorts[k]), dums};
                dums = rc_construct(C_nl_cons, da);
            }
            T *bexpr = mmk_expr_from_theory_expr(t->body, &bcost);
            T *ba[2] = {dums, bexpr};
            body = rc_construct(C_db_some, ba);
        } else {
            body = rc_construct(C_db_none, NULL);
        }
        if (!mmk_ensure_term_cost(ct, i)) rc_kh_fail("out of memory syncing term cost");
        ct->term_body_nonvar[i] = bcost;
        T *ta[5] = {args, mmk_nat(t->ret_sort), rdeps, body, mmk_bool((t->flags & MM0_DECL_LOCAL) != 0)};
        T *te = rc_construct(C_te_sem, ta);
        T *ca[1] = {te};
        T *cell = rc_construct(C_c_term, ca);
        ct->tt = rc_table_put(ct->tt, cell);
        ++ct->synced_terms;
    }
    while (ct->synced_thms < theory->nthms) {
        size_t i = ct->synced_thms;
        const Mm0ThmDecl *k = &theory->thms[i];
        T *args = mmk_binders_from_theory(k->args, k->nargs, k->nbound, NULL);
        if (!mmk_ensure_thm_cost(ct, i)) rc_kh_fail("out of memory syncing thm cost");
        free(ct->thm_costs[i].hyp_nonvar);
        ct->thm_costs[i].hyp_nonvar = NULL;
        ct->thm_costs[i].nhyps = k->nhyps;
        if (k->nhyps) {
            ct->thm_costs[i].hyp_nonvar = (uint32_t *)calloc(k->nhyps, sizeof(uint32_t));
            if (!ct->thm_costs[i].hyp_nonvar) rc_kh_fail("out of memory syncing thm hyp costs");
        }
        T *hyps = rc_construct(C_es_nil, NULL);
        for (uint32_t h = k->nhyps; h-- > 0;) {
            uint32_t hc = 0u;
            T *he = mmk_expr_from_theory_expr(k->hyps[h], &hc);
            ct->thm_costs[i].hyp_nonvar[h] = hc;
            T *ha[2] = {he, hyps};
            hyps = rc_construct(C_es_cons, ha);
        }
        uint32_t cc = 0u;
        T *concl = mmk_expr_from_theory_expr(k->concl, &cc);
        ct->thm_costs[i].concl_nonvar = cc;
        bool is_ax = (k->flags & MM0_DECL_AXIOM) != 0;
        T *auth = RC_NUL_symbolic(is_ax ? C_ka_axiom : C_ka_thm);
        T *deps;
        if (is_ax) {
            T *sa[1] = {mmk_nat(i)};
            T *ax = rc_call(C_ns_single, sa);
            T *da[2] = {ax, RC_NUL_symbolic(C_ns_nil)};
            deps = rc_construct(C_deps, da);
        } else {
            deps = RC_NUL_symbolic(C_ns_nil);
        }
        T *ka[6] = {args, hyps, concl, auth, deps, mmk_bool((k->flags & MM0_DECL_LOCAL) != 0)};
        T *ke = rc_construct(C_ke_sem, ka);
        T *ca[1] = {ke};
        T *cell = rc_construct(C_c_thm, ca);
        ct->kt = rc_table_put(ct->kt, cell);
        ++ct->synced_thms;
    }
    ct->lru_tick = ++g_mmk_lru_tick;
    return ct;
}

/* ── kernel.mm0 checked: shadow theory cloning ────────────────────────── */

typedef struct { const Mm0Expr *src; Mm0Expr *dst; } Mm0CloneSlot;

static Mm0Expr *mmk_clone_expr(Mm0Arena *arena, const Mm0Expr *root) {
    if (!root) return NULL;
    if (root->var) return mm0_expr_var(arena, root->head);
    size_t cap = 64u, count = 0u, sp = 0u, cap_sp = 64u;
    Mm0CloneSlot *memo = (Mm0CloneSlot *)calloc(cap, sizeof *memo);
    Mm0ExprFrame *stk = (Mm0ExprFrame *)malloc(cap_sp * sizeof *stk);
    if (!memo || !stk) { free(memo); free(stk); return NULL; }
    stk[sp++] = (Mm0ExprFrame){root, 0u};
    Mm0Expr *res = NULL;
    bool ok = true;
    while (ok && sp) {
        const Mm0Expr *e = stk[sp - 1u].e;
        if (e->var) {
            res = mm0_expr_var(arena, e->head);
            if (!res) ok = false;
            --sp;
            continue;
        }
        size_t mask = cap - 1u;
        size_t idx = ((uintptr_t)e >> 3) & mask;
        while (memo[idx].src && memo[idx].src != e) idx = (idx + 1u) & mask;
        if (memo[idx].src) { res = memo[idx].dst; --sp; continue; }
        uint32_t nxt = stk[sp - 1u].next;
        if (nxt < e->nargs) {
            stk[sp - 1u].next = nxt + 1u;
            const Mm0Expr *ch = e->args[nxt];
            if (!ch->var) {
                size_t ci = ((uintptr_t)ch >> 3) & mask;
                while (memo[ci].src && memo[ci].src != ch) ci = (ci + 1u) & mask;
                if (!memo[ci].src) {
                    if (sp == cap_sp) {
                        size_t ncap = cap_sp * 2u;
                        Mm0ExprFrame *ns = (Mm0ExprFrame *)realloc(stk, ncap * sizeof *ns);
                        if (!ns) { ok = false; break; }
                        stk = ns; cap_sp = ncap;
                    }
                    stk[sp++] = (Mm0ExprFrame){ch, 0u};
                }
            }
            continue;
        }
        Mm0Expr *ne = mm0_expr_app(arena, e->head, e->nargs);
        if (!ne) { ok = false; break; }
        for (uint32_t i = 0; i < e->nargs; ++i) {
            const Mm0Expr *ch = e->args[i];
            if (ch->var) {
                ne->args[i] = mm0_expr_var(arena, ch->head);
                if (!ne->args[i]) { ok = false; break; }
            } else {
                size_t ci = ((uintptr_t)ch >> 3) & mask;
                while (memo[ci].src && memo[ci].src != ch) ci = (ci + 1u) & mask;
                ne->args[i] = memo[ci].dst;
            }
        }
        if (!ok) break;
        if ((count + 1u) * 2u > cap) {
            size_t ncap = cap * 2u;
            Mm0CloneSlot *nm = (Mm0CloneSlot *)calloc(ncap, sizeof *nm);
            if (!nm) { ok = false; break; }
            for (size_t i = 0; i < cap; ++i) {
                if (!memo[i].src) continue;
                size_t j = ((uintptr_t)memo[i].src >> 3) & (ncap - 1u);
                while (nm[j].src) j = (j + 1u) & (ncap - 1u);
                nm[j] = memo[i];
            }
            free(memo); memo = nm; cap = ncap; mask = cap - 1u;
        }
        idx = ((uintptr_t)e >> 3) & mask;
        while (memo[idx].src) idx = (idx + 1u) & mask;
        memo[idx] = (Mm0CloneSlot){e, ne};
        ++count;
        res = ne;
        --sp;
    }
    free(memo);
    free(stk);
    return ok ? res : NULL;
}

static bool mmk_clone_binders(Mm0Arena *arena, const Mm0Binder *src, uint32_t nargs,
                              uint32_t depw, Mm0Binder **dst_out) {
    if (!nargs) { *dst_out = NULL; return true; }
    Mm0Binder *b = (Mm0Binder *)mm0_arena_alloc(arena, (size_t)nargs * sizeof *b);
    if (!b) return false;
    for (uint32_t i = 0; i < nargs; ++i) {
        uint64_t *deps = (uint64_t *)mm0_arena_alloc(arena, (size_t)depw * sizeof *deps);
        if (!deps) return false;
        memcpy(deps, src[i].deps, (size_t)depw * sizeof *deps);
        b[i] = (Mm0Binder){src[i].sort, src[i].bound, src[i].ordinal, deps};
    }
    *dst_out = b;
    return true;
}

static Mm0Theory *mmk_clone_theory(const Mm0Theory *src) {
    Mm0Theory *dst = mm0_theory_new();
    if (!dst) return NULL;
    for (size_t k = 0; k < src->norder; ++k) {
        Mm0DeclRef ref = src->order[k];
        if (ref.kind == MM0_KIND_SORT) {
            const Mm0SortDecl *s = &src->sorts[ref.index];
            const char *nm = s->name ? mm0_arena_strndup(&dst->arena, s->name, strlen(s->name)) : NULL;
            if ((s->name && !nm) || !mm0_theory_push_sort(dst, nm, s->mods)) {
                mm0_theory_free(dst); return NULL;
            }
        } else if (ref.kind == MM0_KIND_TERM) {
            const Mm0TermDecl *s = &src->terms[ref.index];
            Mm0TermDecl t = {.nargs = s->nargs, .nbound = s->nbound, .depw = s->depw,
                             .ret_sort = s->ret_sort, .flags = s->flags, .ndummies = s->ndummies};
            if (s->name && !(t.name = mm0_arena_strndup(&dst->arena, s->name, strlen(s->name)))) {
                mm0_theory_free(dst); return NULL;
            }
            if (!mmk_clone_binders(&dst->arena, s->args, s->nargs, s->depw, &t.args)) {
                mm0_theory_free(dst); return NULL;
            }
            t.ret_deps = (uint64_t *)mm0_arena_alloc(&dst->arena, (size_t)s->depw * sizeof *t.ret_deps);
            if (!t.ret_deps) { mm0_theory_free(dst); return NULL; }
            memcpy(t.ret_deps, s->ret_deps, (size_t)s->depw * sizeof *t.ret_deps);
            if (s->ndummies) {
                t.dummy_sorts = (uint32_t *)mm0_arena_alloc(&dst->arena, (size_t)s->ndummies * sizeof *t.dummy_sorts);
                if (!t.dummy_sorts) { mm0_theory_free(dst); return NULL; }
                memcpy(t.dummy_sorts, s->dummy_sorts, (size_t)s->ndummies * sizeof *t.dummy_sorts);
            }
            if (s->body && !(t.body = mmk_clone_expr(&dst->arena, s->body))) {
                mm0_theory_free(dst); return NULL;
            }
            if (!mm0_theory_push_term(dst, &t)) { mm0_theory_free(dst); return NULL; }
        } else {
            const Mm0ThmDecl *s = &src->thms[ref.index];
            Mm0ThmDecl t = {.nargs = s->nargs, .nbound = s->nbound, .depw = s->depw,
                            .nhyps = s->nhyps, .flags = s->flags};
            if (s->name && !(t.name = mm0_arena_strndup(&dst->arena, s->name, strlen(s->name)))) {
                mm0_theory_free(dst); return NULL;
            }
            if (!mmk_clone_binders(&dst->arena, s->args, s->nargs, s->depw, &t.args)) {
                mm0_theory_free(dst); return NULL;
            }
            if (s->nhyps) {
                t.hyps = (Mm0Expr **)mm0_arena_alloc(&dst->arena, (size_t)s->nhyps * sizeof *t.hyps);
                if (!t.hyps) { mm0_theory_free(dst); return NULL; }
                for (uint32_t h = 0; h < s->nhyps; ++h) {
                    if (!(t.hyps[h] = mmk_clone_expr(&dst->arena, s->hyps[h]))) {
                        mm0_theory_free(dst); return NULL;
                    }
                }
            }
            if (!(t.concl = mmk_clone_expr(&dst->arena, s->concl))) {
                mm0_theory_free(dst); return NULL;
            }
            if (!mm0_theory_push_thm(dst, &t)) { mm0_theory_free(dst); return NULL; }
        }
    }
    return dst;
}

static Mm0Theory *mmk_diff_oracle_theory(Mm0Theory *theory) {
    if (!theory) return NULL;
    Mm0CompiledThy *ct = (Mm0CompiledThy *)theory->compiled;
    if (!ct) {
        ct = (Mm0CompiledThy *)calloc(1, sizeof *ct);
        if (!ct) return NULL;
        ct->theory = theory;
        rc_kh_lock();
        ct->next_thy = g_mmk_theories;
        g_mmk_theories = ct;
        rc_kh_unlock();
        theory->compiled = ct;
    }
    if (ct->diff_oracle_th &&
        ct->diff_oracle_th->nsorts == theory->nsorts &&
        ct->diff_oracle_th->nterms == theory->nterms &&
        ct->diff_oracle_th->nthms == theory->nthms)
        return ct->diff_oracle_th;
    if (ct->diff_oracle_th) {
        mm0_theory_free(ct->diff_oracle_th);
        ct->diff_oracle_th = NULL;
    }
    ct->diff_oracle_th = mmk_clone_theory(theory);
    return ct->diff_oracle_th;
}

/* ── Compiled Mm0Node & Mm0Decl structures ────────────────────────────── */

struct Mm0Node {
    const Mm0Decl *owner;
    T *expr_val;         /* interned MM0Kernel.module Expr */
    T *vars_val;         /* arbitrary-width DepSet (rc_bignat) */
    uint32_t sort;
    uint8_t var, bound;
    uint32_t head, nargs;
    Mm0Node *oracle_node; /* shadow node under kernel.mm0 checked */
    Mm0Node *args[];
};

typedef struct {
    Mm0Node *left, *right;
    uint32_t sort;
    Mm0Conv oracle_conv;
} Mm0SemConvRec;

typedef struct {
    Mm0Node *node;
    T *deps_val;
} Mm0SemRowRec;

typedef struct {
    uint32_t sort;
    uint8_t bound, dummy;
    T *deps_val;         /* DepSet over context positions */
    const char *name;
} Mm0SemBinderRec;

struct Mm0Decl {
    Mm0Theory *theory;
    uint64_t serial;
    Mm0Error error;
    Mm0Steps steps;
    Mm0Arena arena;
    RcKhClient client;
    bool registered;
    Mm0SemBinderRec *binders;
    size_t nbinders, cap_binders;
    uint32_t nordinary;
    bool frozen;
    T *bound_mask_val;   /* DepSet of all bound binder positions */
    T *ctx_val;          /* SemBinderList of all nbinders */
    T *ord_ctx_val;      /* SemBinderList of first nordinary binders */
    T *dummies_val;      /* NatList of dummy sorts */
    Mm0Node **vars_cache;
    Mm0Node **table;     /* open-addressing hash table keyed by expr_val */
    size_t table_cap, table_count;
    Mm0Node **hyps;
    size_t nhyps, cap_hyps;
    T *hyps_val;         /* ExprList of hyps in order */
    Mm0Node *concl;
    Mm0SemRowRec *rows;
    size_t nrows, cap_rows;
    Mm0SemConvRec *convs;
    size_t nconvs, cap_convs;
    /* kernel.mm0 checked: shadow builder (NULL outside diff mode) */
    Mm0Decl *oracle_decl;
    uint64_t oracle_serial;
    bool diff_desynced;
};

static atomic_uint_fast64_t g_mmk_decl_serial = 1;

static size_t mmk_decl_mark_roots(void *state, void (*mark)(T *v)) {
    Mm0Decl *d = (Mm0Decl *)state;
    if (!d) return 0u;
    size_t n = 0u;
    if (d->bound_mask_val && RC_IS_INODE(d->bound_mask_val)) { if (mark) mark(d->bound_mask_val); ++n; }
    if (d->ctx_val && RC_IS_INODE(d->ctx_val)) { if (mark) mark(d->ctx_val); ++n; }
    if (d->ord_ctx_val && RC_IS_INODE(d->ord_ctx_val)) { if (mark) mark(d->ord_ctx_val); ++n; }
    if (d->dummies_val && RC_IS_INODE(d->dummies_val)) { if (mark) mark(d->dummies_val); ++n; }
    if (d->hyps_val && RC_IS_INODE(d->hyps_val)) { if (mark) mark(d->hyps_val); ++n; }
    for (size_t i = 0; i < d->nbinders; ++i) {
        if (d->binders[i].deps_val && RC_IS_INODE(d->binders[i].deps_val)) {
            if (mark) mark(d->binders[i].deps_val);
            ++n;
        }
    }
    for (size_t i = 0; i < d->table_cap; ++i) {
        Mm0Node *nd = d->table[i];
        if (!nd) continue;
        if (nd->expr_val && RC_IS_INODE(nd->expr_val)) { if (mark) mark(nd->expr_val); ++n; }
        if (nd->vars_val && RC_IS_INODE(nd->vars_val)) { if (mark) mark(nd->vars_val); ++n; }
    }
    for (size_t i = 0; i < d->nrows; ++i) {
        if (d->rows[i].deps_val && RC_IS_INODE(d->rows[i].deps_val)) {
            if (mark) mark(d->rows[i].deps_val);
            ++n;
        }
    }
    return n;
}

static bool mmk_decl_fail(Mm0Decl *d, Mm0Status status, const char *reason) {
    mm0_error_set(&d->error, status, reason);
    return false;
}

static bool mmk_decl_step(Mm0Decl *d) {
    Mm0Status st = mm0_step(&d->steps);
    if (st == MM0_OK) return true;
    return mmk_decl_fail(d, st, st == MM0_LIMIT ? "step budget exhausted" : "interrupted");
}

static bool mmk_decl_steps(Mm0Decl *d, uint64_t n) {
    for (uint64_t i = 0; i < n; ++i)
        if (!mmk_decl_step(d)) return false;
    return true;
}

static bool mmk_decl_owned(Mm0Decl *d, const Mm0Node *e) {
    if (!e) return mmk_decl_fail(d, MM0_MALFORMED, "missing expression");
    if (e->owner != d) return mmk_decl_fail(d, MM0_FOREIGN, "an expression of another builder");
    return true;
}

static const Mm0SemConvRec *mmk_decl_issued(Mm0Decl *d, const Mm0Conv *c) {
    if (!c) { mmk_decl_fail(d, MM0_MALFORMED, "missing conversion"); return NULL; }
    if (c->issuer != d->serial || c->index >= d->nconvs) {
        mmk_decl_fail(d, MM0_FOREIGN, "a conversion this builder did not issue");
        return NULL;
    }
    return &d->convs[c->index];
}

static void mmk_sem_budget_arm(Mm0Steps *steps) {
    if (!steps || !steps->poll) {
        rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
        return;
    }
    g_mmk_poll_fn = steps->poll;
    g_mmk_poll_ctx = steps->poll_context;
    /* Interrupt-only generic rc budget: polls every 1024 raw rules inside any
     * single long kernel evaluation while Mm0Steps keeps exact 4096-step cadence. */
    rc_kh_budget_setup(NULL, 0, 0, NULL, mmk_interrupt_hook);
}

static void mmk_sem_budget_disarm(void) {
    rc_kh_budget_setup(NULL, 0, 0, NULL, NULL);
    g_mmk_poll_fn = NULL;
    g_mmk_poll_ctx = NULL;
}

static void mmk_decl_catch_jmp(Mm0Decl *d) {
    mmk_scratch_free_all_locked();
    const char *msg = rc_kh_fail_msg();
    if (msg && strstr(msg, "exhausted"))
        mm0_error_set(&d->error, MM0_LIMIT, "step budget exhausted");
    else if (msg && strstr(msg, "interrupted"))
        mm0_error_set(&d->error, MM0_INTERRUPTED, "interrupted");
    else if (msg && (strstr(msg, "memory") || strstr(msg, "allocation")))
        mm0_error_set(&d->error, MM0_NOMEM, msg);
    else
        mm0_error_set(&d->error, MM0_MALFORMED, msg ? msg : "compiled kernel failure");
}

static bool mmk_node_table_grow(Mm0Decl *d) {
    size_t cap = d->table_cap ? d->table_cap * 2u : 256u;
    if (cap < d->table_cap || cap > SIZE_MAX / sizeof(Mm0Node *))
        return mmk_decl_fail(d, MM0_NOMEM, "expression table");
    Mm0Node **t = (Mm0Node **)calloc(cap, sizeof *t);
    if (!t) return mmk_decl_fail(d, MM0_NOMEM, "expression table");
    for (size_t i = 0; i < d->table_cap; ++i) {
        Mm0Node *n = d->table[i];
        if (!n) continue;
        size_t j = ((uintptr_t)n->expr_val >> 4) & (cap - 1u);
        while (t[j]) j = (j + 1u) & (cap - 1u);
        t[j] = n;
    }
    free(d->table);
    d->table = t;
    d->table_cap = cap;
    return true;
}

static Mm0Node *mmk_node_lookup(const Mm0Decl *d, T *expr_val) {
    if (!d->table_cap) return NULL;
    size_t mask = d->table_cap - 1u;
    size_t i = ((uintptr_t)expr_val >> 4) & mask;
    for (Mm0Node *n; (n = d->table[i]); i = (i + 1u) & mask)
        if (n->expr_val == expr_val) return n;
    return NULL;
}

static Mm0Node *mmk_node_intern(Mm0Decl *d, T *expr_val, uint8_t var, uint32_t head,
                                Mm0Node *const *args, uint32_t nargs,
                                uint32_t sort, uint8_t bound, T *vars_val, bool charge_step) {
    if (charge_step && !mmk_decl_step(d)) return NULL;
    if ((d->table_count + 1u) * 2u > d->table_cap && !mmk_node_table_grow(d)) return NULL;
    size_t mask = d->table_cap - 1u;
    size_t i = ((uintptr_t)expr_val >> 4) & mask;
    for (Mm0Node *n; (n = d->table[i]); i = (i + 1u) & mask)
        if (n->expr_val == expr_val) return n;
    Mm0Node *n = (Mm0Node *)mm0_arena_alloc(&d->arena, sizeof *n + (size_t)nargs * sizeof *args);
    if (!n) { mmk_decl_fail(d, MM0_NOMEM, "expression allocation"); return NULL; }
    *n = (Mm0Node){d, expr_val, vars_val, sort, var, bound, head, nargs, NULL};
    if (nargs) memcpy(n->args, args, (size_t)nargs * sizeof *args);
    d->table[i] = n;
    ++d->table_count;
    return n;
}

/* Iteratively materialize a compiled MM0Kernel.module Expr into d->node_table.
 * Caller holds rc_kh_lock and has armed rc_kh_jmp. */
typedef struct { T *e; uint32_t next; } Mm0TExprFrame;

static Mm0Node *mmk_materialize_expr_locked(Mm0Decl *d, T *root) {
    Mm0Node *found = mmk_node_lookup(d, root);
    if (found) return found;
    size_t sp = 0u, cap_sp = 64u;
    Mm0TExprFrame *stk = (Mm0TExprFrame *)malloc(cap_sp * sizeof *stk);
    if (!stk) { mmk_decl_fail(d, MM0_NOMEM, "expression allocation"); return NULL; }
    int stk_slot = mmk_scratch_track(stk);
    stk[sp++] = (Mm0TExprFrame){root, 0u};
    Mm0Node *res = NULL;
    while (sp) {
        T *e = stk[sp - 1u].e;
        Mm0Node *hit = mmk_node_lookup(d, e);
        if (hit) { res = hit; --sp; continue; }
        T *ek[2];
        int tag = rc_view(S_Expr, e, ek);
        if (tag == C_e_var) {
            uint32_t idx = (uint32_t)RC_IMM_VAL(ek[0]);
            if (idx >= d->nbinders) { mmk_scratch_free(stk); mmk_decl_fail(d, MM0_MALFORMED, "unknown variable"); return NULL; }
            if (d->vars_cache[idx]) { res = d->vars_cache[idx]; --sp; continue; }
            T *va[2] = {d->ctx_val, mmk_nat(idx)};
            T *tr = rc_call(C_sem_check_var, va);
            if (!tr || RC_TAG_intern(tr) != C_st_ok) {
                mmk_scratch_free(stk);
                mmk_set_err(&d->error, tr ? RC_KID_intern(tr, 0) : NULL, MM0_MALFORMED, "unknown variable", -1);
                return NULL;
            }
            uint32_t sort = (uint32_t)RC_IMM_VAL(RC_KID_intern(tr, 0));
            uint8_t bnd = (RC_TAG_symbolic(RC_KID_intern(tr, 1)) == C_bool_t) ? 1u : 0u;
            T *vars = RC_KID_intern(tr, 2);
            Mm0Node *vn = mmk_node_intern(d, e, 1u, idx, NULL, 0u, sort, bnd, vars, false);
            if (!vn) { mmk_scratch_free(stk); return NULL; }
            d->vars_cache[idx] = vn;
            res = vn;
            --sp;
            continue;
        }
        uint32_t tid = (uint32_t)RC_IMM_VAL(ek[0]);
        T *alist = ek[1];
        /* Walk to child `next`; push unmaterialized children. */
        uint32_t nxt = stk[sp - 1u].next;
        T *cur = alist;
        uint32_t pos = 0u;
        bool pushed = false;
        while (pos < nxt && RC_TAG_intern(cur) == C_es_cons) {
            cur = RC_KID_intern(cur, 1);
            ++pos;
        }
        while (RC_TAG_intern(cur) == C_es_cons) {
            T *ch = RC_KID_intern(cur, 0);
            cur = RC_KID_intern(cur, 1);
            ++nxt;
            if (!mmk_node_lookup(d, ch)) {
                stk[sp - 1u].next = nxt;
                if (sp == cap_sp) {
                    size_t ncap = cap_sp * 2u;
                    Mm0TExprFrame *ns = (Mm0TExprFrame *)realloc(stk, ncap * sizeof *ns);
                    if (!ns) { mmk_scratch_free(stk); mmk_decl_fail(d, MM0_NOMEM, "expression allocation"); return NULL; }
                    mmk_scratch_set(stk_slot, ns);
                    stk = ns; cap_sp = ncap;
                }
                stk[sp++] = (Mm0TExprFrame){ch, 0u};
                pushed = true;
                break;
            }
        }
        if (pushed) continue;
        /* All children materialized: build Mm0Node. */
        uint32_t nargs = 0u;
        for (T *p = alist; RC_TAG_intern(p) == C_es_cons; p = RC_KID_intern(p, 1)) ++nargs;
        Mm0Node *small[8];
        Mm0Node **ch_arr = nargs <= 8u ? small : (Mm0Node **)malloc((size_t)nargs * sizeof(Mm0Node *));
        if (nargs > 8u && !ch_arr) { mmk_scratch_free(stk); mmk_decl_fail(d, MM0_NOMEM, "expression allocation"); return NULL; }
        if (ch_arr != small) mmk_scratch_track(ch_arr);
        T *vars = RC_IMM(0);
        uint32_t k = 0u;
        for (T *p = alist; RC_TAG_intern(p) == C_es_cons; p = RC_KID_intern(p, 1)) {
            Mm0Node *cn = mmk_node_lookup(d, RC_KID_intern(p, 0));
            ch_arr[k++] = cn;
            vars = rc_bn_or(vars, cn->vars_val);
        }
        uint32_t ret_sort = tid < d->theory->nterms ? d->theory->terms[tid].ret_sort : 0u;
        Mm0Node *an = mmk_node_intern(d, e, 0u, tid, ch_arr, nargs, ret_sort, 0u, vars, false);
        if (ch_arr != small) mmk_scratch_free(ch_arr);
        if (!an) { mmk_scratch_free(stk); return NULL; }
        res = an;
        --sp;
    }
    mmk_scratch_free(stk);
    return res;
}

static bool mmk_decl_freeze_locked(Mm0Decl *d) {
    if (d->frozen) return true;
    if (d->error.status != MM0_OK) return false;
    d->frozen = true;
    T *ctx = rc_construct(C_sbs_nil, NULL);
    for (size_t i = d->nbinders; i-- > 0;) {
        T *b;
        if (d->binders[i].bound) {
            T *ba[1] = {mmk_nat(d->binders[i].sort)};
            b = rc_construct(C_sb_bound, ba);
        } else {
            T *ba[2] = {mmk_nat(d->binders[i].sort), d->binders[i].deps_val};
            b = rc_construct(C_sb_reg, ba);
        }
        T *ca[2] = {b, ctx};
        ctx = rc_construct(C_sbs_cons, ca);
    }
    d->ctx_val = ctx;
    T *ord = rc_construct(C_sbs_nil, NULL);
    for (size_t i = d->nordinary; i-- > 0;) {
        T *b;
        if (d->binders[i].bound) {
            T *ba[1] = {mmk_nat(d->binders[i].sort)};
            b = rc_construct(C_sb_bound, ba);
        } else {
            T *ba[2] = {mmk_nat(d->binders[i].sort), d->binders[i].deps_val};
            b = rc_construct(C_sb_reg, ba);
        }
        T *ca[2] = {b, ord};
        ord = rc_construct(C_sbs_cons, ca);
    }
    d->ord_ctx_val = ord;
    T *dums = rc_construct(C_nl_nil, NULL);
    for (size_t i = d->nbinders; i-- > d->nordinary;) {
        T *da[2] = {mmk_nat(d->binders[i].sort), dums};
        dums = rc_construct(C_nl_cons, da);
    }
    d->dummies_val = dums;
    d->vars_cache = (Mm0Node **)calloc(d->nbinders ? d->nbinders : 1u, sizeof *d->vars_cache);
    if (!d->vars_cache) return mmk_decl_fail(d, MM0_NOMEM, "expression allocation");
    return true;
}

static T *mmk_build_arginfos_locked(Mm0Node *const *args, uint32_t nargs) {
    T *list = RC_NUL_symbolic(C_sais_nil);
    for (uint32_t i = nargs; i-- > 0;) {
        Mm0Node *a = args[i];
        T *sai = rc_mk4(C_sai, a->expr_val, mmk_nat(a->sort), mmk_bool(a->bound != 0), a->vars_val);
        list = rc_mk2(C_sais_cons, sai, list);
    }
    return list;
}

static T *mmk_build_hyps_list_locked(Mm0Decl *d) {
    T *list = rc_construct(C_es_nil, NULL);
    for (size_t i = d->nhyps; i-- > 0;) {
        T *ca[2] = {d->hyps[i]->expr_val, list};
        list = rc_construct(C_es_cons, ca);
    }
    return list;
}

/* Copy a builder Mm0Node DAG into Mm0Theory->arena, charging 1 step per distinct node. */
typedef struct { const Mm0Node *key; Mm0Expr *val; } Mm0CopySlot;
typedef struct { Mm0Node *n; uint32_t next; } Mm0NodeFrame;

static Mm0Expr *mmk_copy_node_to_theory(Mm0Decl *d, Mm0Node *root,
                                        Mm0CopySlot **memo, size_t *cap, size_t *count) {
    Mm0Arena *arena = &d->theory->arena;
    Mm0NodeFrame *stk = NULL;
    size_t sp = 0u, cap_sp = 0u;
    Mm0Expr *result = NULL;
    if (!*cap) {
        *cap = 64u;
        *memo = (Mm0CopySlot *)calloc(*cap, sizeof **memo);
        if (!*memo) { mmk_decl_fail(d, MM0_NOMEM, "statement allocation"); return NULL; }
    }
    if (!MM0_RESERVE(stk, cap_sp, 1u)) { mmk_decl_fail(d, MM0_NOMEM, "statement allocation"); return NULL; }
    stk[sp++] = (Mm0NodeFrame){root, 0u};
    bool ok = true;
    while (ok && sp) {
        Mm0Node *n = stk[sp - 1u].n;
        size_t mask = *cap - 1u;
        size_t idx = ((uintptr_t)n >> 3) & mask;
        while ((*memo)[idx].key && (*memo)[idx].key != n) idx = (idx + 1u) & mask;
        if ((*memo)[idx].key) { result = (*memo)[idx].val; --sp; continue; }
        if (stk[sp - 1u].next == 0u && !mmk_decl_step(d)) { ok = false; break; }
        if (!n->var && stk[sp - 1u].next < n->nargs) {
            Mm0Node *ch = n->args[stk[sp - 1u].next++];
            if (!MM0_RESERVE(stk, cap_sp, sp + 1u)) { ok = false; break; }
            stk[sp++] = (Mm0NodeFrame){ch, 0u};
            continue;
        }
        Mm0Expr *e = n->var ? mm0_expr_var(arena, n->head) : mm0_expr_app(arena, n->head, n->nargs);
        if (!e) { ok = false; break; }
        for (uint32_t i = 0; i < n->nargs; ++i) {
            size_t ci = ((uintptr_t)n->args[i] >> 3) & mask;
            while ((*memo)[ci].key && (*memo)[ci].key != n->args[i]) ci = (ci + 1u) & mask;
            e->args[i] = (*memo)[ci].val;
        }
        if ((*count + 1u) * 2u > *cap) {
            size_t ncap = *cap * 2u;
            Mm0CopySlot *nt = (Mm0CopySlot *)calloc(ncap, sizeof *nt);
            if (!nt) { ok = false; break; }
            for (size_t i = 0; i < *cap; ++i) {
                if (!(*memo)[i].key) continue;
                size_t j = ((uintptr_t)(*memo)[i].key >> 3) & (ncap - 1u);
                while (nt[j].key) j = (j + 1u) & (ncap - 1u);
                nt[j] = (*memo)[i];
            }
            free(*memo);
            *memo = nt;
            *cap = ncap;
            mask = ncap - 1u;
        }
        idx = ((uintptr_t)n >> 3) & mask;
        while ((*memo)[idx].key) idx = (idx + 1u) & mask;
        (*memo)[idx] = (Mm0CopySlot){n, e};
        ++*count;
        result = e;
        --sp;
    }
    free(stk);
    if (!ok) {
        if (d->error.status == MM0_OK) mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
        return NULL;
    }
    return result;
}

/* Charge 1 step per distinct node of `root` (matches mm0_semantic.c:body_free_vars). */
static bool mmk_charge_distinct_nodes(Mm0Decl *d, Mm0Node *root) {
    size_t cap = 64u, count = 0u, sp = 0u, cap_sp = 0u;
    const Mm0Node **seen = (const Mm0Node **)calloc(cap, sizeof *seen);
    Mm0NodeFrame *stk = NULL;
    if (!seen || !MM0_RESERVE(stk, cap_sp, 1u)) {
        free(seen); free(stk);
        return mmk_decl_fail(d, MM0_NOMEM, "free variable allocation");
    }
    stk[sp++] = (Mm0NodeFrame){root, 0u};
    bool ok = true;
    while (ok && sp) {
        Mm0Node *n = stk[sp - 1u].n;
        size_t mask = cap - 1u;
        size_t idx = ((uintptr_t)n >> 3) & mask;
        while (seen[idx] && seen[idx] != n) idx = (idx + 1u) & mask;
        if (seen[idx]) { --sp; continue; }
        if (stk[sp - 1u].next == 0u && !mmk_decl_step(d)) { ok = false; break; }
        if (!n->var && stk[sp - 1u].next < n->nargs) {
            Mm0Node *ch = n->args[stk[sp - 1u].next++];
            if (!MM0_RESERVE(stk, cap_sp, sp + 1u)) { ok = false; break; }
            stk[sp++] = (Mm0NodeFrame){ch, 0u};
            continue;
        }
        if ((count + 1u) * 2u > cap) {
            size_t ncap = cap * 2u;
            const Mm0Node **nt = (const Mm0Node **)calloc(ncap, sizeof *nt);
            if (!nt) { ok = false; break; }
            for (size_t i = 0; i < cap; ++i) {
                if (!seen[i]) continue;
                size_t j = ((uintptr_t)seen[i] >> 3) & (ncap - 1u);
                while (nt[j]) j = (j + 1u) & (ncap - 1u);
                nt[j] = seen[i];
            }
            free(seen); seen = nt; cap = ncap; mask = ncap - 1u;
        }
        idx = ((uintptr_t)n >> 3) & mask;
        while (seen[idx]) idx = (idx + 1u) & mask;
        seen[idx] = n;
        ++count;
        --sp;
    }
    free(seen);
    free(stk);
    if (!ok) return d->error.status != MM0_OK ? false : mmk_decl_fail(d, MM0_NOMEM, "free variable allocation");
    return true;
}

static bool mmk_build_theory_binders(Mm0Decl *d, uint32_t n, Mm0Binder **out, uint32_t *nbound,
                                     uint32_t *depw, const char ***names) {
    Mm0Arena *arena = &d->theory->arena;
    if (!mmk_decl_steps(d, n)) return false;
    uint32_t *ordinal = (uint32_t *)malloc((n ? n : 1u) * sizeof *ordinal);
    if (!ordinal) return mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
    uint32_t k = 0u;
    for (uint32_t i = 0; i < n; ++i) ordinal[i] = d->binders[i].bound ? k++ : 0u;
    *nbound = k;
    *depw = k / 64u + 1u;
    Mm0Binder *b = n ? (Mm0Binder *)mm0_arena_alloc(arena, (size_t)n * sizeof *b) : NULL;
    const char **nm = n ? (const char **)mm0_arena_alloc(arena, (size_t)n * sizeof *nm) : NULL;
    bool ok = !n || (b && nm);
    for (uint32_t i = 0; ok && i < n; ++i) {
        uint64_t *deps = (uint64_t *)mm0_arena_alloc(arena, (size_t)*depw * sizeof *deps);
        if (!deps) { ok = false; break; }
        memset(deps, 0, (size_t)*depw * sizeof *deps);
        if (d->binders[i].bound) {
            deps[ordinal[i] / 64u] |= UINT64_C(1) << (ordinal[i] % 64u);
        } else {
            for (uint32_t p = 0; p < n; ++p)
                if (d->binders[p].bound && mmk_deps_has_bit(d->binders[i].deps_val, p))
                    deps[ordinal[p] / 64u] |= UINT64_C(1) << (ordinal[p] % 64u);
        }
        b[i] = (Mm0Binder){d->binders[i].sort, d->binders[i].bound, ordinal[i], deps};
        nm[i] = NULL;
        if (d->binders[i].name &&
            !(nm[i] = mm0_arena_strndup(arena, d->binders[i].name, strlen(d->binders[i].name))))
            ok = false;
    }
    free(ordinal);
    if (!ok) return mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
    *out = b;
    *names = nm;
    return true;
}

/* kernel.mm0 checked runs each step of a declaration on the compiled kernel and on the native
 * kernel's copy of the declaration.  Once that copy falls behind (memory, interruption) the
 * declaration is not compared again: the step that lost it and every later step are counted as not
 * covered. */
static void mmk_diff_desync(Mm0Decl *d, CettaCheckPoint point) {
    d->diff_desynced = true;
    cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, point, CETTA_CHECK_CAUSE_RESOURCE);
}

/* Whether the native kernel runs this step too. */
static bool mmk_diff_runs(Mm0Decl *d, CettaCheckPoint point) {
    if (!d->diff_desynced) return d->oracle_decl != NULL;
    cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, point, CETTA_CHECK_CAUSE_RESOURCE);
    return false;
}

/* Compares the two kernels' statuses after a step; true when they were compared, and so are equal
 * (a mismatch aborts). */
static bool mmk_diff_statuses(Mm0Decl *d, CettaCheckPoint point, const char *op,
                              Mm0Status comp_st, Mm0Status orac_st) {
    if (d->diff_desynced) {
        cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, point, CETTA_CHECK_CAUSE_RESOURCE);
        return false;
    }
    if (comp_st == MM0_INTERRUPTED || comp_st == MM0_NOMEM || orac_st == MM0_NOMEM) {
        mmk_diff_desync(d, point);
        return false;
    }
    if (comp_st != orac_st) {
        cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, point);
        fprintf(stderr, "mm0 semantic diff mismatch in %s: compiled=%s (%s) oracle=%s (%s)\n",
                op, mm0_status_name(comp_st), d->error.reason ? d->error.reason : "",
                mm0_status_name(orac_st),
                d->oracle_decl && mm0_decl_error_native_oracle(d->oracle_decl)->reason
                    ? mm0_decl_error_native_oracle(d->oracle_decl)->reason : "");
        abort();
    }
    return true;
}

static void mmk_diff_check_status(Mm0Decl *d, const char *op, Mm0Status comp_st, Mm0Status orac_st) {
    if (mmk_diff_statuses(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP, op, comp_st, orac_st))
        cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_STEP);
}

/* A finished declaration: its status and, when both kernels admit it, the theory it extends. */
static void mmk_diff_check_finish(Mm0Decl *d, const char *op, Mm0Status ost) {
    if (!mmk_diff_statuses(d, CETTA_CHECK_POINT_KERNEL_MM0_FINISH, op, d->error.status, ost)) return;
    if (d->error.status == MM0_OK) {
        Mm0CompiledThy *ct = (Mm0CompiledThy *)d->theory->compiled;
        char diag[256] = {0};
        if (!ct || !ct->diff_oracle_th) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_FINISH,
                                  CETTA_CHECK_CAUSE_RESOURCE);
            return;
        }
        if (!mm0_theories_match(d->theory, ct->diff_oracle_th, diag, sizeof diag)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_FINISH);
            fprintf(stderr, "%s diff theory mismatch: %s\n", op, diag);
            abort();
        }
    }
    cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_FINISH);
}

static Mm0Conv mmk_map_oracle_conv(const Mm0Decl *d, const Mm0Conv *c) {
    if (!c) return (Mm0Conv){0, 0};
    if (c->issuer == d->serial && c->index < d->nconvs)
        return d->convs[c->index].oracle_conv;
    uint64_t iss = c->issuer;
    if (iss == d->serial) iss = d->oracle_serial ? d->oracle_serial : (UINT64_C(1) << 62);
    return (Mm0Conv){iss, c->index};
}

static Mm0Node *mmk_map_oracle_node(const Mm0Node *n) {
    return n ? n->oracle_node : NULL;
}

/* ── Public Semantic API (compiled default; diff / native-oracle) ──────── */

Mm0Status mm0_add_sort(Mm0Theory *theory, const char *name, uint8_t mods, Mm0Error *error_in) {
    RcKernelMode mode = mm0_resolve_mode();
    if (mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_add_sort_native_oracle(theory, name, mods, error_in);

    Mm0Error local = {.status = MM0_OK, .offset = -1};
    Mm0Error *volatile errp = error_in ? error_in : &local;
    *errp = (Mm0Error){.status = MM0_OK, .offset = -1};
    /* kernel.mm0 checked: the native kernel's copy of the theory, taken before the compiled
     * kernel's effect, to which the native kernel adds the same sort. */
    Mm0Theory *oth = mode == RC_KERNEL_DIFF ? mmk_diff_oracle_theory(theory) : NULL;

    uint32_t existing;
    if (mods & ~0x0Fu) {
        mm0_error_set(errp, MM0_MALFORMED, "unknown sort modifier");
    } else if (name && mm0_names_get(&theory->sort_names, name, strlen(name), &existing)) {
        mm0_error_set(errp, MM0_REFUSED, "duplicate sort name");
    } else {
        Mm0ArenaMark mark = mm0_arena_mark(&theory->arena);
        const char *volatile kept = name ? mm0_arena_strndup(&theory->arena, name, strlen(name)) : NULL;
        if (name && !kept) {
            mm0_arena_reset(&theory->arena, mark);
            mm0_error_set(errp, MM0_NOMEM, "theory allocation");
        } else {
            rc_kh_lock();
            if (setjmp(rc_kh_jmp)) {
                mmk_scratch_free_all_locked();
                Mm0CompiledThy *ct = (Mm0CompiledThy *)theory->compiled;
                if (ct) { ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0; }
                mmk_retain_active_tables_locked(NULL, NULL, NULL);
                rc_kh_finish_locked(true);
                rc_kh_unlock();
                mm0_arena_reset(&theory->arena, mark);
                mm0_error_set(errp, MM0_NOMEM, "theory allocation");
            } else {
                rc_kh_jmp_arm_locked();
                Mm0CompiledThy *ct = mmk_thy_sync_locked(theory);
                rc_kh_call_begin_locked();
                rc_kh_jmp_arm_locked();
                T *thy = rc_mk4(C_thy, ct->st, ct->tt, ct->kt, ct->ht);
                T *a[2] = {thy, mmk_sort_mods(mods)};
                T *res = rc_call(C_sem_admit_sort, a);
                if (!res || RC_TAG_symbolic(res) != C_tres_ok) {
                    mmk_set_err(errp, res ? RC_KID_symbolic(res, 0) : NULL, MM0_REFUSED, "sort admission failed", -1);
                    rc_kh_finish_locked(false);
                    rc_kh_unlock();
                    mm0_arena_reset(&theory->arena, mark);
                } else {
                    T *new_st = RC_KID_symbolic(RC_KID_symbolic(res, 0), 0);
                    if (!mm0_theory_push_sort(theory, kept, mods)) {
                        ct->warm = false;
                        ct->st = ct->tt = ct->kt = NULL;
                        ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
                        mmk_retain_active_tables_locked(NULL, NULL, NULL);
                        rc_kh_finish_locked(false);
                        rc_kh_unlock();
                        mm0_arena_reset(&theory->arena, mark);
                        mm0_error_set(errp, MM0_NOMEM, "theory allocation");
                    } else {
                        ct->st = new_st;
                        ct->synced_sorts = theory->nsorts;
                        rc_kh_finish_locked(false);
                        rc_kh_unlock();
                    }
                }
            }
        }
    }

    Mm0Status final_st = errp->status;
    if (mode == RC_KERNEL_DIFF) {
        Mm0Error oerr = {0};
        Mm0Status ost = oth && final_st != MM0_NOMEM ? mm0_add_sort_native_oracle(oth, name, mods, &oerr)
                                                     : MM0_NOMEM;
        char diag[256] = {0};
        if (ost == MM0_NOMEM) {
            cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SORT,
                                  CETTA_CHECK_CAUSE_RESOURCE);
        } else if (ost != final_st) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SORT);
            fprintf(stderr, "mm0_add_sort diff mismatch: compiled=%s oracle=%s\n",
                    mm0_status_name(final_st), mm0_status_name(ost));
            abort();
        } else if (final_st == MM0_OK && !mm0_theories_match(theory, oth, diag, sizeof diag)) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SORT);
            fprintf(stderr, "mm0_add_sort diff theory mismatch: %s\n", diag);
            abort();
        } else {
            cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SORT);
        }
    }
    return final_st;
}

Mm0Decl *mm0_decl_new(Mm0Theory *theory, const Mm0Options *options) {
    RcKernelMode mode = mm0_resolve_mode();
    if (mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_new_native_oracle(theory, options);
    if (!theory) return NULL;

    Mm0Decl *d = (Mm0Decl *)calloc(1, sizeof *d);
    if (!d) return NULL;
    d->theory = theory;
    d->serial = atomic_fetch_add(&g_mmk_decl_serial, 1);
    d->error = (Mm0Error){.status = MM0_OK, .offset = -1};
    mm0_steps_init(&d->steps, options);
    mm0_arena_init(&d->arena);
    d->bound_mask_val = RC_IMM(0);

    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        mm0_arena_free(&d->arena);
        free(d);
        return NULL;
    }
    rc_kh_jmp_arm_locked();
    RcKhConfig cfg = {.relation_hook = NULL, .use_tables = true};
    rc_kh_init_locked(&cfg);
    d->hyps_val = rc_construct(C_es_nil, NULL);
    d->client.mark_roots = mmk_decl_mark_roots;
    d->client.state = d;
    rc_kh_register_client_locked(&d->client);
    d->registered = true;
    rc_kh_finish_locked(false);
    rc_kh_unlock();

    if (mode == RC_KERNEL_DIFF) {
        Mm0Theory *oth = mmk_diff_oracle_theory(theory);
        if (oth) {
            Mm0Options oopts;
            const Mm0Options *op = options;
            if (options && options->poll) {
                oopts = *options;
                oopts.poll = NULL;
                oopts.poll_context = NULL;
                op = &oopts;
            }
            d->oracle_decl = mm0_decl_new_native_oracle(oth, op);
            if (!d->oracle_decl) d->diff_desynced = true;
        } else {
            d->diff_desynced = true;
        }
    }
    return d;
}

void mm0_decl_free(Mm0Decl *d) {
    if (!d) return;
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE) {
        mm0_decl_free_native_oracle(d);
        return;
    }
    if (d->oracle_decl) {
        mm0_decl_free_native_oracle(d->oracle_decl);
        d->oracle_decl = NULL;
    }
    rc_kh_lock();
    if (d->registered) {
        rc_kh_unregister_client_locked(&d->client);
        d->registered = false;
    }
    rc_kh_unlock();
    mm0_arena_free(&d->arena);
    free(d->binders);
    free(d->vars_cache);
    free(d->table);
    free(d->hyps);
    free(d->rows);
    free(d->convs);
    free(d);
}

const Mm0Error *mm0_decl_error(const Mm0Decl *d) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_error_native_oracle(d);
    return &d->error;
}

Mm0Status mm0_decl_resume(Mm0Decl *d, const Mm0Options *options) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_resume_native_oracle(d, options);
    Mm0Status st;
    if (d->error.status != MM0_OK && d->error.status != MM0_LIMIT &&
        d->error.status != MM0_INTERRUPTED) {
        st = MM0_MALFORMED;
    } else {
        d->error = (Mm0Error){.status = MM0_OK, .offset = -1};
        mm0_steps_init(&d->steps, options);
        st = MM0_OK;
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Options oopts;
        const Mm0Options *op = options;
        if (options && options->poll) {
            oopts = *options;
            oopts.poll = NULL;
            oopts.poll_context = NULL;
            op = &oopts;
        }
        Mm0Status ost = mm0_decl_resume_native_oracle(d->oracle_decl, op);
        mmk_diff_check_status(d, "mm0_decl_resume", st, ost);
    }
    return st;
}

uint32_t mm0_decl_nbinders(const Mm0Decl *d) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_nbinders_native_oracle(d);
    return (uint32_t)d->nbinders;
}

uint32_t mm0_node_sort(const Mm0Node *node) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_node_sort_native_oracle(node);
    return node->sort;
}

static bool mmk_add_binder_compiled(Mm0Decl *d, const char *name, uint32_t sort,
                                    bool bound, bool dummy, const uint32_t *deps, uint32_t ndeps) {
    if (d->error.status != MM0_OK) return false;
    if (d->frozen) return mmk_decl_fail(d, MM0_MALFORMED, "binders must precede expressions");
    if (d->nbinders >= UINT32_MAX - 1u) return mmk_decl_fail(d, MM0_MALFORMED, "too many binders");
    if (ndeps > 0u && bound) return mmk_decl_fail(d, MM0_REFUSED, "bound variables should not have dependencies");
    if (!MM0_RESERVE(d->binders, d->cap_binders, d->nbinders + 1u))
        return mmk_decl_fail(d, MM0_NOMEM, "binder allocation");
    char *kept = NULL;
    if (name && !(kept = mm0_arena_strndup(&d->arena, name, strlen(name))))
        return mmk_decl_fail(d, MM0_NOMEM, "binder allocation");

    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        mmk_decl_catch_jmp(d);
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return false;
    }
    rc_kh_jmp_arm_locked();
    Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();

    T *deps_val = RC_IMM(0);
    T *br = NULL;
    if (dummy) {
        T *da[2] = {ct->st, mmk_nat(sort)};
        br = rc_call(C_sem_check_dummy, da);
    } else if (bound) {
        T *ba[1] = {mmk_nat(sort)};
        T *sb = rc_construct(C_sb_bound, ba);
        T *ca[3] = {ct->st, d->bound_mask_val, sb};
        br = rc_call(C_sem_check_binder, ca);
    } else {
        deps_val = mmk_deps_from_positions(deps, ndeps, (uint32_t)d->nbinders);
        T *ba[2] = {mmk_nat(sort), deps_val};
        T *sb = rc_construct(C_sb_reg, ba);
        T *ca[3] = {ct->st, d->bound_mask_val, sb};
        br = rc_call(C_sem_check_binder, ca);
    }
    if (!br || RC_TAG_symbolic(br) != C_bres_ok) {
        mmk_set_err(&d->error, br ? RC_KID_symbolic(br, 0) : NULL, MM0_REFUSED, "invalid binder", -1);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    if (bound) {
        uint32_t pos = (uint32_t)d->nbinders;
        T *pa[1] = {mmk_nat(pos)};
        T *bit = rc_call(C_ds_single, pa);
        d->bound_mask_val = rc_bn_or(d->bound_mask_val, bit);
        deps_val = bit;
    }
    d->binders[d->nbinders] = (Mm0SemBinderRec){sort, (uint8_t)bound, (uint8_t)dummy, deps_val, kept};
    if (!dummy) d->nordinary = (uint32_t)d->nbinders + 1u;
    ++d->nbinders;
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return true;
}

Mm0Status mm0_decl_binder(Mm0Decl *d, const char *name, uint32_t sort, bool bound,
                          const uint32_t *deps, uint32_t ndeps) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_binder_native_oracle(d, name, sort, bound, deps, ndeps);
    if (d->nbinders > d->nordinary) {
        mmk_decl_fail(d, MM0_MALFORMED, "binders must precede dummies");
    } else {
        mmk_add_binder_compiled(d, name, sort, bound, false, deps, ndeps);
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Status ost = mm0_decl_binder_native_oracle(d->oracle_decl, name, sort, bound, deps, ndeps);
        mmk_diff_check_status(d, "mm0_decl_binder", d->error.status, ost);
    }
    return d->error.status;
}

Mm0Status mm0_decl_dummy(Mm0Decl *d, const char *name, uint32_t sort) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_dummy_native_oracle(d, name, sort);
    mmk_add_binder_compiled(d, name, sort, true, true, NULL, 0u);
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Status ost = mm0_decl_dummy_native_oracle(d->oracle_decl, name, sort);
        mmk_diff_check_status(d, "mm0_decl_dummy", d->error.status, ost);
    }
    return d->error.status;
}

Mm0Node *mm0_decl_var(Mm0Decl *d, uint32_t index) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_var_native_oracle(d, index);
    Mm0Node *res = NULL;
    if (d->error.status == MM0_OK) {
        rc_kh_lock();
        if (setjmp(rc_kh_jmp)) {
            mmk_decl_catch_jmp(d);
            rc_kh_finish_locked(true);
            rc_kh_unlock();
            res = NULL;
        } else {
            rc_kh_jmp_arm_locked();
            rc_kh_call_begin_locked();
            rc_kh_jmp_arm_locked();
            if (mmk_decl_freeze_locked(d)) {
                if (index < d->nbinders && d->vars_cache[index]) {
                    res = d->vars_cache[index];
                } else {
                    T *va[2] = {d->ctx_val, mmk_nat(index)};
                    T *tr = rc_call(C_sem_check_var, va);
                    if (!tr || RC_TAG_intern(tr) != C_st_ok) {
                        mmk_set_err(&d->error, tr ? RC_KID_intern(tr, 0) : NULL, MM0_MALFORMED, "unknown variable", -1);
                    } else {
                        uint32_t sort = (uint32_t)RC_IMM_VAL(RC_KID_intern(tr, 0));
                        uint8_t bnd = (RC_TAG_symbolic(RC_KID_intern(tr, 1)) == C_bool_t) ? 1u : 0u;
                        T *vars = RC_KID_intern(tr, 2);
                        T *ea[1] = {mmk_nat(index)};
                        T *ev = rc_construct(C_e_var, ea);
                        res = mmk_node_intern(d, ev, 1u, index, NULL, 0u, sort, bnd, vars, true);
                        if (res) d->vars_cache[index] = res;
                    }
                }
            }
            rc_kh_finish_locked(false);
            rc_kh_unlock();
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Node *on = mm0_decl_var_native_oracle(d->oracle_decl, index);
        mmk_diff_check_status(d, "mm0_decl_var", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (res && on) res->oracle_node = on;
    }
    return res;
}

Mm0Node *mm0_decl_app(Mm0Decl *d, uint32_t term, Mm0Node *const *args, uint32_t nargs) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_app_native_oracle(d, term, args, nargs);
    Mm0Node *res = NULL;
    if (d->error.status == MM0_OK) {
        rc_kh_lock();
        if (setjmp(rc_kh_jmp)) {
            mmk_decl_catch_jmp(d);
            rc_kh_finish_locked(true);
            rc_kh_unlock();
            res = NULL;
        } else {
            rc_kh_jmp_arm_locked();
            Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
            rc_kh_call_begin_locked();
            rc_kh_jmp_arm_locked();
            if (mmk_decl_freeze_locked(d)) {
                if (term >= d->theory->nterms) {
                    mmk_decl_fail(d, MM0_MALFORMED, "unknown term");
                } else {
                    const Mm0TermDecl *t = &d->theory->terms[term];
                    bool pre_ok = true;
                    if (nargs != t->nargs) {
                        /* Delegate arity mismatch to MM0Kernel.module's sem.app-step. */
                        T *bad_infos = RC_NUL_symbolic(C_sais_nil);
                        if (t->nargs == 0u) {
                            T *dummy_e = rc_construct(C_e_var, (T *[1]){mmk_nat(0)});
                            T *sai = rc_mk4(C_sai, dummy_e, mmk_nat(0), mmk_bool(false), RC_IMM(0));
                            bad_infos = rc_mk2(C_sais_cons, sai, bad_infos);
                        }
                        T *aa[3] = {ct->tt, mmk_nat(term), bad_infos};
                        T *tr = rc_call(C_sem_app_step, aa);
                        mmk_set_err(&d->error, tr ? RC_KID_intern(tr, 0) : NULL, MM0_REFUSED, "wrong number of arguments", -1);
                        pre_ok = false;
                    } else {
                        for (uint32_t i = 0; i < nargs; ++i) {
                            if (!args || !args[i]) { mmk_decl_fail(d, MM0_MALFORMED, "missing argument"); pre_ok = false; break; }
                            if (!mmk_decl_owned(d, args[i])) { pre_ok = false; break; }
                        }
                    }
                    if (pre_ok) {
                        T *infos = mmk_build_arginfos_locked(args, nargs);
                        T *aa[3] = {ct->tt, mmk_nat(term), infos};
                        T *tr = rc_call(C_sem_app_step, aa);
                        if (!tr || RC_TAG_intern(tr) != C_st_ok) {
                            mmk_set_err(&d->error, tr ? RC_KID_intern(tr, 0) : NULL, MM0_REFUSED, "type mismatch", -1);
                        } else {
                            uint32_t rsort = (uint32_t)RC_IMM_VAL(RC_KID_intern(tr, 0));
                            T *vars = RC_KID_intern(tr, 2);
                            T *alist = rc_construct(C_es_nil, NULL);
                            for (uint32_t i = nargs; i-- > 0;) {
                                T *ca[2] = {args[i]->expr_val, alist};
                                alist = rc_construct(C_es_cons, ca);
                            }
                            T *ea[2] = {mmk_nat(term), alist};
                            T *ev = rc_construct(C_e_app, ea);
                            res = mmk_node_intern(d, ev, 0u, term, args, nargs, rsort, 0u, vars, true);
                        }
                    }
                }
            }
            rc_kh_finish_locked(false);
            rc_kh_unlock();
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Node *small[8];
        Mm0Node **oargs = NULL;
        if (args && nargs > 0u) {
            oargs = nargs <= 8u ? small : (Mm0Node **)malloc((size_t)nargs * sizeof *oargs);
            if (!oargs) { mmk_diff_desync(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP); return res; }
            for (uint32_t i = 0; i < nargs; ++i) oargs[i] = mmk_map_oracle_node(args[i]);
        }
        Mm0Node *on = mm0_decl_app_native_oracle(d->oracle_decl, term, oargs, nargs);
        if (oargs && oargs != small) free(oargs);
        mmk_diff_check_status(d, "mm0_decl_app", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (res && on) res->oracle_node = on;
    }
    return res;
}

static bool mmk_check_stmt_compiled(Mm0Decl *d, Mm0Node *e) {
    if (d->error.status != MM0_OK) return false;
    if (!e) return mmk_decl_fail(d, MM0_MALFORMED, "missing expression");
    if (!mmk_decl_owned(d, e)) return false;

    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        mmk_decl_catch_jmp(d);
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        return false;
    }
    rc_kh_jmp_arm_locked();
    Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    T *sa[4] = {ct->st, mmk_nat(d->nordinary), mmk_nat(e->sort), e->vars_val};
    T *br = rc_call(C_sem_check_stmt_info, sa);
    bool ok = (br && RC_TAG_symbolic(br) == C_bres_ok);
    if (!ok)
        mmk_set_err(&d->error, br ? RC_KID_symbolic(br, 0) : NULL, MM0_REFUSED, "invalid statement", -1);
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return ok;
}

Mm0Status mm0_decl_hyp(Mm0Decl *d, Mm0Node *hyp) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_hyp_native_oracle(d, hyp);
    if (mmk_check_stmt_compiled(d, hyp)) {
        if (d->concl) mmk_decl_fail(d, MM0_MALFORMED, "hypotheses precede the conclusion");
        else if (!MM0_RESERVE(d->hyps, d->cap_hyps, d->nhyps + 1u))
            mmk_decl_fail(d, MM0_NOMEM, "hypothesis allocation");
        else {
            d->hyps[d->nhyps++] = hyp;
            rc_kh_lock();
            if (setjmp(rc_kh_jmp)) {
                --d->nhyps;
                mmk_decl_catch_jmp(d);
                rc_kh_finish_locked(true);
                rc_kh_unlock();
            } else {
                rc_kh_jmp_arm_locked();
                rc_kh_call_begin_locked();
                rc_kh_jmp_arm_locked();
                d->hyps_val = mmk_build_hyps_list_locked(d);
                rc_kh_finish_locked(false);
                rc_kh_unlock();
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Status ost = mm0_decl_hyp_native_oracle(d->oracle_decl, mmk_map_oracle_node(hyp));
        mmk_diff_check_status(d, "mm0_decl_hyp", d->error.status, ost);
    }
    return d->error.status;
}

Mm0Status mm0_decl_concl(Mm0Decl *d, Mm0Node *concl) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_concl_native_oracle(d, concl);
    if (mmk_check_stmt_compiled(d, concl)) {
        if (d->concl) mmk_decl_fail(d, MM0_MALFORMED, "a statement has one conclusion");
        else d->concl = concl;
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Status ost = mm0_decl_concl_native_oracle(d->oracle_decl, mmk_map_oracle_node(concl));
        mmk_diff_check_status(d, "mm0_decl_concl", d->error.status, ost);
    }
    return d->error.status;
}

static bool mmk_issue_conv(Mm0Decl *d, Mm0Node *left, Mm0Node *right, uint32_t sort, Mm0Conv *out) {
    if (!mmk_decl_step(d)) return false;
    if (d->nconvs >= UINT32_MAX) return mmk_decl_fail(d, MM0_MALFORMED, "too many conversions");
    if (!MM0_RESERVE(d->convs, d->cap_convs, d->nconvs + 1u))
        return mmk_decl_fail(d, MM0_NOMEM, "conversion allocation");
    d->convs[d->nconvs] = (Mm0SemConvRec){left, right, sort, {0, 0}};
    *out = (Mm0Conv){d->serial, (uint32_t)d->nconvs};
    ++d->nconvs;
    return true;
}

static const Mm0SemConvRec *mmk_peek_conv(const Mm0Decl *d, Mm0Conv c) {
    return c.issuer == d->serial && c.index < d->nconvs ? &d->convs[c.index] : NULL;
}

Mm0Node *mm0_conv_left(const Mm0Decl *d, Mm0Conv c) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_left_native_oracle(d, c);
    const Mm0SemConvRec *e = mmk_peek_conv(d, c);
    return e ? e->left : NULL;
}

Mm0Node *mm0_conv_right(const Mm0Decl *d, Mm0Conv c) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_right_native_oracle(d, c);
    const Mm0SemConvRec *e = mmk_peek_conv(d, c);
    return e ? e->right : NULL;
}

bool mm0_conv_refl(Mm0Decl *d, Mm0Node *e, Mm0Conv *out) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_refl_native_oracle(d, e, out);
    bool ok = false;
    if (d->error.status == MM0_OK) {
        if (!e || !out) mmk_decl_fail(d, MM0_MALFORMED, "missing expression");
        else if (mmk_decl_owned(d, e)) {
            rc_kh_lock();
            if (setjmp(rc_kh_jmp)) {
                mmk_decl_catch_jmp(d);
                rc_kh_finish_locked(true);
                rc_kh_unlock();
            } else {
                rc_kh_jmp_arm_locked();
                rc_kh_call_begin_locked();
                rc_kh_jmp_arm_locked();
                T *ra[2] = {e->expr_val, mmk_nat(e->sort)};
                T *cr = rc_call(C_sem_conv_refl_step, ra);
                bool cok = (cr && RC_TAG_symbolic(cr) == C_scr_ok);
                if (!cok) mmk_set_err(&d->error, cr ? RC_KID_symbolic(cr, 0) : NULL, MM0_REFUSED, "refl failed", -1);
                rc_kh_finish_locked(false);
                rc_kh_unlock();
                if (cok) ok = mmk_issue_conv(d, e, e, e->sort, out);
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Conv oc = {0, 0};
        bool ook = mm0_conv_refl_native_oracle(d->oracle_decl, mmk_map_oracle_node(e), out ? &oc : NULL);
        mmk_diff_check_status(d, "mm0_conv_refl", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (ok && ook) {
            d->convs[out->index].oracle_conv = oc;
            if (!d->oracle_serial) d->oracle_serial = oc.issuer;
        }
    }
    return ok;
}

bool mm0_conv_symm(Mm0Decl *d, const Mm0Conv *c, Mm0Conv *out) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_symm_native_oracle(d, c, out);
    bool ok = false;
    Mm0Conv mapped = mmk_map_oracle_conv(d, c);
    if (d->error.status == MM0_OK) {
        if (!out) mmk_decl_fail(d, MM0_MALFORMED, "missing result");
        else {
            const Mm0SemConvRec *e = mmk_decl_issued(d, c);
            if (e) {
                Mm0SemConvRec v = *e;
                rc_kh_lock();
                if (setjmp(rc_kh_jmp)) {
                    mmk_decl_catch_jmp(d);
                    rc_kh_finish_locked(true);
                    rc_kh_unlock();
                } else {
                    rc_kh_jmp_arm_locked();
                    rc_kh_call_begin_locked();
                    rc_kh_jmp_arm_locked();
                    T *sa[3] = {v.left->expr_val, v.right->expr_val, mmk_nat(v.sort)};
                    T *cr = rc_call(C_sem_conv_symm_step, sa);
                    bool cok = (cr && RC_TAG_symbolic(cr) == C_scr_ok);
                    if (!cok) mmk_set_err(&d->error, cr ? RC_KID_symbolic(cr, 0) : NULL, MM0_REFUSED, "symm failed", -1);
                    rc_kh_finish_locked(false);
                    rc_kh_unlock();
                    if (cok) ok = mmk_issue_conv(d, v.right, v.left, v.sort, out);
                }
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Conv oc = {0, 0};
        bool ook = mm0_conv_symm_native_oracle(d->oracle_decl, c ? &mapped : NULL, out ? &oc : NULL);
        mmk_diff_check_status(d, "mm0_conv_symm", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (ok && ook) {
            d->convs[out->index].oracle_conv = oc;
            if (!d->oracle_serial) d->oracle_serial = oc.issuer;
        }
    }
    return ok;
}

bool mm0_conv_trans(Mm0Decl *d, const Mm0Conv *first, const Mm0Conv *second, Mm0Conv *out) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_trans_native_oracle(d, first, second, out);
    bool ok = false;
    Mm0Conv m1 = mmk_map_oracle_conv(d, first);
    Mm0Conv m2 = mmk_map_oracle_conv(d, second);
    if (d->error.status == MM0_OK) {
        if (!out) mmk_decl_fail(d, MM0_MALFORMED, "missing result");
        else {
            const Mm0SemConvRec *a = mmk_decl_issued(d, first);
            if (a) {
                Mm0SemConvRec x = *a;
                const Mm0SemConvRec *b = mmk_decl_issued(d, second);
                if (b) {
                    Mm0SemConvRec y = *b;
                    rc_kh_lock();
                    if (setjmp(rc_kh_jmp)) {
                        mmk_decl_catch_jmp(d);
                        rc_kh_finish_locked(true);
                        rc_kh_unlock();
                    } else {
                        rc_kh_jmp_arm_locked();
                        rc_kh_call_begin_locked();
                        rc_kh_jmp_arm_locked();
                        T *ta[6] = {x.left->expr_val, x.right->expr_val, mmk_nat(x.sort),
                                    y.left->expr_val, y.right->expr_val, mmk_nat(y.sort)};
                        T *cr = rc_call(C_sem_conv_trans_step, ta);
                        bool cok = (cr && RC_TAG_symbolic(cr) == C_scr_ok);
                        if (!cok) mmk_set_err(&d->error, cr ? RC_KID_symbolic(cr, 0) : NULL, MM0_REFUSED,
                                              "conversion transitivity: the middle expressions differ", -1);
                        rc_kh_finish_locked(false);
                        rc_kh_unlock();
                        if (cok) ok = mmk_issue_conv(d, x.left, y.right, x.sort, out);
                    }
                }
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Conv oc = {0, 0};
        bool ook = mm0_conv_trans_native_oracle(d->oracle_decl, first ? &m1 : NULL,
                                                second ? &m2 : NULL, out ? &oc : NULL);
        mmk_diff_check_status(d, "mm0_conv_trans", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (ok && ook) {
            d->convs[out->index].oracle_conv = oc;
            if (!d->oracle_serial) d->oracle_serial = oc.issuer;
        }
    }
    return ok;
}

bool mm0_conv_cong(Mm0Decl *d, uint32_t term, const Mm0Conv *children, uint32_t n, Mm0Conv *out) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_cong_native_oracle(d, term, children, n, out);
    bool ok = false;
    Mm0Conv small_mc[8];
    Mm0Conv *mapped = NULL;
    if (d->oracle_decl && !d->diff_desynced && children && n > 0u) {
        mapped = n <= 8u ? small_mc : (Mm0Conv *)malloc((size_t)n * sizeof *mapped);
        if (mapped) {
            for (uint32_t i = 0; i < n; ++i) mapped[i] = mmk_map_oracle_conv(d, &children[i]);
        } else {
            d->diff_desynced = true;
        }
    }
    if (d->error.status == MM0_OK) {
        if (!out || (!children && n != 0u)) {
            mmk_decl_fail(d, MM0_MALFORMED, "missing conversion");
        } else if (term >= d->theory->nterms) {
            mmk_decl_fail(d, MM0_MALFORMED, "unknown term");
        } else {
            const Mm0TermDecl *t = &d->theory->terms[term];
            if (n != t->nargs) {
                mmk_decl_fail(d, MM0_REFUSED, "wrong number of arguments");
            } else {
                Mm0Node **volatile left = (Mm0Node **)malloc((n ? n : 1u) * sizeof *left);
                Mm0Node **volatile right = (Mm0Node **)malloc((n ? n : 1u) * sizeof *right);
                if (!left || !right) {
                    free(left); free(right);
                    mmk_decl_fail(d, MM0_NOMEM, "conversion allocation");
                } else {
                    bool issued_ok = true;
                    for (uint32_t i = 0; i < n; ++i) {
                        const Mm0SemConvRec *c = mmk_decl_issued(d, &children[i]);
                        if (!c) { issued_ok = false; break; }
                        left[i] = c->left;
                        right[i] = c->right;
                    }
                    if (issued_ok) {
                        rc_kh_lock();
                        if (setjmp(rc_kh_jmp)) {
                            mmk_decl_catch_jmp(d);
                            rc_kh_finish_locked(true);
                            rc_kh_unlock();
                        } else {
                            rc_kh_jmp_arm_locked();
                            Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
                            rc_kh_call_begin_locked();
                            rc_kh_jmp_arm_locked();
                            if (mmk_decl_freeze_locked(d)) {
                                T *li = mmk_build_arginfos_locked(left, n);
                                T *ri = mmk_build_arginfos_locked(right, n);
                                T *ca[4] = {ct->tt, mmk_nat(term), li, ri};
                                T *cr = rc_call(C_sem_conv_cong_step, ca);
                                if (!cr || RC_TAG_symbolic(cr) != C_scr_ok) {
                                    mmk_set_err(&d->error, cr ? RC_KID_symbolic(cr, 0) : NULL, MM0_REFUSED,
                                                "conversion congruence: argument does not fit its binder", -1);
                                } else {
                                    T *le = RC_KID_symbolic(cr, 0);
                                    T *re = RC_KID_symbolic(cr, 1);
                                    uint32_t rs = (uint32_t)RC_IMM_VAL(RC_KID_symbolic(cr, 2));
                                    T *lvars = RC_IMM(0), *rvars = RC_IMM(0);
                                    for (uint32_t i = 0; i < n; ++i) {
                                        lvars = rc_bn_or(lvars, left[i]->vars_val);
                                        rvars = rc_bn_or(rvars, right[i]->vars_val);
                                    }
                                    Mm0Node *ln = mmk_node_intern(d, le, 0u, term, left, n, rs, 0u, lvars, true);
                                    Mm0Node *rn = ln ? mmk_node_intern(d, re, 0u, term, right, n, rs, 0u, rvars, true) : NULL;
                                    if (rn) ok = mmk_issue_conv(d, ln, rn, rs, out);
                                }
                            }
                            rc_kh_finish_locked(false);
                            rc_kh_unlock();
                        }
                    }
                    free(left);
                    free(right);
                }
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Conv oc = {0, 0};
        bool ook = mm0_conv_cong_native_oracle(d->oracle_decl, term, children ? mapped : NULL, n, out ? &oc : NULL);
        mmk_diff_check_status(d, "mm0_conv_cong", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (ok && ook) {
            d->convs[out->index].oracle_conv = oc;
            if (!d->oracle_serial) d->oracle_serial = oc.issuer;
            /* Sync oracle_node pointers onto newly interned left/right if not yet set. */
            if (!d->convs[out->index].left->oracle_node)
                d->convs[out->index].left->oracle_node = mm0_conv_left_native_oracle(d->oracle_decl, oc);
            if (!d->convs[out->index].right->oracle_node)
                d->convs[out->index].right->oracle_node = mm0_conv_right_native_oracle(d->oracle_decl, oc);
        }
    }
    if (mapped && mapped != small_mc) free(mapped);
    return ok;
}

bool mm0_conv_unfold(Mm0Decl *d, uint32_t term, Mm0Node *const *args, uint32_t nargs,
                     const uint32_t *images, uint32_t nimages, Mm0Conv *out) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_conv_unfold_native_oracle(d, term, args, nargs, images, nimages, out);
    bool ok = false;
    if (d->error.status == MM0_OK) {
        rc_kh_lock();
        if (setjmp(rc_kh_jmp)) {
            mmk_sem_budget_disarm();
            mmk_decl_catch_jmp(d);
            rc_kh_finish_locked(true);
            rc_kh_unlock();
        } else {
            rc_kh_jmp_arm_locked();
            Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
            rc_kh_call_begin_locked();
            rc_kh_jmp_arm_locked();
            if (mmk_decl_freeze_locked(d)) {
                if (term >= d->theory->nterms) {
                    mmk_decl_fail(d, MM0_MALFORMED, "unknown term");
                } else {
                    const Mm0TermDecl *t = &d->theory->terms[term];
                    bool pre_ok = true;
                    if (!((t->flags & MM0_DECL_DEF) && t->body)) {
                        mmk_decl_fail(d, MM0_REFUSED, "unfold: not a definition");
                        pre_ok = false;
                    } else if (nargs != t->nargs) {
                        mmk_decl_fail(d, MM0_REFUSED, "wrong number of arguments");
                        pre_ok = false;
                    } else if (nimages != t->ndummies) {
                        mmk_decl_fail(d, MM0_REFUSED, "unfold: wrong number of dummy images");
                        pre_ok = false;
                    } else if (!out || (!args && nargs != 0u) || (!images && nimages != 0u)) {
                        mmk_decl_fail(d, MM0_MALFORMED, "missing argument");
                        pre_ok = false;
                    } else {
                        for (uint32_t i = 0; i < nargs; ++i) {
                            if (!args[i]) { mmk_decl_fail(d, MM0_MALFORMED, "missing argument"); pre_ok = false; break; }
                            if (!mmk_decl_owned(d, args[i])) { pre_ok = false; break; }
                        }
                    }
                    if (pre_ok) {
                        T *infos = mmk_build_arginfos_locked(args, nargs);
                        T *imgs = rc_construct(C_nl_nil, NULL);
                        for (uint32_t k = nimages; k-- > 0;) {
                            T *ia[2] = {mmk_nat(images[k]), imgs};
                            imgs = rc_construct(C_nl_cons, ia);
                        }
                        mmk_sem_budget_arm(&d->steps);
                        T *ua[5] = {ct->tt, d->ctx_val, mmk_nat(term), infos, imgs};
                        T *cr = rc_call(C_sem_conv_unfold_step, ua);
                        mmk_sem_budget_disarm();
                        if (!cr || RC_TAG_symbolic(cr) != C_scr_ok) {
                            mmk_set_err(&d->error, cr ? RC_KID_symbolic(cr, 0) : NULL, MM0_REFUSED, "unfold failed", -1);
                        } else {
                            T *le = RC_KID_symbolic(cr, 0);
                            T *re = RC_KID_symbolic(cr, 1);
                            uint32_t rs = (uint32_t)RC_IMM_VAL(RC_KID_symbolic(cr, 2));
                            /* Match mm0_semantic.c step accounting: left app + uncached dummy vars + body nonvar nodes + issue. */
                            T *lvars = RC_IMM(0);
                            for (uint32_t i = 0; i < nargs; ++i) lvars = rc_bn_or(lvars, args[i]->vars_val);
                            Mm0Node *ln = mmk_node_intern(d, le, 0u, term, args, nargs, rs, 0u, lvars, true);
                            bool dummy_ok = (ln != NULL);
                            for (uint32_t k = 0; dummy_ok && k < nimages; ++k) {
                                uint32_t p = images[k];
                                if (!d->vars_cache[p]) {
                                    T *ea[1] = {mmk_nat(p)};
                                    T *ev = rc_construct(C_e_var, ea);
                                    Mm0Node *dn = mmk_node_intern(d, ev, 1u, p, NULL, 0u,
                                                                  d->binders[p].sort, 1u, d->binders[p].deps_val, true);
                                    if (!dn) dummy_ok = false;
                                    else d->vars_cache[p] = dn;
                                }
                            }
                            uint32_t bcost = term < ct->cap_term_cost ? ct->term_body_nonvar[term] : 0u;
                            if (dummy_ok && mmk_decl_steps(d, bcost)) {
                                Mm0Node *rn = mmk_materialize_expr_locked(d, re);
                                if (rn) {
                                    if (rn->sort != rs)
                                        mmk_decl_fail(d, MM0_REFUSED, "unfold: the body has the wrong sort");
                                    else
                                        ok = mmk_issue_conv(d, ln, rn, rs, out);
                                }
                            }
                        }
                    }
                }
            }
            rc_kh_finish_locked(false);
            rc_kh_unlock();
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Node *small[8];
        Mm0Node **oargs = NULL;
        if (args && nargs > 0u) {
            oargs = nargs <= 8u ? small : (Mm0Node **)malloc((size_t)nargs * sizeof *oargs);
            if (!oargs) { mmk_diff_desync(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP); return ok; }
            for (uint32_t i = 0; i < nargs; ++i) oargs[i] = mmk_map_oracle_node(args[i]);
        }
        Mm0Conv oc = {0, 0};
        bool ook = mm0_conv_unfold_native_oracle(d->oracle_decl, term, oargs, nargs, images, nimages, out ? &oc : NULL);
        if (oargs && oargs != small) free(oargs);
        mmk_diff_check_status(d, "mm0_conv_unfold", d->error.status, mm0_decl_error_native_oracle(d->oracle_decl)->status);
        if (ok && ook) {
            d->convs[out->index].oracle_conv = oc;
            if (!d->oracle_serial) d->oracle_serial = oc.issuer;
            if (!d->convs[out->index].left->oracle_node)
                d->convs[out->index].left->oracle_node = mm0_conv_left_native_oracle(d->oracle_decl, oc);
            if (!d->convs[out->index].right->oracle_node)
                d->convs[out->index].right->oracle_node = mm0_conv_right_native_oracle(d->oracle_decl, oc);
        }
    }
    return ok;
}

static bool mmk_append_row(Mm0Decl *d, Mm0Node *concl, T *deps_val, uint32_t *row) {
    if (!mmk_decl_step(d)) return false;
    if (!MM0_RESERVE(d->rows, d->cap_rows, d->nrows + 1u))
        return mmk_decl_fail(d, MM0_NOMEM, "row allocation");
    if (d->nrows >= UINT32_MAX) return mmk_decl_fail(d, MM0_MALFORMED, "too many rows");
    d->rows[d->nrows] = (Mm0SemRowRec){concl, deps_val};
    if (row) *row = (uint32_t)d->nrows;
    ++d->nrows;
    return true;
}

Mm0Status mm0_row_hyp(Mm0Decl *d, uint32_t hyp, Mm0Node *claim, uint32_t *row) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_row_hyp_native_oracle(d, hyp, claim, row);
    if (d->error.status == MM0_OK) {
        if (hyp >= d->nhyps) {
            mmk_decl_fail(d, MM0_REFUSED, "no such hypothesis");
        } else if (claim && !mmk_decl_owned(d, claim)) {
            /* MM0_FOREIGN */
        } else {
            rc_kh_lock();
            if (setjmp(rc_kh_jmp)) {
                mmk_decl_catch_jmp(d);
                rc_kh_finish_locked(true);
                rc_kh_unlock();
            } else {
                rc_kh_jmp_arm_locked();
                rc_kh_call_begin_locked();
                rc_kh_jmp_arm_locked();
                T *oc = claim ? rc_construct(C_oe_some, (T *[1]){claim->expr_val}) : rc_construct(C_oe_none, NULL);
                T *ra[3] = {d->hyps_val, mmk_nat(hyp), oc};
                T *rr = rc_call(C_sem_row_hyp, ra);
                if (!rr || RC_TAG_symbolic(rr) != C_srr_ok) {
                    mmk_set_err(&d->error, rr ? RC_KID_symbolic(rr, 0) : NULL, MM0_REFUSED, "hypothesis row failed", -1);
                } else {
                    T *deps = RC_KID_symbolic(rr, 1);
                    mmk_append_row(d, d->hyps[hyp], deps, row);
                }
                rc_kh_finish_locked(false);
                rc_kh_unlock();
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        uint32_t orow = 0u;
        Mm0Status ost = mm0_row_hyp_native_oracle(d->oracle_decl, hyp, mmk_map_oracle_node(claim), row ? &orow : NULL);
        mmk_diff_check_status(d, "mm0_row_hyp", d->error.status, ost);
    }
    return d->error.status;
}

Mm0Status mm0_row_conv(Mm0Decl *d, const Mm0Conv *conv, uint32_t parent, Mm0Node *claim,
                       uint32_t *row) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_row_conv_native_oracle(d, conv, parent, claim, row);
    Mm0Conv mapped = mmk_map_oracle_conv(d, conv);
    if (d->error.status == MM0_OK) {
        const Mm0SemConvRec *c = mmk_decl_issued(d, conv);
        if (!c) {
            /* refused by issued() */
        } else if (parent >= d->nrows) {
            mmk_decl_fail(d, MM0_MALFORMED, "parent row not checked earlier");
        } else if (claim && !mmk_decl_owned(d, claim)) {
            /* MM0_FOREIGN */
        } else {
            Mm0SemConvRec cv = *c;
            rc_kh_lock();
            if (setjmp(rc_kh_jmp)) {
                mmk_decl_catch_jmp(d);
                rc_kh_finish_locked(true);
                rc_kh_unlock();
            } else {
                rc_kh_jmp_arm_locked();
                rc_kh_call_begin_locked();
                rc_kh_jmp_arm_locked();
                T *oc = claim ? rc_construct(C_oe_some, (T *[1]){claim->expr_val}) : rc_construct(C_oe_none, NULL);
                T *ra[5] = {cv.left->expr_val, cv.right->expr_val,
                            d->rows[parent].node->expr_val, d->rows[parent].deps_val, oc};
                T *rr = rc_call(C_sem_row_conv_step, ra);
                if (!rr || RC_TAG_symbolic(rr) != C_srr_ok) {
                    mmk_set_err(&d->error, rr ? RC_KID_symbolic(rr, 0) : NULL, MM0_REFUSED,
                                "parent row does not prove the conversion's left side", -1);
                } else {
                    T *deps = RC_KID_symbolic(rr, 1);
                    mmk_append_row(d, cv.right, deps, row);
                }
                rc_kh_finish_locked(false);
                rc_kh_unlock();
            }
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        uint32_t orow = 0u;
        Mm0Status ost = mm0_row_conv_native_oracle(d->oracle_decl, conv ? &mapped : NULL, parent,
                                                   mmk_map_oracle_node(claim), row ? &orow : NULL);
        mmk_diff_check_status(d, "mm0_row_conv", d->error.status, ost);
    }
    return d->error.status;
}

Mm0Status mm0_row_thm(Mm0Decl *d, uint32_t thm, Mm0Node *const *args, uint32_t nargs,
                      const uint32_t *parents, uint32_t nparents, Mm0Node *claim, uint32_t *row) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_row_thm_native_oracle(d, thm, args, nargs, parents, nparents, claim, row);
    if (d->error.status == MM0_OK) {
        rc_kh_lock();
        if (setjmp(rc_kh_jmp)) {
            mmk_sem_budget_disarm();
            mmk_decl_catch_jmp(d);
            rc_kh_finish_locked(true);
            rc_kh_unlock();
        } else {
            rc_kh_jmp_arm_locked();
            Mm0CompiledThy *ct = mmk_thy_sync_locked(d->theory);
            rc_kh_call_begin_locked();
            rc_kh_jmp_arm_locked();
            if (mmk_decl_freeze_locked(d)) {
                if (thm >= d->theory->nthms) {
                    mmk_decl_fail(d, MM0_MALFORMED, "unknown theorem");
                } else {
                    const Mm0ThmDecl *t = &d->theory->thms[thm];
                    bool pre_ok = true;
                    if (nargs != t->nargs) {
                        mmk_decl_fail(d, MM0_REFUSED, "wrong number of arguments");
                        pre_ok = false;
                    } else if ((!args && nargs != 0u) || (!parents && nparents != 0u)) {
                        mmk_decl_fail(d, MM0_MALFORMED, "missing argument");
                        pre_ok = false;
                    } else if (!mmk_decl_steps(d, nargs)) {
                        pre_ok = false;
                    } else {
                        for (uint32_t i = 0; i < nargs; ++i) {
                            if (!args[i]) { mmk_decl_fail(d, MM0_MALFORMED, "missing argument"); pre_ok = false; break; }
                            if (!mmk_decl_owned(d, args[i])) { pre_ok = false; break; }
                        }
                    }
                    if (pre_ok) {
                        T *infos = mmk_build_arginfos_locked(args, nargs);
                        /* Check parent bounds after arg admissibility to match mm0_semantic.c precedence. */
                        bool bad_parent_idx = false;
                        if (nparents == t->nhyps) {
                            for (uint32_t h = 0; h < nparents; ++h)
                                if (parents[h] >= d->nrows) { bad_parent_idx = true; break; }
                        }
                        if (bad_parent_idx) {
                            T *kc = rc_table_get(ct->kt, mmk_nat(thm));
                            T *ke = mmk_cell_kid(kc, 0);
                            T *formals = RC_KID_intern(ke, 0);
                            T *ca[2] = {formals, infos};
                            T *sadr = rc_call(C_sem_check_admissible_infos, ca);
                            if (!sadr || RC_TAG_symbolic(sadr) != C_sadr_ok)
                                mmk_set_err(&d->error, sadr ? RC_KID_symbolic(sadr, 0) : NULL, MM0_REFUSED, "inadmissible arguments", -1);
                            else
                                mmk_decl_fail(d, MM0_MALFORMED, "parent row not checked earlier");
                        } else if (nparents != t->nhyps) {
                            /* Let sem.row-thm-step check args/DV first, then refuse nparents mismatch. */
                            T *pconcls = rc_construct(C_es_nil, NULL);
                            if (t->nhyps == 0u) {
                                T *de = rc_construct(C_e_var, (T *[1]){mmk_nat(0)});
                                pconcls = rc_construct(C_es_cons, (T *[2]){de, pconcls});
                            }
                            T *oc = rc_construct(C_oe_none, NULL);
                            T *ra[6] = {ct->kt, mmk_nat(thm), infos, pconcls, RC_NUL_symbolic(C_ns_nil), oc};
                            T *rr = rc_call(C_sem_row_thm_step, ra);
                            T *ek = rr ? RC_KID_symbolic(rr, 0) : NULL;
                            if (ek && RC_TAG_symbolic(ek) == C_err_sem_arity)
                                mmk_decl_fail(d, MM0_REFUSED, "wrong number of hypotheses");
                            else
                                mmk_set_err(&d->error, ek, MM0_REFUSED, "wrong number of hypotheses", -1);
                        } else if (claim && !mmk_decl_owned(d, claim)) {
                            /* Check args/hyps first? mm0_semantic.c checks claim in add_row (last).
                             * Actually wait: if claim is foreign, check args first or fail foreign here.
                             * Let's run sem.row-thm-step with oe.none first so arg/hyp refusal wins! */
                            T *pconcls = rc_construct(C_es_nil, NULL);
                            T *pdeps = RC_NUL_symbolic(C_ns_nil);
                            for (uint32_t h = nparents; h-- > 0;) {
                                pconcls = rc_construct(C_es_cons, (T *[2]){d->rows[parents[h]].node->expr_val, pconcls});
                                pdeps = rc_call(C_deps_union, (T *[2]){d->rows[parents[h]].deps_val, pdeps});
                            }
                            /* Clear foreign error temporarily to let arg/hyp errors run first, matching add_row order. */
                            d->error = (Mm0Error){.status = MM0_OK, .offset = -1};
                            mmk_sem_budget_arm(&d->steps);
                            T *ra[6] = {ct->kt, mmk_nat(thm), infos, pconcls, pdeps, rc_construct(C_oe_none, NULL)};
                            T *rr = rc_call(C_sem_row_thm_step, ra);
                            mmk_sem_budget_disarm();
                            if (!rr || RC_TAG_symbolic(rr) != C_srr_ok)
                                mmk_set_err(&d->error, rr ? RC_KID_symbolic(rr, 0) : NULL, MM0_REFUSED, "theorem row failed", -1);
                            else
                                mmk_decl_fail(d, MM0_FOREIGN, "an expression of another builder");
                        } else {
                            T *pconcls = rc_construct(C_es_nil, NULL);
                            T *pdeps = RC_NUL_symbolic(C_ns_nil);
                            for (uint32_t h = nparents; h-- > 0;) {
                                pconcls = rc_construct(C_es_cons, (T *[2]){d->rows[parents[h]].node->expr_val, pconcls});
                                pdeps = rc_call(C_deps_union, (T *[2]){d->rows[parents[h]].deps_val, pdeps});
                            }
                            T *oc = claim ? rc_construct(C_oe_some, (T *[1]){claim->expr_val}) : rc_construct(C_oe_none, NULL);
                            mmk_sem_budget_arm(&d->steps);
                            T *ra[6] = {ct->kt, mmk_nat(thm), infos, pconcls, pdeps, oc};
                            T *rr = rc_call(C_sem_row_thm_step, ra);
                            mmk_sem_budget_disarm();
                            if (!rr || RC_TAG_symbolic(rr) != C_srr_ok) {
                                mmk_set_err(&d->error, rr ? RC_KID_symbolic(rr, 0) : NULL, MM0_REFUSED, "theorem row failed", -1);
                            } else {
                                T *ce = RC_KID_symbolic(rr, 0);
                                T *rdeps = RC_KID_symbolic(rr, 1);
                                uint64_t inst_steps = 0u;
                                if (thm < ct->cap_thm_cost) {
                                    for (uint32_t h = 0; h < ct->thm_costs[thm].nhyps; ++h)
                                        inst_steps += ct->thm_costs[thm].hyp_nonvar[h];
                                    inst_steps += ct->thm_costs[thm].concl_nonvar;
                                }
                                if (mmk_decl_steps(d, inst_steps)) {
                                    Mm0Node *cn = mmk_materialize_expr_locked(d, ce);
                                    if (cn) mmk_append_row(d, cn, rdeps, row);
                                }
                            }
                        }
                    }
                }
            }
            rc_kh_finish_locked(false);
            rc_kh_unlock();
        }
    }
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP)) {
        Mm0Node *small[8];
        Mm0Node **oargs = NULL;
        if (args && nargs > 0u) {
            oargs = nargs <= 8u ? small : (Mm0Node **)malloc((size_t)nargs * sizeof *oargs);
            if (!oargs) { mmk_diff_desync(d, CETTA_CHECK_POINT_KERNEL_MM0_STEP); return d->error.status; }
            for (uint32_t i = 0; i < nargs; ++i) oargs[i] = mmk_map_oracle_node(args[i]);
        }
        uint32_t orow = 0u;
        Mm0Status ost = mm0_row_thm_native_oracle(d->oracle_decl, thm, oargs, nargs, parents, nparents,
                                                  mmk_map_oracle_node(claim), row ? &orow : NULL);
        if (oargs && oargs != small) free(oargs);
        mmk_diff_check_status(d, "mm0_row_thm", d->error.status, ost);
        if (d->error.status == MM0_OK && ost == MM0_OK && d->nrows > 0u) {
            Mm0Node *cn = d->rows[d->nrows - 1u].node;
            if (cn && !cn->oracle_node)
                cn->oracle_node = mm0_row_concl_native_oracle(d->oracle_decl, (uint32_t)(d->nrows - 1u));
        }
    }
    return d->error.status;
}

Mm0Node *mm0_row_concl(const Mm0Decl *d, uint32_t row) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_row_concl_native_oracle(d, row);
    return row < d->nrows ? d->rows[row].node : NULL;
}

/* ── Pure Atomic Admission: finish_term / finish_def / finish_axiom / finish_theorem */

static bool mmk_finish_term_compiled(Mm0Decl *d, const char *name, uint32_t ret_sort,
                                     const uint32_t *ret_deps, uint32_t nret_deps,
                                     Mm0Node *body, uint32_t *index) {
    if (d->error.status != MM0_OK) return false;
    Mm0Theory *th = d->theory;
    uint32_t existing;
    if (name && mm0_names_get(&th->term_names, name, strlen(name), &existing))
        return mmk_decl_fail(d, MM0_REFUSED, "duplicate name");
    if (body && !mmk_decl_owned(d, body)) return false;
    if (!body && d->nbinders != d->nordinary) {
        /* Check ret_sort/ret_deps refusal before dummy shape check, matching mm0_semantic.c:891-905. */
        if (ret_sort >= th->nsorts) return mmk_decl_fail(d, MM0_REFUSED, "unknown sort");
        if (th->sorts[ret_sort].mods & MM0_SORT_PURE) return mmk_decl_fail(d, MM0_REFUSED, "term in pure sort");
        for (uint32_t i = 0; i < nret_deps; ++i)
            if (ret_deps[i] >= d->nordinary || !d->binders[ret_deps[i]].bound)
                return mmk_decl_fail(d, MM0_REFUSED, "expecting bound variable");
        return mmk_decl_fail(d, MM0_MALFORMED, "dummies belong to definitions");
    }

    Mm0ArenaMark mark = mm0_arena_mark(&th->arena);
    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        mmk_sem_budget_disarm();
        Mm0CompiledThy *ct = (Mm0CompiledThy *)th->compiled;
        if (ct) { ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0; }
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
        mmk_decl_catch_jmp(d);
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        mm0_arena_reset(&th->arena, mark);
        return false;
    }
    rc_kh_jmp_arm_locked();
    Mm0CompiledThy *ct = mmk_thy_sync_locked(th);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    if (!mmk_decl_freeze_locked(d)) {
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }

    T *rdeps_val = mmk_deps_from_positions(ret_deps, nret_deps, d->nordinary);
    /* Validate header (and for def, body typing & FV) BEFORE charging copy_expr steps. */
    T *hdr_a[4] = {ct->st, d->ord_ctx_val, mmk_nat(ret_sort), rdeps_val};
    T *hdr = rc_call(C_sem_check_term_hdr, hdr_a);
    if (!hdr || RC_TAG_symbolic(hdr) != C_bres_ok) {
        mmk_set_err(&d->error, hdr ? RC_KID_symbolic(hdr, 0) : NULL, MM0_REFUSED, "invalid term header", -1);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    if (body) {
        if (body->sort != ret_sort) {
            mmk_decl_fail(d, MM0_REFUSED, "type mismatch");
            rc_kh_finish_locked(false);
            rc_kh_unlock();
            return false;
        }
        if (!mmk_charge_distinct_nodes(d, body)) {
            rc_kh_finish_locked(false);
            rc_kh_unlock();
            return false;
        }
    }

    /* Run compiled pure admission (mutates ct->tt ONLY if all checks including FV succeed!). */
    T *thy = rc_mk4(C_thy, ct->st, ct->tt, ct->kt, ct->ht);
    T *admit_res;
    mmk_sem_budget_arm(&d->steps);
    if (body) {
        T *da[7] = {thy, d->ord_ctx_val, mmk_nat(ret_sort), rdeps_val, d->dummies_val,
                    body->expr_val, mmk_bool(name == NULL)};
        admit_res = rc_call(C_sem_admit_def, da);
    } else {
        T *ta[5] = {thy, d->ord_ctx_val, mmk_nat(ret_sort), rdeps_val, mmk_bool(name == NULL)};
        admit_res = rc_call(C_sem_admit_term, ta);
    }
    mmk_sem_budget_disarm();
    if (!admit_res || RC_TAG_symbolic(admit_res) != C_tres_ok) {
        mmk_set_err(&d->error, admit_res ? RC_KID_symbolic(admit_res, 0) : NULL, MM0_REFUSED, "term/def refused", -1);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    T *new_tt = RC_KID_symbolic(RC_KID_symbolic(admit_res, 0), 1);

    /* Copy declaration payload into Mm0Theory; if LIMIT/INTERRUPTED/NOMEM occurs,
     * rollback Mm0Theory AND invalidate ct->warm so Thy remains atomic! */
    Mm0TermDecl t = {.nargs = d->nordinary, .ret_sort = ret_sort};
    const char **names = NULL;
    bool ok = mmk_build_theory_binders(d, d->nordinary, &t.args, &t.nbound, &t.depw, &names);
    if (ok) {
        t.ret_deps = (uint64_t *)mm0_arena_alloc(&th->arena, (size_t)t.depw * sizeof *t.ret_deps);
        ok = t.ret_deps != NULL || mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
    }
    if (ok) {
        memset(t.ret_deps, 0, (size_t)t.depw * sizeof *t.ret_deps);
        for (uint32_t i = 0; i < nret_deps; ++i) {
            uint32_t ord = t.args[ret_deps[i]].ordinal;
            t.ret_deps[ord / 64u] |= UINT64_C(1) << (ord % 64u);
        }
    }
    t.var_names = names;
    uint32_t bcost = 0u;
    if (ok && body) {
        t.flags = MM0_DECL_DEF;
        t.ndummies = (uint32_t)(d->nbinders - d->nordinary);
        if (t.ndummies) {
            t.dummy_sorts = (uint32_t *)mm0_arena_alloc(&th->arena, (size_t)t.ndummies * sizeof *t.dummy_sorts);
            const char **all = (const char **)mm0_arena_alloc(&th->arena, d->nbinders * sizeof *all);
            ok = (t.dummy_sorts && all) || mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
            for (uint32_t k = 0; ok && k < t.ndummies; ++k) t.dummy_sorts[k] = d->binders[t.nargs + k].sort;
            for (size_t i = 0; ok && i < d->nbinders; ++i) {
                all[i] = i < t.nargs ? names[i] : NULL;
                if (i >= t.nargs && d->binders[i].name &&
                    !(all[i] = mm0_arena_strndup(&th->arena, d->binders[i].name, strlen(d->binders[i].name))))
                    ok = mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
            }
            if (ok) t.var_names = all;
        }
        Mm0CopySlot *memo = NULL;
        size_t cap = 0u, count = 0u;
        if (ok) ok = (t.body = mmk_copy_node_to_theory(d, body, &memo, &cap, &count)) != NULL;
        if (ok) {
            for (size_t i = 0; i < cap; ++i)
                if (memo[i].key && !memo[i].key->var) ++bcost;
        }
        free(memo);
    }
    if (ok && name && !(t.name = mm0_arena_strndup(&th->arena, name, strlen(name))))
        ok = mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
    if (ok && !name) t.flags |= MM0_DECL_LOCAL;
    if (ok && !mmk_ensure_term_cost(ct, th->nterms))
        ok = mmk_decl_fail(d, MM0_NOMEM, "theory allocation");
    if (ok && !mm0_theory_push_term(th, &t))
        ok = mmk_decl_fail(d, MM0_NOMEM, "theory allocation");
    if (!ok) {
        /* Rollback both Mm0Theory AND warm Thy cache atomically! */
        mm0_arena_reset(&th->arena, mark);
        ct->warm = false;
        ct->st = ct->tt = ct->kt = NULL;
        ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    ct->term_body_nonvar[th->nterms - 1u] = bcost;
    ct->tt = new_tt;
    ct->synced_terms = th->nterms;
    if (index) *index = (uint32_t)(th->nterms - 1u);
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return true;
}

Mm0Status mm0_decl_finish_term(Mm0Decl *d, const char *name, uint32_t ret_sort,
                               const uint32_t *ret_deps, uint32_t nret_deps, uint32_t *index) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_finish_term_native_oracle(d, name, ret_sort, ret_deps, nret_deps, index);
    mmk_finish_term_compiled(d, name, ret_sort, ret_deps, nret_deps, NULL, index);
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_FINISH)) {
        uint32_t oidx = 0u;
        Mm0Status ost = mm0_decl_finish_term_native_oracle(d->oracle_decl, name, ret_sort, ret_deps, nret_deps, index ? &oidx : NULL);
        mmk_diff_check_finish(d, "mm0_decl_finish_term", ost);
    }
    return d->error.status;
}

Mm0Status mm0_decl_finish_def(Mm0Decl *d, const char *name, uint32_t ret_sort,
                              const uint32_t *ret_deps, uint32_t nret_deps, Mm0Node *body,
                              uint32_t *index) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_finish_def_native_oracle(d, name, ret_sort, ret_deps, nret_deps, body, index);
    if (!body) mmk_decl_fail(d, MM0_MALFORMED, "missing definition body");
    else mmk_finish_term_compiled(d, name, ret_sort, ret_deps, nret_deps, body, index);
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_FINISH)) {
        uint32_t oidx = 0u;
        Mm0Status ost = mm0_decl_finish_def_native_oracle(d->oracle_decl, name, ret_sort, ret_deps, nret_deps,
                                                          mmk_map_oracle_node(body), index ? &oidx : NULL);
        mmk_diff_check_finish(d, "mm0_decl_finish_def", ost);
    }
    return d->error.status;
}

static bool mmk_finish_assertion_compiled(Mm0Decl *d, const char *name, bool axiom,
                                          uint32_t root, uint32_t *index) {
    if (d->error.status != MM0_OK) return false;
    Mm0Theory *th = d->theory;
    if (!d->concl) return mmk_decl_fail(d, MM0_MALFORMED, "missing conclusion");
    uint32_t existing;
    if (name && mm0_names_get(&th->thm_names, name, strlen(name), &existing))
        return mmk_decl_fail(d, MM0_REFUSED, "duplicate name");
    if (axiom) {
        if (d->nbinders != d->nordinary) return mmk_decl_fail(d, MM0_MALFORMED, "axioms have no proof dummies");
        if (d->nrows != 0u) return mmk_decl_fail(d, MM0_MALFORMED, "axioms have no proof");
    } else {
        if (root >= d->nrows) return mmk_decl_fail(d, MM0_MALFORMED, "the proof's root row is missing");
        if (d->rows[root].node != d->concl)
            return mmk_decl_fail(d, MM0_REFUSED, "the proof does not conclude the statement");
    }

    Mm0ArenaMark mark = mm0_arena_mark(&th->arena);
    rc_kh_lock();
    if (setjmp(rc_kh_jmp)) {
        Mm0CompiledThy *ct = (Mm0CompiledThy *)th->compiled;
        if (ct) { ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0; }
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
        mmk_decl_catch_jmp(d);
        rc_kh_finish_locked(true);
        rc_kh_unlock();
        mm0_arena_reset(&th->arena, mark);
        return false;
    }
    rc_kh_jmp_arm_locked();
    Mm0CompiledThy *ct = mmk_thy_sync_locked(th);
    rc_kh_call_begin_locked();
    rc_kh_jmp_arm_locked();
    if (!mmk_decl_freeze_locked(d)) {
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }

    /* Copy statement into Mm0Theory BEFORE mutating Thy so budget exhaustion leaves Thy untouched. */
    Mm0ThmDecl t = {.nargs = d->nordinary, .nhyps = (uint32_t)d->nhyps,
                    .flags = (uint8_t)(axiom ? MM0_DECL_AXIOM : 0u)};
    bool ok = mmk_build_theory_binders(d, d->nordinary, &t.args, &t.nbound, &t.depw, &t.var_names);
    Mm0CopySlot *memo = NULL;
    size_t cap = 0u, count = 0u;
    if (ok && d->nhyps) {
        t.hyps = (Mm0Expr **)mm0_arena_alloc(&th->arena, d->nhyps * sizeof *t.hyps);
        ok = t.hyps != NULL || mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
        for (size_t i = 0; ok && i < d->nhyps; ++i)
            ok = (t.hyps[i] = mmk_copy_node_to_theory(d, d->hyps[i], &memo, &cap, &count)) != NULL;
    }
    if (ok) ok = (t.concl = mmk_copy_node_to_theory(d, d->concl, &memo, &cap, &count)) != NULL;
    free(memo);
    if (ok && name && !(t.name = mm0_arena_strndup(&th->arena, name, strlen(name))))
        ok = mmk_decl_fail(d, MM0_NOMEM, "statement allocation");
    if (ok && !name) t.flags |= MM0_DECL_LOCAL;
    if (!ok) {
        mm0_arena_reset(&th->arena, mark);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }

    /* Commit via compiled pure admission over Thy! */
    T *thy = rc_mk4(C_thy, ct->st, ct->tt, ct->kt, ct->ht);
    T *admit_res;
    if (axiom) {
        T *aa[5] = {thy, d->ord_ctx_val, d->hyps_val, d->concl->expr_val, mmk_bool(name == NULL)};
        admit_res = rc_call(C_sem_admit_axiom_checked, aa);
    } else {
        T *ta[8] = {thy, d->ord_ctx_val, d->hyps_val, d->concl->expr_val, d->dummies_val,
                    d->rows[root].node->expr_val, d->rows[root].deps_val, mmk_bool(name == NULL)};
        admit_res = rc_call(C_sem_admit_thm_checked, ta);
    }
    if (!admit_res || RC_TAG_symbolic(admit_res) != C_tres_ok) {
        mm0_arena_reset(&th->arena, mark);
        mmk_set_err(&d->error, admit_res ? RC_KID_symbolic(admit_res, 0) : NULL, MM0_REFUSED, "assertion refused", -1);
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    T *new_kt = RC_KID_symbolic(RC_KID_symbolic(admit_res, 0), 2);

    /* Compute cached hyp/concl non-var node counts for future mm0_row_thm calls. */
    size_t tidx = th->nthms;
    if (!mmk_ensure_thm_cost(ct, tidx)) {
        mm0_arena_reset(&th->arena, mark);
        ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
        mmk_decl_fail(d, MM0_NOMEM, "theory allocation");
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    uint32_t *hcosts = NULL;
    if (t.nhyps) {
        hcosts = (uint32_t *)calloc(t.nhyps, sizeof(uint32_t));
        if (!hcosts) {
            mm0_arena_reset(&th->arena, mark);
            ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
            mmk_retain_active_tables_locked(NULL, NULL, NULL);
            mmk_decl_fail(d, MM0_NOMEM, "theory allocation");
            rc_kh_finish_locked(false);
            rc_kh_unlock();
            return false;
        }
        mmk_scratch_track(hcosts);
        for (uint32_t h = 0; h < t.nhyps; ++h)
            (void)mmk_expr_from_theory_expr(t.hyps[h], &hcosts[h]);
    }
    uint32_t ccost = 0u;
    (void)mmk_expr_from_theory_expr(t.concl, &ccost);
    if (!mm0_theory_push_thm(th, &t)) {
        mmk_scratch_free(hcosts);
        mm0_arena_reset(&th->arena, mark);
        ct->warm = false; ct->st = ct->tt = ct->kt = NULL; ct->synced_sorts = ct->synced_terms = ct->synced_thms = 0;
        mmk_retain_active_tables_locked(NULL, NULL, NULL);
        mmk_decl_fail(d, MM0_NOMEM, "theory allocation");
        rc_kh_finish_locked(false);
        rc_kh_unlock();
        return false;
    }
    /* Ownership of hcosts transfers to ct->thm_costs[tidx]; untrack without freeing. */
    mmk_scratch_untrack(hcosts);
    free(ct->thm_costs[tidx].hyp_nonvar);
    ct->thm_costs[tidx].hyp_nonvar = hcosts;
    ct->thm_costs[tidx].nhyps = t.nhyps;
    ct->thm_costs[tidx].concl_nonvar = ccost;
    ct->kt = new_kt;
    ct->synced_thms = th->nthms;
    if (index) *index = (uint32_t)tidx;
    rc_kh_finish_locked(false);
    rc_kh_unlock();
    return true;
}

Mm0Status mm0_decl_finish_axiom(Mm0Decl *d, const char *name, uint32_t *index) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_finish_axiom_native_oracle(d, name, index);
    mmk_finish_assertion_compiled(d, name, true, 0u, index);
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_FINISH)) {
        uint32_t oidx = 0u;
        Mm0Status ost = mm0_decl_finish_axiom_native_oracle(d->oracle_decl, name, index ? &oidx : NULL);
        mmk_diff_check_finish(d, "mm0_decl_finish_axiom", ost);
    }
    return d->error.status;
}

Mm0Status mm0_decl_finish_theorem(Mm0Decl *d, const char *name, uint32_t root, uint32_t *index) {
    if (mm0_resolve_mode() == RC_KERNEL_NATIVE_ORACLE)
        return mm0_decl_finish_theorem_native_oracle(d, name, root, index);
    mmk_finish_assertion_compiled(d, name, false, root, index);
    if (mmk_diff_runs(d, CETTA_CHECK_POINT_KERNEL_MM0_FINISH)) {
        uint32_t oidx = 0u;
        Mm0Status ost = mm0_decl_finish_theorem_native_oracle(d->oracle_decl, name, root, index ? &oidx : NULL);
        mmk_diff_check_finish(d, "mm0_decl_finish_theorem", ost);
    }
    return d->error.status;
}
