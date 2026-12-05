/* mm0_spec_compiled.c - thin host adapter driving rulec-compiled MM0Spec.module
 * for .mm0 specification reading, dispatching on the entry kernel.mm0 of checked
 * execution (reference: compiled, the default; checked; fast) against mm0_spec.c
 * (*_native_oracle).
 *
 * Included at the end of native/mm0/mm0_spec_instance.c.
 */
#include "mm0_internal.h"
#include "mm0_kernel.h"

#include <pthread.h>
#include <setjmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ── synchronization, OOM/refinement trap, and longjmp-safe scratch ───── */

static pthread_mutex_t g_mms_lock = PTHREAD_MUTEX_INITIALIZER;
static bool g_mms_inited = false;
static jmp_buf g_mms_jmp;
static bool g_mms_jmp_active = false;
static const char *g_mms_fail_msg = NULL;

static void *g_mms_scratch[4];
static void mms_scratch_clear(void) {
    for (int i = 0; i < 4; ++i) {
        free(g_mms_scratch[i]);
        g_mms_scratch[i] = NULL;
    }
}
static int mms_scratch_track(void *p) {
    if (!p) return -1;
    for (int i = 0; i < 4; ++i) {
        if (!g_mms_scratch[i]) { g_mms_scratch[i] = p; return i; }
    }
    return -1;
}
static void mms_scratch_set(int slot, void *p) {
    if (slot >= 0 && slot < 4) g_mms_scratch[slot] = p;
}
static void mms_scratch_release(int slot) {
    if (slot >= 0 && slot < 4) {
        free(g_mms_scratch[slot]);
        g_mms_scratch[slot] = NULL;
    }
}

static _Noreturn void mms_on_fail(const char *what) {
    g_mms_fail_msg = what;
    if (g_mms_jmp_active)
        longjmp(g_mms_jmp, 1);
    abort();
}

struct Mm0Spec {
    RcKernelMode mode;
    Mm0Spec *oracle;        /* non-NULL in native-oracle and diff modes */
    Mm0Steps oracle_steps;  /* independent unlimited steps for diff oracle */
    bool lock_held;
    const char *text;
    size_t len;
    Mm0Steps *steps;
    char *name_buf;         /* flat per-statement name buffer (avoids 64 KiB arena chunk) */
    size_t name_cap;
    const char **var_buf;
    size_t var_cap;
    bool oom;               /* sticky OOM from release GC */
    bool diff_desynced;     /* diff: a step either reader could not finish; not compared again */
    T *state;               /* SpecState value inside MM0Spec.module */
};

/* ── error mapping (1-to-1 with SpecErr constructors in MM0Spec.module) ─ */

static void mms_map_error(int err_tag, Mm0Status *st_out, const char **reason_out) {
    switch (err_tag) {
    case C_err_nul:                    *st_out = MM0_MALFORMED;   *reason_out = "Null character in input"; return;
    case C_err_bad_ws:                 *st_out = MM0_MALFORMED;   *reason_out = "forbidden whitespace character in input"; return;
    case C_err_bad_utf8:               *st_out = MM0_MALFORMED;   *reason_out = "invalid UTF-8 in input"; return;
    case C_err_parser_state:           *st_out = MM0_MALFORMED;   *reason_out = "parser state"; return;
    case C_err_unsupported_io:         *st_out = MM0_UNSUPPORTED; *reason_out = "input and output statements are not supported"; return;
    case C_err_unsupported_import:     *st_out = MM0_UNSUPPORTED; *reason_out = "import statements are not supported"; return;
    case C_err_sort_mod_order:         *st_out = MM0_REFUSED;     *reason_out = "sort modifiers out of order or repeated"; return;
    case C_err_mods_unexpected:        *st_out = MM0_REFUSED;     *reason_out = "modifiers not expected at this position"; return;
    case C_err_sort_mods_mismatch:     *st_out = MM0_REFUSED;     *reason_out = "sort modifiers do not match"; return;
    case C_err_dup_sort:               *st_out = MM0_REFUSED;     *reason_out = "duplicate sort name"; return;
    case C_err_dup_term:               *st_out = MM0_REFUSED;     *reason_out = "duplicate term/def name"; return;
    case C_err_dup_thm:                *st_out = MM0_REFUSED;     *reason_out = "duplicate theorem name"; return;
    case C_err_expect_sort_decl:       *st_out = MM0_REFUSED;     *reason_out = "expecting a sort"; return;
    case C_err_expect_term_decl:       *st_out = MM0_REFUSED;     *reason_out = "expecting a term/def"; return;
    case C_err_expect_term_kind:       *st_out = MM0_REFUSED;     *reason_out = "expecting a term"; return;
    case C_err_expect_def_kind:        *st_out = MM0_REFUSED;     *reason_out = "expecting a def"; return;
    case C_err_expect_axiom_decl:      *st_out = MM0_REFUSED;     *reason_out = "expecting an axiom"; return;
    case C_err_expect_thm_decl:        *st_out = MM0_REFUSED;     *reason_out = "expecting a theorem"; return;
    case C_err_invalid_cmd:            *st_out = MM0_REFUSED;     *reason_out = "invalid command keyword"; return;
    case C_err_leading_zero:           *st_out = MM0_REFUSED;     *reason_out = "leading zero in number"; return;
    case C_err_invalid_num:            *st_out = MM0_REFUSED;     *reason_out = "invalid number"; return;
    case C_err_num_range:              *st_out = MM0_REFUSED;     *reason_out = "number out of range"; return;
    case C_err_expect_prec:            *st_out = MM0_REFUSED;     *reason_out = "expected a number or 'max'"; return;
    case C_err_delim_ident:            *st_out = MM0_REFUSED;     *reason_out = "delimiter must not be an identifier character"; return;
    case C_err_delim_multi:            *st_out = MM0_REFUSED;     *reason_out = "multi-character delimiters not supported"; return;
    case C_err_paren_tok:              *st_out = MM0_REFUSED;     *reason_out = "parentheses are not valid tokens"; return;
    case C_err_prec_mismatch:          *st_out = MM0_REFUSED;     *reason_out = "precedence mismatch"; return;
    case C_err_prec_range:             *st_out = MM0_REFUSED;     *reason_out = "precedence out of range"; return;
    case C_err_prec_assoc:             *st_out = MM0_REFUSED;     *reason_out = "precedence level is both left and right assoc"; return;
    case C_err_prefix_twice:           *st_out = MM0_REFUSED;     *reason_out = "token already has a prefix notation"; return;
    case C_err_infix_twice:            *st_out = MM0_REFUSED;     *reason_out = "token already has an infix notation"; return;
    case C_err_tok_role:               *st_out = MM0_REFUSED;     *reason_out = "token role conflict between prefix/notation head and infix/infixy"; return;
    case C_err_lhs_prec:               *st_out = MM0_REFUSED;     *reason_out = "expecting infix left operand, precedence mismatch"; return;
    case C_err_infix_binary:           *st_out = MM0_REFUSED;     *reason_out = "expected a binary operator"; return;
    case C_err_coe_unary:              *st_out = MM0_REFUSED;     *reason_out = "expected a unary operator"; return;
    case C_err_coe_type:               *st_out = MM0_REFUSED;     *reason_out = "coercion type mismatch"; return;
    case C_err_coe_cycle:              *st_out = MM0_REFUSED;     *reason_out = "coercion cycle detected"; return;
    case C_err_coe_diamond:            *st_out = MM0_REFUSED;     *reason_out = "coercion diamond detected"; return;
    case C_err_coe_provable:           *st_out = MM0_REFUSED;     *reason_out = "coercion diamond to provable detected"; return;
    case C_err_nota_var_twice:         *st_out = MM0_REFUSED;     *reason_out = "notation variable used twice"; return;
    case C_err_nota_var_unused:        *st_out = MM0_REFUSED;     *reason_out = "notation does not use every variable"; return;
    case C_err_shadowing:              *st_out = MM0_REFUSED;     *reason_out = "variable shadowing is not allowed"; return;
    case C_err_dummy_only_def:         *st_out = MM0_REFUSED;     *reason_out = "dummies are only allowed in defs"; return;
    case C_err_hyp_only_thm:           *st_out = MM0_REFUSED;     *reason_out = "hypotheses are only allowed in axioms/theorems"; return;
    case C_err_hyp_regular_only:       *st_out = MM0_REFUSED;     *reason_out = "hypotheses are only allowed in regular binders"; return;
    case C_err_hyp_after_vars:         *st_out = MM0_REFUSED;     *reason_out = "hypotheses must follow variables"; return;
    case C_err_bound_deps:             *st_out = MM0_REFUSED;     *reason_out = "bound variables should not have dependencies"; return;
    case C_err_dummy_deps:             *st_out = MM0_REFUSED;     *reason_out = "dummies should not have dependencies"; return;
    case C_err_var_type_mismatch:      *st_out = MM0_REFUSED;     *reason_out = "variable type does not match theorem"; return;
    case C_err_ret_type_mismatch:      *st_out = MM0_REFUSED;     *reason_out = "return type does not match theorem"; return;
    case C_err_thm_ret_stmt:           *st_out = MM0_REFUSED;     *reason_out = "the return type of a theorem should end be a statement"; return;
    case C_err_arg_count:              *st_out = MM0_REFUSED;     *reason_out = "incorrect number of arguments"; return;
    case C_err_too_many_args:          *st_out = MM0_REFUSED;     *reason_out = "too many arguments"; return;
    case C_err_expect_ident:           *st_out = MM0_REFUSED;     *reason_out = "expecting identifier"; return;
    case C_err_expect_named_ident:     *st_out = MM0_REFUSED;     *reason_out = "expecting an identifier, not '_'"; return;
    case C_err_expect_sort:            *st_out = MM0_REFUSED;     *reason_out = "expecting sort"; return;
    case C_err_unknown_term:           *st_out = MM0_REFUSED;     *reason_out = "unknown term"; return;
    case C_err_expect_var:             *st_out = MM0_REFUSED;     *reason_out = "expecting variable"; return;
    case C_err_expect_bound_var:       *st_out = MM0_REFUSED;     *reason_out = "expecting bound variable"; return;
    case C_err_expect_colon:           *st_out = MM0_REFUSED;     *reason_out = "expecting ':'"; return;
    case C_err_expect_semi:            *st_out = MM0_REFUSED;     *reason_out = "expecting ';'"; return;
    case C_err_expect_dollar:          *st_out = MM0_REFUSED;     *reason_out = "expecting '$'"; return;
    case C_err_expect_eq:              *st_out = MM0_REFUSED;     *reason_out = "expecting '='"; return;
    case C_err_expect_lparen:          *st_out = MM0_REFUSED;     *reason_out = "expecting '('"; return;
    case C_err_expect_rparen:          *st_out = MM0_REFUSED;     *reason_out = "expecting ')'"; return;
    case C_err_expect_gt:              *st_out = MM0_REFUSED;     *reason_out = "expecting '>'"; return;
    case C_err_expect_prec_kw:         *st_out = MM0_REFUSED;     *reason_out = "expecting 'prec'"; return;
    case C_err_expect_tok_char:        *st_out = MM0_REFUSED;     *reason_out = "expecting token character"; return;
    case C_err_expect_tok:             *st_out = MM0_REFUSED;     *reason_out = "expecting token"; return;
    case C_err_prefix_prec:            *st_out = MM0_REFUSED;     *reason_out = "expecting prefix expression, precedence mismatch"; return;
    case C_err_unrec_tok:              *st_out = MM0_REFUSED;     *reason_out = "expecting prefix expression, unrecognized token"; return;
    case C_err_app_prec:               *st_out = MM0_REFUSED;     *reason_out = "unexpected application at this precedence"; return;
    case C_err_nota_tok:               *st_out = MM0_REFUSED;     *reason_out = "expecting notation token"; return;
    case C_err_type_mismatch:          *st_out = MM0_REFUSED;     *reason_out = "type mismatch"; return;
    case C_err_unify_hyp_unfinished:   *st_out = MM0_REFUSED;     *reason_out = "unfinished hypothesis stack"; return;
    case C_err_unify_stack_unfinished: *st_out = MM0_REFUSED;     *reason_out = "unfinished unify stack"; return;
    case C_err_unify_bad_ref:          *st_out = MM0_REFUSED;     *reason_out = "bad ref step"; return;
    case C_err_unify_underflow:        *st_out = MM0_REFUSED;     *reason_out = "unify stack underflow"; return;
    case C_err_unify_store_type:       *st_out = MM0_REFUSED;     *reason_out = "store type error"; return;
    case C_err_unify_term:             *st_out = MM0_REFUSED;     *reason_out = "unify failure at term"; return;
    case C_err_unify_expect_dummy:     *st_out = MM0_REFUSED;     *reason_out = "expected a dummy"; return;
    case C_err_unify_dummy_sort:       *st_out = MM0_REFUSED;     *reason_out = "unify failure at dummy"; return;
    case C_err_unify_dummy_dup:        *st_out = MM0_REFUSED;     *reason_out = "dummy matched more than once"; return;
    case C_err_unify_hyp_num:          *st_out = MM0_REFUSED;     *reason_out = "hypothesis number mismatch"; return;
    case C_err_unify_expr_mismatch:    *st_out = MM0_REFUSED;     *reason_out = "expression mismatch"; return;
    case C_err_unify_unknown_op:       *st_out = MM0_REFUSED;     *reason_out = "unknown opcode in statement"; return;
    default:                           *st_out = MM0_REFUSED;     *reason_out = "specification error"; return;
    }
}

static Mm0Status mms_set_error_at(const Mm0Spec *s, Mm0Error *error, Mm0Status status,
                                  const char *reason, T *at_bytes) {
    if (error && error->status == MM0_OK) {
        error->status = status;
        error->reason = reason;
        size_t rem = at_bytes ? rc_sl_length(at_bytes) : 0;
        size_t pos = rem <= s->len ? s->len - rem : s->len;
        uint32_t line = 1, col = 1;
        for (size_t i = 0; i < pos && i < s->len; ++i) {
            if (s->text[i] == '\n') { ++line; col = 1; }
            else ++col;
        }
        error->line = line;
        error->column = col;
    }
    return error ? error->status : status;
}

static Mm0Status mms_check_step(Mm0Spec *s, Mm0Error *error) {
    if (s->oom || !s->state) {
        if (error && error->status == MM0_OK) {
            error->status = MM0_NOMEM;
            error->reason = "specification allocation";
        }
        return error ? error->status : MM0_NOMEM;
    }
    if (!s->steps) return MM0_OK;
    Mm0Status st = mm0_step(s->steps);
    if (st == MM0_OK) return MM0_OK;
    const char *msg = st == MM0_LIMIT ? "step budget exhausted" : "interrupted";
    if (error && error->status == MM0_OK) {
        error->status = st;
        error->reason = msg;
    }
    return error ? error->status : st;
}

/* ── term constructors for MMB table signatures & unify streams ────────── */

static inline T *mms_bool(bool b) { return RC_NUL_symbolic(b ? C_bool_t : C_bool_f); }
static inline T *mms_nat(uint64_t v) { return rc_value_of_u64(S_Nat, v); }
static inline T *mms_bnat(uint64_t v) { return rc_value_of_u64(S_BNat, v); }

static T *mms_sort_mods(uint8_t mods) {
    return RC_MK4_symbolic(C_sm,
        mms_bool((mods & MM0_SORT_PURE) != 0),
        mms_bool((mods & MM0_SORT_STRICT) != 0),
        mms_bool((mods & MM0_SORT_PROVABLE) != 0),
        mms_bool((mods & MM0_SORT_FREE) != 0));
}

static T *mms_ty_word(uint64_t raw) {
    bool bound = (raw & MMB_TYPE_BOUND_BIT) != 0;
    uint32_t sort = MMB_TYPE_SORT(raw);
    uint64_t deps = raw & MMB_TYPE_DEPS_MASK;
    return RC_MK3_symbolic(C_ty_mk, mms_bool(bound), mms_nat(sort), mms_bnat(deps));
}

static T *mms_build_tys(const uint8_t *args, uint32_t nargs) {
    T *lst = RC_NUL_symbolic(C_tys_nil);
    for (uint32_t i = nargs; i-- > 0;) {
        T *ty = mms_ty_word(mm0_le64(args + 8 * (size_t)i));
        lst = RC_MK2_symbolic(C_tys_cons, ty, lst);
    }
    return lst;
}

static T *mms_build_ucmds(Mm0Spec *s, const uint8_t *cmd, const uint8_t *end, Mm0Status *step_st) {
    MmbCmd stack_buf[256];
    MmbCmd *buf = stack_buf;
    size_t n = 0, cap = 256;
    int slot = -1;
    const uint8_t *p = cmd;
    for (;;) {
        if (s->steps) {
            Mm0Status st = mm0_step(s->steps);
            if (st != MM0_OK) {
                mms_scratch_release(slot);
                *step_st = st;
                return NULL;
            }
        }
        if (p >= end) break;
        MmbCmd c = mmb_cmd(p);
        p += c.size;
        if (n == cap) {
            size_t ncap = cap * 2;
            MmbCmd *nb = (buf == stack_buf)
                ? malloc(ncap * sizeof *nb)
                : realloc(buf, ncap * sizeof *nb);
            if (!nb) {
                mms_scratch_release(slot);
                mms_on_fail("specification allocation");
            }
            if (buf == stack_buf) {
                memcpy(nb, stack_buf, n * sizeof *nb);
                slot = mms_scratch_track(nb);
            } else {
                mms_scratch_set(slot, nb);
            }
            buf = nb;
            cap = ncap;
        }
        buf[n++] = c;
        if (c.op == MMB_CMD_END) break;
    }
    T *lst = RC_NUL_symbolic(C_ucs_nil);
    for (size_t i = n; i-- > 0;) {
        MmbCmd c = buf[i];
        T *item;
        switch (c.op) {
        case MMB_CMD_END:        item = RC_NUL_symbolic(C_uc_end); break;
        case MMB_UNIFY_REF:      item = RC_MK1_symbolic(C_uc_ref, mms_nat(c.data)); break;
        case MMB_UNIFY_TERM:     item = RC_MK1_symbolic(C_uc_term, mms_nat(c.data)); break;
        case MMB_UNIFY_TERM_SAVE:item = RC_MK1_symbolic(C_uc_term_save, mms_nat(c.data)); break;
        case MMB_UNIFY_DUMMY:    item = RC_MK1_symbolic(C_uc_dummy, mms_nat(c.data)); break;
        case MMB_UNIFY_HYP:      item = RC_NUL_symbolic(C_uc_hyp); break;
        default:                 item = RC_NUL_symbolic(C_uc_unknown); break;
        }
        lst = RC_MK2_symbolic(C_ucs_cons, item, lst);
    }
    mms_scratch_release(slot);
    *step_st = MM0_OK;
    return lst;
}

static bool mms_extract_names(Mm0Spec *s, T *decl_sym, T *vnames_list, Mm0SpecNames *names) {
    const uint8_t *dp = NULL;
    size_t dn = 0;
    if (!rc_value_bytes(S_Sym, decl_sym, &dp, &dn)) return false;

    /* Pass 1: compute exact flat byte size + var count so one allocation holds all strings. */
    size_t count = 0;
    size_t total_bytes = dn + 1u;
    for (T *cur = vnames_list; RC_TAG_symbolic(cur) == C_osl_cons; cur = RC_KID_symbolic(cur, 1)) {
        ++count;
        T *opt = RC_KID_symbolic(cur, 0);
        if (RC_TAG_symbolic(opt) == C_os_some) {
            const uint8_t *vp = NULL;
            size_t vn = 0;
            if (!rc_value_bytes(S_Sym, RC_KID_symbolic(opt, 0), &vp, &vn)) return false;
            if (vn + 1u > SIZE_MAX - total_bytes) return false;
            total_bytes += vn + 1u;
        }
    }
    if (total_bytes > s->name_cap) {
        size_t ncap = s->name_cap ? s->name_cap : 256u;
        while (ncap < total_bytes) {
            if (ncap > SIZE_MAX / 2u) { ncap = total_bytes; break; }
            ncap *= 2u;
        }
        char *nb = realloc(s->name_buf, ncap);
        if (!nb) return false;
        s->name_buf = nb;
        s->name_cap = ncap;
    }
    if (count > s->var_cap) {
        size_t ncap = s->var_cap ? s->var_cap : 16u;
        while (ncap < count) {
            if (ncap > SIZE_MAX / 2u) { ncap = count; break; }
            ncap *= 2u;
        }
        const char **vb = realloc(s->var_buf, ncap * sizeof *vb);
        if (!vb) return false;
        s->var_buf = vb;
        s->var_cap = ncap;
    }

    /* Pass 2: copy strings contiguously into s->name_buf. */
    char *dst = s->name_buf;
    if (dn) memcpy(dst, dp, dn);
    dst[dn] = '\0';
    names->name = dst;
    names->name_len = dn;
    dst += dn + 1u;

    names->var_count = count;
    names->var_names = count ? s->var_buf : NULL;
    size_t idx = 0;
    for (T *cur = vnames_list; RC_TAG_symbolic(cur) == C_osl_cons; cur = RC_KID_symbolic(cur, 1), ++idx) {
        T *opt = RC_KID_symbolic(cur, 0);
        if (RC_TAG_symbolic(opt) == C_os_some) {
            const uint8_t *vp = NULL;
            size_t vn = 0;
            if (!rc_value_bytes(S_Sym, RC_KID_symbolic(opt, 0), &vp, &vn)) return false;
            if (vn) memcpy(dst, vp, vn);
            dst[vn] = '\0';
            s->var_buf[idx] = dst;
            dst += vn + 1u;
        } else {
            s->var_buf[idx] = NULL;
        }
    }
    return true;
}

/* kernel.mm0 checked: a step either reader could not finish (memory, the step budget,
 * interruption) says nothing of the other's.  It is counted as not covered, and the readers,
 * no longer in step, are not compared again. */
static bool mms_diff_resource(Mm0Status st) {
    return st == MM0_NOMEM || st == MM0_LIMIT || st == MM0_INTERRUPTED;
}

static void mms_diff_lost(Mm0Spec *s) {
    s->diff_desynced = true;
    cetta_check_uncovered(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SPEC, CETTA_CHECK_CAUSE_RESOURCE);
}

static void mms_diff_check_names(Mm0Spec *s, const char *op, Mm0Status cst, const Mm0SpecNames *cn,
                                 Mm0Status ost, const Mm0SpecNames *on,
                                 const Mm0Error *ce, const Mm0Error *oe) {
    if (s->diff_desynced || mms_diff_resource(cst) || mms_diff_resource(ost)) {
        mms_diff_lost(s);
        return;
    }
    if (cst != ost) {
        cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SPEC);
        fprintf(stderr, "kernel.mm0=checked spec %s status mismatch: compiled=%s (%s) oracle=%s (%s)\n",
                op, mm0_status_name(cst), ce && ce->reason ? ce->reason : "",
                mm0_status_name(ost), oe && oe->reason ? oe->reason : "");
        abort();
    }
    if (cst == MM0_OK && cn && on) {
        if (cn->name_len != on->name_len ||
            (cn->name_len && memcmp(cn->name, on->name, cn->name_len) != 0) ||
            cn->var_count != on->var_count) {
            cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SPEC);
            fprintf(stderr, "kernel.mm0=checked spec %s name/var_count mismatch: compiled=%.*s(%zu) oracle=%.*s(%zu)\n",
                    op, (int)cn->name_len, cn->name ? cn->name : "", cn->var_count,
                    (int)on->name_len, on->name ? on->name : "", on->var_count);
            abort();
        }
        for (size_t i = 0; i < cn->var_count; ++i) {
            const char *a = cn->var_names[i], *b = on->var_names[i];
            if ((a == NULL) != (b == NULL) || (a && b && strcmp(a, b) != 0)) {
                cetta_check_disagree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SPEC);
                fprintf(stderr, "kernel.mm0=checked spec %s var[%zu] mismatch: compiled=%s oracle=%s\n",
                        op, i, a ? a : "(null)", b ? b : "(null)");
                abort();
            }
        }
    }
    cetta_check_agree(CETTA_CHECK_KERNEL_MM0, CETTA_CHECK_POINT_KERNEL_MM0_SPEC);
}

static void mms_extra_roots(int major, T *(*evac)(T *x)) {
    rc_table_roots(major, evac);
    rc_symmap_roots(major, evac);
}

/* ── public Mm0Spec API ───────────────────────────────────────────────── */

Mm0Spec *mm0_spec_new(const char *text, size_t len, Mm0Steps *steps) {
    RcKernelMode mode = mm0_kernel_get_mode();
    Mm0Spec *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    s->mode = mode;
    s->text = text;
    s->len = len;
    s->steps = steps;

    if (mode == RC_KERNEL_NATIVE_ORACLE || mode == RC_KERNEL_DIFF) {
        mm0_steps_init(&s->oracle_steps, NULL);
        s->oracle = mm0_spec_new_native_oracle(text, len,
                                               mode == RC_KERNEL_NATIVE_ORACLE ? steps : &s->oracle_steps);
        if (!s->oracle) {
            free(s);
            return NULL;
        }
        if (mode == RC_KERNEL_NATIVE_ORACLE)
            return s;
    }

    pthread_mutex_lock(&g_mms_lock);
    s->lock_held = true;
    rc_fail_hook = mms_on_fail;
    g_mms_fail_msg = NULL;
    g_mms_jmp_active = true;
    if (setjmp(g_mms_jmp) != 0) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        rc_table_reset();
        rc_symmap_reset();
        rc_runtime_reset();
        rc_runtime_retain(0);
        rc_intern_free();
        if (s->oracle) mm0_spec_free_native_oracle(s->oracle);
        free(s->name_buf);
        free(s->var_buf);
        pthread_mutex_unlock(&g_mms_lock);
        free(s);
        return NULL;
    }

    if (!g_mms_inited) {
        rc_runtime_init((size_t)RC_YOUNG_GC_KB << 10);
        rc_runtime_retain(0);
        rc_components_init();
        rc_extra_roots_hook = mms_extra_roots;
        g_mms_inited = true;
    }
    rc_intern_begin();
    rc_table_reset();
    rc_symmap_reset();
    rc_runtime_reset();
    T *in = rc_bytes_input((const uint8_t *)text, len);
    if (!in) mms_on_fail("specification input exceeds slice range");
    T *args[1] = {in};
    T *st = rc_call(C_spec_init, args);
    if (!st) mms_on_fail("spec.init failed");
    s->state = st;
    g_mms_jmp_active = false;
    return s;
}

void mm0_spec_release(Mm0Spec *s) {
    if (!s) return;
    if (s->oracle) mm0_spec_release_native_oracle(s->oracle);
    if (s->mode == RC_KERNEL_NATIVE_ORACLE) return;
    if (s->state && !s->oom) {
        g_mms_jmp_active = true;
        if (setjmp(g_mms_jmp) == 0) {
            rc_roots[0] = s->state;
            rc_safepoint(1);
            s->state = rc_roots[0];
            if (old_bytes_in_use > ((size_t)64 << 10)) {
                rc_roots[0] = s->state;
                rc_major_now(1);
                s->state = rc_roots[0];
            }
            if (rc_symmap_active() > 8u)
                rc_symmap_sweep(&s->state, 1u, rc_table_mark);
        } else {
            s->state = NULL;
            s->oom = true;
        }
        g_mms_jmp_active = false;
    }
}

void mm0_spec_free(Mm0Spec *s) {
    if (!s) return;
    if (s->oracle) mm0_spec_free_native_oracle(s->oracle);
    free(s->name_buf);
    free(s->var_buf);
    if (s->lock_held) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        if (g_mms_inited) {
            rc_table_reset();
            rc_symmap_reset();
            rc_runtime_reset();
            rc_runtime_retain(0);
            rc_intern_free();
        }
        s->lock_held = false;
        pthread_mutex_unlock(&g_mms_lock);
    }
    free(s);
}

static Mm0Status mms_handle_decl_res(Mm0Spec *s, T *res, Mm0SpecNames *names, Mm0Error *error) {
    if (!res) {
        if (error && error->status == MM0_OK) {
            error->status = MM0_REFUSED;
            error->reason = "specification check failed";
        }
        return error ? error->status : MM0_REFUSED;
    }
    if (RC_TAG_symbolic(res) == C_dr_ok) {
        s->state = RC_KID_symbolic(res, 0);
        T *dname = RC_KID_symbolic(res, 1);
        T *vnames = RC_KID_symbolic(res, 2);
        if (!mms_extract_names(s, dname, vnames, names)) {
            if (error && error->status == MM0_OK) {
                error->status = MM0_NOMEM;
                error->reason = "specification allocation";
            }
            return error ? error->status : MM0_NOMEM;
        }
        return MM0_OK;
    }
    T *ec = RC_KID_symbolic(res, 0);
    T *at = RC_KID_symbolic(res, 1);
    s->state = RC_KID_symbolic(res, 2);
    Mm0Status st = MM0_REFUSED;
    const char *reason = "specification error";
    mms_map_error(RC_TAG_symbolic(ec), &st, &reason);
    return mms_set_error_at(s, error, st, reason, at);
}

Mm0Status mm0_spec_sort(Mm0Spec *s, const MmbTables *tables, uint32_t index,
                        Mm0SpecNames *names, Mm0Error *error) {
    if (s->mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_spec_sort_native_oracle(s->oracle, tables, index, names, error);

    Mm0Status step_st = mms_check_step(s, error);
    if (step_st != MM0_OK) {
        if (s->mode == RC_KERNEL_DIFF && s->oracle) mms_diff_lost(s);
        return step_st;
    }

    Mm0Status cst = MM0_OK;
    g_mms_jmp_active = true;
    if (setjmp(g_mms_jmp) != 0) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        if (error && error->status == MM0_OK) {
            error->status = MM0_NOMEM;
            error->reason = "specification allocation";
        }
        cst = error ? error->status : MM0_NOMEM;
    } else {
        T *args[3] = {s->state, mms_nat(index), mms_sort_mods(tables->sorts[index])};
        T *res = rc_call(C_spec_step_sort, args);
        cst = mms_handle_decl_res(s, res, names, error);
        g_mms_jmp_active = false;
    }

    if (s->mode == RC_KERNEL_DIFF && s->oracle) {
        Mm0SpecNames onames = {0};
        Mm0Error oerr = {.status = MM0_OK, .offset = -1};
        Mm0Status ost = mm0_spec_sort_native_oracle(s->oracle, tables, index, &onames, &oerr);
        mms_diff_check_names(s, "sort", cst, names, ost, &onames, error, &oerr);
    }
    return cst;
}

Mm0Status mm0_spec_term(Mm0Spec *s, const MmbTables *tables, uint32_t index,
                        Mm0SpecNames *names, Mm0Error *error) {
    if (s->mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_spec_term_native_oracle(s->oracle, tables, index, names, error);

    Mm0Status step_st = mms_check_step(s, error);
    if (step_st != MM0_OK) {
        if (s->mode == RC_KERNEL_DIFF && s->oracle) mms_diff_lost(s);
        return step_st;
    }

    uint32_t nargs = mm0_le16(tables->term_table + 8 * (size_t)index);
    uint8_t sortbyte = tables->term_table[8 * (size_t)index + 2];
    bool is_def = (sortbyte & 0x80u) != 0;
    const uint8_t *raw_args = tables->file + mm0_le32(tables->term_table + 8 * (size_t)index + 4);
    uint64_t raw_ret = mm0_le64(raw_args + 8 * (size_t)nargs);

    Mm0Status cst = MM0_OK;
    g_mms_jmp_active = true;
    if (setjmp(g_mms_jmp) != 0) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        if (error && error->status == MM0_OK) {
            error->status = MM0_NOMEM;
            error->reason = "specification allocation";
        }
        cst = error ? error->status : MM0_NOMEM;
    } else {
        T *ucmds = RC_NUL_symbolic(C_ucs_nil);
        if (is_def) {
            Mm0Status ust = MM0_OK;
            ucmds = mms_build_ucmds(s, raw_args + 8 * ((size_t)nargs + 1), tables->end, &ust);
            if (ust != MM0_OK) {
                g_mms_jmp_active = false;
                if (error && error->status == MM0_OK) {
                    error->status = ust;
                    error->reason = ust == MM0_LIMIT ? "step budget exhausted" : "interrupted";
                }
                return error ? error->status : ust;
            }
        }
        T *t_args = mms_build_tys(raw_args, nargs);
        T *t_ret = mms_ty_word(raw_ret);
        T *args[7] = {s->state, mms_nat(index), mms_bool(is_def), mms_nat(nargs), t_args, t_ret, ucmds};
        T *res = rc_call(C_spec_step_term, args);
        cst = mms_handle_decl_res(s, res, names, error);
        g_mms_jmp_active = false;
    }

    if (s->mode == RC_KERNEL_DIFF && s->oracle) {
        Mm0SpecNames onames = {0};
        Mm0Error oerr = {.status = MM0_OK, .offset = -1};
        Mm0Status ost = mm0_spec_term_native_oracle(s->oracle, tables, index, &onames, &oerr);
        mms_diff_check_names(s, "term", cst, names, ost, &onames, error, &oerr);
    }
    return cst;
}

Mm0Status mm0_spec_thm(Mm0Spec *s, const MmbTables *tables, uint32_t index, bool axiom,
                       Mm0SpecNames *names, Mm0Error *error) {
    if (s->mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_spec_thm_native_oracle(s->oracle, tables, index, axiom, names, error);

    Mm0Status step_st = mms_check_step(s, error);
    if (step_st != MM0_OK) {
        if (s->mode == RC_KERNEL_DIFF && s->oracle) mms_diff_lost(s);
        return step_st;
    }

    uint32_t nargs = mm0_le16(tables->thm_table + 8 * (size_t)index);
    const uint8_t *raw_args = tables->file + mm0_le32(tables->thm_table + 8 * (size_t)index + 4);

    Mm0Status cst = MM0_OK;
    g_mms_jmp_active = true;
    if (setjmp(g_mms_jmp) != 0) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        if (error && error->status == MM0_OK) {
            error->status = MM0_NOMEM;
            error->reason = "specification allocation";
        }
        cst = error ? error->status : MM0_NOMEM;
    } else {
        Mm0Status ust = MM0_OK;
        T *ucmds = mms_build_ucmds(s, raw_args + 8 * (size_t)nargs, tables->end, &ust);
        if (ust != MM0_OK) {
            g_mms_jmp_active = false;
            if (error && error->status == MM0_OK) {
                error->status = ust;
                error->reason = ust == MM0_LIMIT ? "step budget exhausted" : "interrupted";
            }
            return error ? error->status : ust;
        }
        T *t_args = mms_build_tys(raw_args, nargs);
        T *args[6] = {s->state, mms_nat(index), mms_bool(axiom), mms_nat(nargs), t_args, ucmds};
        T *res = rc_call(C_spec_step_thm, args);
        cst = mms_handle_decl_res(s, res, names, error);
        g_mms_jmp_active = false;
    }

    if (s->mode == RC_KERNEL_DIFF && s->oracle) {
        Mm0SpecNames onames = {0};
        Mm0Error oerr = {.status = MM0_OK, .offset = -1};
        Mm0Status ost = mm0_spec_thm_native_oracle(s->oracle, tables, index, axiom, &onames, &oerr);
        mms_diff_check_names(s, "thm", cst, names, ost, &onames, error, &oerr);
    }
    return cst;
}

Mm0Status mm0_spec_finish(Mm0Spec *s, const MmbTables *tables, Mm0Error *error) {
    if (s->mode == RC_KERNEL_NATIVE_ORACLE)
        return mm0_spec_finish_native_oracle(s->oracle, tables, error);

    Mm0Status step_st = mms_check_step(s, error);
    if (step_st != MM0_OK) {
        if (s->mode == RC_KERNEL_DIFF && s->oracle) mms_diff_lost(s);
        return step_st;
    }

    Mm0Status cst = MM0_OK;
    g_mms_jmp_active = true;
    if (setjmp(g_mms_jmp) != 0) {
        g_mms_jmp_active = false;
        mms_scratch_clear();
        if (error && error->status == MM0_OK) {
            error->status = MM0_NOMEM;
            error->reason = "specification allocation";
        }
        cst = error ? error->status : MM0_NOMEM;
    } else {
        T *args[1] = {s->state};
        T *res = rc_call(C_spec_step_finish, args);
        if (!res) {
            if (error && error->status == MM0_OK) {
                error->status = MM0_REFUSED;
                error->reason = "specification check failed";
            }
            cst = error ? error->status : MM0_REFUSED;
        } else if (RC_TAG_symbolic(res) == C_fin_ok) {
            s->state = RC_KID_symbolic(res, 0);
            cst = MM0_OK;
        } else {
            T *ec = RC_KID_symbolic(res, 0);
            T *at = RC_KID_symbolic(res, 1);
            s->state = RC_KID_symbolic(res, 2);
            Mm0Status st = MM0_REFUSED;
            const char *reason = "specification error";
            mms_map_error(RC_TAG_symbolic(ec), &st, &reason);
            cst = mms_set_error_at(s, error, st, reason, at);
        }
        g_mms_jmp_active = false;
    }

    if (s->mode == RC_KERNEL_DIFF && s->oracle) {
        Mm0Error oerr = {.status = MM0_OK, .offset = -1};
        Mm0Status ost = mm0_spec_finish_native_oracle(s->oracle, tables, &oerr);
        mms_diff_check_names(s, "finish", cst, NULL, ost, NULL, error, &oerr);
    }
    return cst;
}
