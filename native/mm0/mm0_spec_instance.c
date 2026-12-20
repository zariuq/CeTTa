/* mm0_spec_instance.c - the rulec-compiled MM0Spec.module as a standalone C11
 * instance linked directly into CeTTa and native/mm0 tools, with its internal
 * runtime/component/generated symbols prefixed (mms_*) so it coexists cleanly with
 * mm0_kernel_instance (mmk_*), cetta_mmb_reader (mrm_*), Megalodon, and HOL Light.
 *
 * Compact young-space GC threshold (64 KiB) keeps working RSS tight across large
 * specifications (peano.mm0, hol.mm0); this TU is lazily initialized on first
 * mm0_spec_new() call so --no-spec runs touch none of its runtime pages.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "native/mm0_spec_module/generated/mm0s_instance_names.h"
#ifdef RC_CHECK_NATIVE
#define rc_check_native   mms_rc_check_native
#define rc_check_depth    mms_rc_check_depth
#define rc_native_checked mms_rc_native_checked
#define rc_law_checked    mms_rc_law_checked
#define rc_memo_checked   mms_rc_memo_checked
#endif
#define RC_YOUNG_GC_KB 32
#include "native/rule_runtime/rc_rt.c"
#include "native/mm0_spec_module/generated/mm0s_module_ids.h"
#include "native/rule_components/rc_bytes.c"
#include "native/rule_components/rc_intern.c"
#include "native/rule_components/rc_memo.c"
#include "native/rule_components/rc_order.c"
#include "native/rule_components/rc_set.c"
#include "native/rule_components/rc_table.c"
#include "native/rule_components/rc_symmap.c"
#include "native/rule_components/rc_bignat.c"
#include "native/rule_components/rc_slices.c"
#include "native/mm0_spec_module/generated/mm0s_module.c"
#ifdef RC_CHECK_NATIVE
#include <inttypes.h>
int rc_check_native = 1, rc_check_depth = 0;
static uint64_t mms_chk_ok = 0, mms_chk_diff = 0;
static bool mms_chk_reg = false;
static void mms_chk_atexit(void) {
    if (getenv("MM0_CHECK_NATIVE_STATS"))
        fprintf(stderr, "mm0s RC_CHECK_NATIVE: %" PRIu64 " compared, %" PRIu64 " differed\n",
                mms_chk_ok, mms_chk_diff);
}
static bool mms_val_eq(const char *name, T *a, T *b) {
    if (a == b) return true;
    if (!a || !b) return false;
    if (name && (!strcmp(name, "ws.math") || !strcmp(name, "bytes.drop-non-nl")))
        return rc_sl_equal(a, b);
    if (name && !strcmp(name, "sm.put"))
        return rc_symmap_tree_equiv(a, b);
    if (RC_IS_HEAP(a) && RC_IS_HEAP(b) && !(a->flags & RC_FLAG_BYTES) && !(b->flags & RC_FLAG_BYTES) && a->tag == b->tag) {
        if ((a->tag == C_bp_mk || a->tag == C_take_ok) && a->n == 2 && b->n == 2)
            return rc_sl_equal(a->k[0], b->k[0]) && rc_sl_equal(a->k[1], b->k[1]);
        if (a->tag == C_bc_err && a->n == 2 && b->n == 2)
            return rc_term_equal(a->k[0], b->k[0]) && rc_sl_equal(a->k[1], b->k[1]);
    }
    return rc_term_equal(a, b);
}
static void mms_chk_cmp(const char *kind, const char *name, T *a, T *b) {
    if (!mms_chk_reg) { mms_chk_reg = true; atexit(mms_chk_atexit); }
    mms_chk_ok++;
    if (!mms_val_eq(name, a, b)) {
        mms_chk_diff++;
        fprintf(stderr, "mm0s RC_CHECK_NATIVE mismatch in %s %s\n", kind, name);
        abort();
    }
}
void rc_native_checked(int op, T *n, T *s) { mms_chk_cmp("native", rc_native_op_name(op), n, s); }
void rc_law_checked(int law, T *l, T *s) { mms_chk_cmp("law", rc_law_name(law), l, s); }
void rc_memo_checked(int memo, T *k, T *s) { mms_chk_cmp("memo", rc_memo_name(memo), k, s); }
#endif
#include "native/mm0/mm0_spec_compiled.c"
