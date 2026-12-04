/* mm0_kernel_instance.c - the rulec-compiled MM0Kernel.module as a standalone C11
 * instance linked directly into CeTTa and native/mm0 tools, with its internal
 * runtime/component/generated symbols prefixed (mmk_*) so it coexists cleanly with
 * cetta_mmb_reader (mrm_*), Megalodon (mgck_*), HOL Light (hck_*), and other modules. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "native/mm0_module/generated/mm0k_instance_names.h"
#ifdef RC_CHECK_NATIVE
#define rc_check_native   mmk_rc_check_native
#define rc_check_depth    mmk_rc_check_depth
#define rc_native_checked mmk_rc_native_checked
#define rc_law_checked    mmk_rc_law_checked
#define rc_memo_checked   mmk_rc_memo_checked
#endif
#define RC_KERNEL_USE_BIGNAT 1
#define RC_KERNEL_MODULE_IDS_H "native/mm0_module/generated/mm0k_module_ids.h"
#define RC_KERNEL_HOST_VIEWS_H "native/mm0/mm0_host_views.inc"
#define RC_KERNEL_MODULE_C "native/mm0_module/generated/mm0k_module.c"
#include "native/rule_module/rc_kernel_instance.inc"
#ifdef RC_CHECK_NATIVE
#include <inttypes.h>
int rc_check_native = 1, rc_check_depth = 0;
static uint64_t mmk_chk_ok = 0, mmk_chk_diff = 0;
static bool mmk_chk_reg = false;
static void mmk_chk_atexit(void) {
    if (getenv("MM0_CHECK_NATIVE_STATS"))
        fprintf(stderr, "mm0k RC_CHECK_NATIVE: %" PRIu64 " compared, %" PRIu64 " differed\n",
                mmk_chk_ok, mmk_chk_diff);
}
static void mmk_chk_cmp(const char *kind, const char *name, T *a, T *b) {
    if (!mmk_chk_reg) { mmk_chk_reg = true; atexit(mmk_chk_atexit); }
    mmk_chk_ok++;
    if (!(a == b || (a && b && rc_term_equal(a, b)))) {
        mmk_chk_diff++;
        fprintf(stderr, "mm0k RC_CHECK_NATIVE mismatch in %s %s\n", kind, name);
        abort();
    }
}
void rc_native_checked(int op, T *n, T *s) { mmk_chk_cmp("native", rc_native_op_name(op), n, s); }
void rc_law_checked(int law, T *l, T *s) { mmk_chk_cmp("law", rc_law_name(law), l, s); }
void rc_memo_checked(int memo, T *k, T *s) { mmk_chk_cmp("memo", rc_memo_name(memo), k, s); }
#endif
#include "native/mm0/mm0_compiled_kernel.c"
