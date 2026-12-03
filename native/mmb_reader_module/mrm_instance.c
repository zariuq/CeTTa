/* mrm_instance.c - the MMB stream reader compiled by rulec from its GSLT reader modules (MMBStream,
 * theory Format), as one instance of the rule runtime and the components: one translation unit whose
 * global names are the instance's own (generated/mmb_reader_instance_names.h, written by
 * tools/rulec/regen_mmb_reader_module.sh).  Its only global name left as it is: the table of its
 * entry points, cetta_mmb_reader (native/rule_module/rc_instance_api.h), through which the MM0
 * kernel module's bridge reads MMB files. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "generated/mmb_reader_instance_names.h"
#ifdef RC_CHECK_NATIVE
#define rc_check_native   mrm_rc_check_native
#define rc_check_depth    mrm_rc_check_depth
#define rc_native_checked mrm_rc_native_checked
#define rc_law_checked    mrm_rc_law_checked
#define rc_memo_checked   mrm_rc_memo_checked
#endif
#include "../rule_runtime/rc_rt.c"
#include "../rule_components/rc_bytes.c"
#include "../rule_components/rc_intern.c"
#include "../rule_components/rc_memo.c"
#include "../rule_components/rc_order.c"
#include "../rule_components/rc_set.c"
#include "../rule_components/rc_table.c"
#include "../rule_components/rc_bignat.c"
#include "../rule_components/rc_slices.c"
#include "generated/mmb_reader.c"
#ifdef RC_CHECK_NATIVE
#include "generated/mmb_reader_ids.h"
#include <inttypes.h>
int rc_check_native = 1, rc_check_depth = 0;
static uint64_t mrm_chk_ok = 0, mrm_chk_diff = 0;
static bool mrm_chk_reg = false;
static void mrm_chk_atexit(void) {
    if (getenv("MM0_CHECK_NATIVE_STATS"))
        fprintf(stderr, "mrm RC_CHECK_NATIVE: %" PRIu64 " compared, %" PRIu64 " differed\n",
                mrm_chk_ok, mrm_chk_diff);
}
static bool mrm_val_eq(T *a, T *b) {
    if (a == b) return true;
    if (!a || !b) return false;
    if (RC_IS_HEAP(a) && RC_IS_HEAP(b) && !(a->flags & RC_FLAG_BYTES) && !(b->flags & RC_FLAG_BYTES) && a->tag == b->tag) {
        if (a->tag == C_Taken && a->n == 2 && b->n == 2)
            return rc_sl_equal(a->k[0], b->k[0]) && rc_sl_equal(a->k[1], b->k[1]);
        if (a->tag == C_DecodedWord && a->n == 2 && b->n == 2)
            return rc_term_equal(a->k[0], b->k[0]) && rc_sl_equal(a->k[1], b->k[1]);
        if (a->tag == C_MMBCmd5OK && a->n == 3 && b->n == 3)
            return rc_term_equal(a->k[0], b->k[0]) && rc_term_equal(a->k[1], b->k[1]) && rc_sl_equal(a->k[2], b->k[2]);
        if (a->tag == C_MMBCmdDecoded && a->n == 4 && b->n == 4)
            return rc_term_equal(a->k[0], b->k[0]) && rc_term_equal(a->k[1], b->k[1]) &&
                   rc_term_equal(a->k[2], b->k[2]) && rc_sl_equal(a->k[3], b->k[3]);
        if ((a->tag == C_MMBChunkDone || a->tag == C_MMBChunkMore || a->tag == C_MMBChunkShort || a->tag == C_MMBTysVecOK) && a->n == 2 && b->n == 2)
            return rc_term_equal(a->k[0], b->k[0]) && rc_sl_equal(a->k[1], b->k[1]);
    }
    return rc_term_equal(a, b);
}
static void mrm_chk_cmp(const char *kind, const char *name, T *a, T *b) {
    if (!mrm_chk_reg) { mrm_chk_reg = true; atexit(mrm_chk_atexit); }
    mrm_chk_ok++;
    if (!mrm_val_eq(a, b)) {
        mrm_chk_diff++;
        fprintf(stderr, "mrm RC_CHECK_NATIVE mismatch in %s %s\n", kind, name);
        abort();
    }
}
void rc_native_checked(int op, T *n, T *s) { mrm_chk_cmp("native", rc_native_op_name[op], n, s); }
void rc_law_checked(int law, T *l, T *s) { mrm_chk_cmp("law", rc_law_name[law], l, s); }
void rc_memo_checked(int memo, T *k, T *s) { mrm_chk_cmp("memo", rc_memo_name[memo], k, s); }
#endif
#define RC_INSTANCE_API cetta_mmb_reader
#define RC_INSTANCE_MODULE "MMBStream"
#define RC_INSTANCE_THEORY "Format"
#define RC_INSTANCE_YOUNG_CHUNK ((size_t)64 << 10)
#include "../rule_module/rc_instance_api.c"
