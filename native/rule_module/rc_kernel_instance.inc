/* rc_kernel_instance.inc - shared unity-build assembly for a standalone
 * rulec-compiled kernel instance.
 *
 * A kernel instance TU includes its generated prefix-renaming header
 * (*_names.h), defines RC_KERNEL_MODULE_C to its generated module C path,
 * includes this file, and then includes its language-specific adapter.
 */
#ifndef RC_KERNEL_MODULE_C
#error "define RC_KERNEL_MODULE_C before including rc_kernel_instance.inc"
#endif

#include "native/rule_runtime/rc_rt.c"
#ifdef RC_KERNEL_MODULE_IDS_H
#include RC_KERNEL_MODULE_IDS_H
#endif
#include "native/rule_components/rc_bytes.c"
#include "native/rule_components/rc_intern.c"
#include "native/rule_components/rc_memo.c"
#include "native/rule_components/rc_order.c"
#include "native/rule_components/rc_set.c"
#include "native/rule_components/rc_table.c"
#ifdef RC_KERNEL_USE_BIGNAT
#include "native/rule_components/rc_bignat.c"
#endif
#ifdef RC_KERNEL_HOST_VIEWS_H
#include RC_KERNEL_HOST_VIEWS_H
#endif
#include RC_KERNEL_MODULE_C
#include "native/rule_module/rc_kernel_host.c"
