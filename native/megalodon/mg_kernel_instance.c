/* mg_kernel_instance.c - the rulec-compiled MegalodonKernel.module as a standalone C11
 * instance linked directly into mg-check, mg-sexprinfo and the Megalodon library, with its
 * internal runtime/component/generated symbols prefixed (mgck_*) so it coexists cleanly with
 * the compiled reader (mgr_*) and CeTTa's other rule modules. */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "runtime/generated/megalodon/kernel_v1_names.h"
#define RC_KERNEL_MODULE_IDS_H "native/megalodon_module/generated/mgk_module_ids.h"
#define RC_KERNEL_HOST_VIEWS_H "native/megalodon/mg_host_views.inc"
#define RC_KERNEL_MODULE_C "native/megalodon_module/generated/mgk_module.c"
#include "native/rule_module/rc_kernel_instance.inc"
#include "native/megalodon/mg_compiled_kernel.c"
