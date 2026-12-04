/* mg_aby_instance.c - the rulec-compiled MegalodonAbySearch.module as a standalone C11
 * instance linked directly into mg-check and CeTTa, with its internal runtime, component
 * and generated symbols prefixed (mgaby_*) so it coexists cleanly with mgck_* (kernel)
 * and mgr_* (reader). */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "runtime/generated/megalodon/aby_v1_names.h"
#define RC_KERNEL_MODULE_IDS_H "native/megalodon_aby_module/generated/mgaby_module_ids.h"
#define RC_KERNEL_MODULE_C "native/megalodon_aby_module/generated/mgaby_module.c"
#include "native/rule_module/rc_kernel_instance.inc"
#include "native/megalodon/mg_aby_compiled.c"
