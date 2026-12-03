/* hol_kernel_instance.c - the rulec-compiled HOLLightKernel.module as a standalone C11
 * instance linked directly into CeTTa's HOL Light sessions, CLI, and kernel test suites,
 * with its internal runtime/component/generated symbols prefixed (hlck_*) so it coexists
 * cleanly with holmodule (hlm_*), the HOLR reader (holr_*), and Megalodon (mgck_* / mgr_*). */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "runtime/generated/hol_light/kernel_v1_names.h"
#define RC_KERNEL_MODULE_IDS_H "native/hol_light_module/generated/hol_module_ids.h"
#define RC_KERNEL_HOST_VIEWS_H "native/hol_light/hol_host_views.inc"
#define RC_KERNEL_MODULE_C "native/hol_light_module/generated/hol_module.c"
#include "native/rule_module/rc_kernel_instance.inc"
#include "native/hol_light/hol_compiled_kernel.c"
