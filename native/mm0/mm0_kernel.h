/* mm0_kernel.h - mode control of the rulec-compiled MM0 kernel
 * (MM0Kernel.module + MMBStream.module on RcKernelHost). */
#ifndef CETTA_MM0_KERNEL_H
#define CETTA_MM0_KERNEL_H

#include "mm0.h"
#include "../rule_module/rc_kernel_mode.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The kernel execution mode: the entry kernel.mm0 of checked execution
 * (src/checked.h), RC_KERNEL_COMPILED unless it is set to fast or checked. */
RcKernelMode mm0_kernel_get_mode(void);

#endif /* CETTA_MM0_KERNEL_H */
