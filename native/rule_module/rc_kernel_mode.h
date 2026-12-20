/* rc_kernel_mode.h - shared kernel modes and statistics for rulec-compiled kernels.
 *
 * Every kernel built on this component defaults to its rulec-compiled module
 * (RC_KERNEL_COMPILED = 0), the reference route of its entry of checked
 * execution (src/checked.h: kernel.mm0, kernel.hol, kernel.mg).  The
 * hand-written native C kernel is its fast route, reached only through that
 * entry:
 *   - checked  run the compiled kernel and the native one side by side,
 *              refusing on any disagreement (RC_KERNEL_DIFF)
 *   - fast     run the native kernel alone, for differential and timing
 *              tests (RC_KERNEL_NATIVE_ORACLE)
 * so the native kernel never reads like a peer backend choice.
 */
#ifndef RC_KERNEL_MODE_H
#define RC_KERNEL_MODE_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "../../src/checked.h"

typedef enum {
    RC_KERNEL_COMPILED = 0,
    RC_KERNEL_NATIVE_ORACLE = 1,
    RC_KERNEL_DIFF = 2
} RcKernelMode;

typedef struct {
    uint64_t calls;
    uint64_t sync_ns;
    uint64_t encode_ns;
    uint64_t module_ns;
    uint64_t decode_ns;
    uint64_t rule_apps;
} RcKernelStats;

/* The mode of a kernel's entry of checked execution: reference runs the
 * compiled module, fast the native kernel, checked both.  An entry left as
 * built runs its default, reference for every kernel (lib/checked_routes.data,
 * checked by test-checked-registry). */
static inline RcKernelMode rc_kernel_mode_of(CettaCheckRoute entry) {
    if (!CETTA_CHECK_ACTIVE(entry)) return RC_KERNEL_COMPILED;
    /* A named comparison is owned by the document driver. Use only
     * the primitive operations here, without starting a second pair. */
    if (cetta_check_engines(entry).compare) return RC_KERNEL_NATIVE_ORACLE;
    switch (cetta_check_mode(entry)) {
    case CETTA_CHECK_MODE_FAST: return RC_KERNEL_NATIVE_ORACLE;
    case CETTA_CHECK_MODE_CHECKED: return RC_KERNEL_DIFF;
    default: return RC_KERNEL_COMPILED;
    }
}

#endif /* RC_KERNEL_MODE_H */
