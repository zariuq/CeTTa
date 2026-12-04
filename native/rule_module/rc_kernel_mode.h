/* rc_kernel_mode.h - shared kernel-mode switch and statistics for rulec-compiled kernels.
 *
 * Every kernel built on this component defaults to its rulec-compiled module
 * (RC_KERNEL_COMPILED = 0).  The hand-written native C kernel is reachable only
 * through explicit test-only oracle modes:
 *   - diff          run compiled and native oracle side by side, refusing on any disagreement
 *   - native-oracle run the hand-written native oracle alone (differential / timing tests)
 *
 * Plain "native" or "compiled" spellings are intentionally rejected so the native
 * oracle never reads like a peer backend choice.
 */
#ifndef RC_KERNEL_MODE_H
#define RC_KERNEL_MODE_H

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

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

static inline const char *rc_kernel_mode_name(RcKernelMode mode) {
    switch (mode) {
    case RC_KERNEL_COMPILED: return "compiled";
    case RC_KERNEL_NATIVE_ORACLE: return "native-oracle";
    case RC_KERNEL_DIFF: return "diff";
    }
    return "unknown";
}

/* Parse a mode value string.  Accepts ONLY "diff" and "native-oracle". */
static inline bool rc_kernel_mode_parse_value(const char *val, RcKernelMode *out) {
    if (!val || !out)
        return false;
    if (strcmp(val, "diff") == 0) {
        *out = RC_KERNEL_DIFF;
        return true;
    }
    if (strcmp(val, "native-oracle") == 0) {
        *out = RC_KERNEL_NATIVE_ORACLE;
        return true;
    }
    return false;
}

/* Parse a CLI flag (--kernel=diff or --kernel=native-oracle). */
static inline bool rc_kernel_mode_parse_flag(const char *arg, RcKernelMode *out) {
    static const char prefix[] = "--kernel=";
    if (!arg || strncmp(arg, prefix, sizeof(prefix) - 1u) != 0)
        return false;
    return rc_kernel_mode_parse_value(arg + (sizeof(prefix) - 1u), out);
}

/* Parse an environment variable (e.g. MG_KERNEL, HOL_KERNEL).
 * If unset or empty, leaves *out unchanged and returns true.
 * If set to an unknown value, prints a diagnostic to stderr and returns false. */
static inline bool rc_kernel_mode_parse_env(const char *env_var, const char *tool_name,
                                            RcKernelMode *out) {
    if (!env_var || !out)
        return true;
    const char *v = getenv(env_var);
    if (!v || !*v)
        return true;
    if (rc_kernel_mode_parse_value(v, out))
        return true;
    fprintf(stderr, "%s: unknown %s='%s' (expected 'diff' or 'native-oracle')\n",
            tool_name ? tool_name : "kernel", env_var, v);
    return false;
}

#endif /* RC_KERNEL_MODE_H */
