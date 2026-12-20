/* lean_cli.h - CLI entry point for `cetta --lang lean`. */
#ifndef CETTA_LEAN_CLI_H
#define CETTA_LEAN_CLI_H

#include <stdbool.h>
#include <stdint.h>

typedef enum {
    CETTA_LEAN_PROFILE_STANDARD = 0,
    CETTA_LEAN_PROFILE_OPEN,
    CETTA_LEAN_PROFILE_SEALED,
    CETTA_LEAN_PROFILE_VERICORE,
    CETTA_LEAN_PROFILE_VERICORE_OPEN,
    CETTA_LEAN_PROFILE_VERICORE_SEALED,
    CETTA_LEAN_PROFILE_CHECKED,
    CETTA_LEAN_PROFILE_C11
} CettaLeanProfile;

typedef struct {
    CettaLeanProfile profile;
    const char      *root_name;
    const char      *emit_mmb;
    const char      *check_mmb;
    const char      *argv0;
    uint64_t         max_steps;
    bool             verified_tcalc;
    bool             allow_unsafe;
    bool             allow_partial;
    bool             explain;
    bool             count_only;
    bool             no_results;
    bool             statistics;
    bool             per_declaration;
} CettaLeanCliOpts;

/* Bound uninterrupted work between successful declaration checks.
 * A caller-specified budget instead bounds the whole input stream. */
#define CETTA_LEAN_DECLARATION_WORK UINT64_C(50000000)

int cetta_lean_run_file(const char *path, const CettaLeanCliOpts *opts);

#endif /* CETTA_LEAN_CLI_H */
