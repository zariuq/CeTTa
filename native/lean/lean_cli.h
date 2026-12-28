/* lean_cli.h - options of `cetta --lang lean` and of the readers behind it. */
#ifndef CETTA_LEAN_CLI_H
#define CETTA_LEAN_CLI_H

#include <stdbool.h>
#include <stdint.h>

/* Which axioms a history may assume: Lean's standard ones, any, or none. */
typedef enum {
    CETTA_LEAN_PROFILE_STANDARD = 0,
    CETTA_LEAN_PROFILE_OPEN,
    CETTA_LEAN_PROFILE_SEALED
} CettaLeanProfile;

typedef struct {
    CettaLeanProfile profile;
    const char      *root_name;
    const char      *emit_mmb;
    const char      *check_mmb;
    const char      *emit_leanb;  /* write the export in its compact form instead of checking it */
    uint64_t         max_steps;
    uint32_t         num_threads;
    bool             explain;
    bool             count_only;
    bool             no_results;
    bool             statistics;
    bool             per_declaration;
} CettaLeanCliOpts;

/* Bound uninterrupted work between successful declaration checks.
 * A caller-specified budget instead bounds the whole input stream. */
#define CETTA_LEAN_DECLARATION_WORK UINT64_C(50000000)

#endif /* CETTA_LEAN_CLI_H */
