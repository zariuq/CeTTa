/* tcalc_parallel.h - read-only-prefix parallel batch runner for Transform sessions.
 *
 * Uses the shared MAM prefix-wave protocol (native/mam/cetta_mam_prefix_wave.h)
 * to execute contiguous waves of read-only Transform session commands across
 * worker-private TcalcSession instances while serializing every state-mutating
 * command (terms, release, given, extend, lemma, ask, refusals, ask-command,
 * fire) as an explicit prefix barrier. Output streams, exit status, and first
 * failure provenance are strictly deterministic across 1, 2, 4, and 8 threads.
 */
#ifndef CETTA_TCALC_PARALLEL_H
#define CETTA_TCALC_PARALLEL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "tcalc_cli.h"
#include "../mam/cetta_mam_prefix_wave.h"

enum {
    TCALC_BATCH_OK          = 0,
    TCALC_BATCH_NO_MEMORY   = 1,
    TCALC_BATCH_REFUSED     = 2,
    TCALC_BATCH_INTERRUPTED = 3
};

typedef struct {
    uint32_t            threads;              /* 0 uses CETTA_TCALC_THREADS (default 1) */
    size_t              max_wave;             /* 0 defaults to 64 */
    size_t              worker_stack_bytes;   /* 0 uses OS default */
    bool                stop_on_error;        /* true: stop at earliest status==2 refusal */
    bool                allow_serial_fallback;/* true: degrade to 1 thread if pool init fails */
    CettaMamCommitMode  commit_mode;          /* COMMIT_PREFIX or COMMIT_ATOMIC_WAVE */
    CettaMamInterruptFn interrupt_fn;
    void               *interrupt_ctx;
} TcalcBatchOptions;

/* Reads CETTA_TCALC_THREADS (clamped to [1, 64]); defaults to 1 when unset. */
uint32_t tcalc_parallel_default_threads(void);

/* Returns true iff the command's head is a strictly read-only Transform session
 * query/verification form that cannot mutate tables, lines, signature, or store. */
bool tcalc_command_is_readonly(TcText command);

/* Executes commands[0 .. ncommands-1] against a session opened from `program`
 * with exact deterministic stdout/stderr and exit-status parity across thread
 * counts. Returns TCALC_BATCH_{OK,NO_MEMORY,REFUSED,INTERRUPTED}. */
int tcalc_session_run_batch(const char *program, size_t program_len, const char *profile,
                            const TcText *commands, size_t ncommands,
                            const TcalcBatchOptions *opts, FILE *out, FILE *err,
                            CettaMamPrefixReport *out_report, CettaMamPrefixStats *out_stats);

/* An ordered list of queries in a parsed file. The coordinator owns
 * the first session. Each replica reads the same source with the same
 * syntax, profile and version. The parsed table is used for classification
 * on the coordinator only. */
typedef struct {
    const char *text;
    size_t length;
    const char *syntax, *profile, *version;
    const struct TcJudgments *parsed;
} TcalcQueryFile;

TcalcSession *tcalc_open_query_replica(const TcalcQueryFile *, FILE *sink, int *status);
CettaMamPrefixReport tcalc_run_query_batch(const TcalcQueryFile *, TcalcSession *coordinator,
                                           TcalcBatchOptions, FILE *out, FILE *err);

#endif /* CETTA_TCALC_PARALLEL_H */
