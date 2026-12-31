/* tcalc_cli.h - running a tcalc program: `cetta --lang tcalc [--profile P] FILE`.
 *
 * The program is written in tcalc's own notation (.tcalc), in f1r3lang
 * notation (.rho) or in CHR notation (.chr); see tcalc_notation.h.  The syntax
 * named by --syntax, or else the file's suffix, chooses the notation.
 *
 * The profile is a tuple of axis settings separated by ';' or ',':
 *   step=one|round|synchronous|joint|every|maximal|unique|all
 *   ask=after-tells|before-tells   space=multiset|set   matches=symmetric|keys
 *   backend=c|x86-flat             observe=outcomes|run  budget=N
 *   oslf=auto|reference            (reference bypasses a supplied planner)
 *   region=NAME+NAME...            (every, unique: the rules they range over)
 * A setting overrides the program's own declaration of that axis.  When no
 * step is named, by the profile or the program, the program runs under every
 * step and each interpretation is printed with its outcomes. */
#ifndef CETTA_TCALC_CLI_H
#define CETTA_TCALC_CLI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "tcalc_core.h"
#include "tcalc_syntax.h"

/* Exit status: 0 the outcomes were printed (also when a budget ran out, which
 * the output says); 2 the program or the profile was refused;
 * 1 memory ran out.  `syntax` is "tcalc", "rho" or "chr"; NULL is "tcalc". */
int tcalc_run_text(const char *text, size_t length, const char *syntax, const char *profile,
                   FILE *out, FILE *err);
/* Opt-in parallel-prefix wave execution for judgment-command programs when
 * threads >= 2; threads <= 1 or non-command programs run identically to
 * tcalc_run_text. */
int tcalc_run_text_threads(const char *text, size_t length, const char *syntax, const char *profile,
                           uint32_t threads, bool (*interrupted)(void),
                           FILE *out, FILE *err);
/* Work available to a caller supplying a profile and no program override.
 * Invalid settings report the same diagnostic as the runner. */
bool tcalc_profile_budget(const char *profile, uint64_t *budget, FILE *err);

/* Pausable discovery on one step-one Transform program or one closed
 * contextual proof question. Transform discovery returns the same
 * steps as shortest=answer,record=steps, one state per tick. A reader
 * can be copied without copying the term table. Readers of the same
 * search must be serialized except for release of different readers.
 * A tick may make progress without a claim. */
typedef struct TcalcProofStream TcalcProofStream;
typedef enum {
    TC_STREAM_ACTIVE, TC_STREAM_DONE, TC_STREAM_INCOMPLETE, TC_STREAM_FAILED
} TcalcStreamState;
typedef struct {
    TcalcStreamState state;
    uint64_t advances, claims, spent, remaining;
    bool outcomes;
    uint64_t reached, terminals;
    bool probes;
    uint64_t met, decided;
} TcalcStreamView;
TcalcProofStream *tcalc_stream_open(const char *text, size_t length, uint64_t budget, FILE *err, int *status);
/* One selected outcome interpretation. A visit expands at most one
 * reached state. Only the final visit emits the whole sorted report,
 * including the completion and cycle flags. */
TcalcProofStream *tcalc_outcomes_open(const char *text, size_t length, uint64_t budget,
                                    FILE *err, int *status);
TcalcProofStream *tcalc_probes_open(const char *text, size_t length, uint64_t budget,
                                  FILE *err, int *status);
bool tcalc_stream_visit(TcalcProofStream *reader, FILE *out, bool *emitted);
TcalcProofStream *tcalc_stream_copy(const TcalcProofStream *reader);
TcalcStreamView tcalc_stream_view(const TcalcProofStream *reader);
/* Contextual proof readers additionally support direct access to terms. */
bool tcalc_stream_next(TcalcProofStream *reader, TcTerm *claim);
bool tcalc_stream_write(const TcalcProofStream *reader, TcTerm claim, FILE *out);
void tcalc_stream_close(TcalcProofStream *reader);
/* Reconstruct one listing of closed typed proof claims, checking each claim
 * in its source program. The listing budget determines coverage. Each proof
 * has its own check allowance so replay does not shorten that enumeration. */
int tcalc_checked_listing(const char *text, size_t length, uint64_t budget, uint64_t check_allowance,
                           FILE *out, FILE *err);

/* A program that is read once and answers one operation after the other
 * (TcJudgmentSession). NULL, with the exit status of a refusal, where it
 * declares no judgments, brings its own questions, or does not hold. */
typedef struct TcalcSession TcalcSession;
TcalcSession *tcalc_session_open(const char *text, size_t length, const char *profile, FILE *out, FILE *err, int *status);
TcalcSession *tcalc_session_open_typed(const char *text, size_t length, const char *signature, size_t size,
                                       const char *profile, FILE *err, int *status);
TcJudgmentSession *tcalc_session_tables(TcalcSession *session);
TcJudgmentSession *tcalc_session_judgments(TcalcSession *session);
/* One command as text, with its answer or its error written. */
int tcalc_session_command(TcalcSession *session, const char *text, size_t length, FILE *out, FILE *err);
void tcalc_session_close(TcalcSession *session);

/* As tcalc_run_text on a file; a NULL syntax is the one the suffix names. */
int cetta_tcalc_run_file(const char *path, const char *profile,
                         const char *syntax);
int cetta_tcalc_run_file_threads(const char *path, const char *profile,
                                 const char *syntax, uint32_t threads, bool (*interrupted)(void));

/* Execution uses the same work units as tc_outcomes_work. Every attempted
 * execution belongs to exactly one phase. discarded is a subset of those
 * charges. Planning counts static inspections, outside the execution cap. */
typedef struct {
    uint64_t planning;
    uint64_t parallel, prefix, residual, ordinary;
    uint64_t discarded;
    uint64_t indexed;   /* count of direct key probes, independent of work */
    uint64_t skipped;   /* rule visits saved by unchanged negative probes */
} TcalcWork;

static inline uint64_t tcalc_work_add(uint64_t a, uint64_t b) {
    return b > UINT64_MAX - a ? UINT64_MAX : a + b;
}

static inline uint64_t tcalc_work_spent(TcalcWork w) {
    return tcalc_work_add(tcalc_work_add(w.parallel, w.prefix),
                          tcalc_work_add(w.residual, w.ordinary));
}

/* An exploration done by another store than tcalc's own (tcalc_space.c: the
 * atoms in a native CeTTa space), reported for printing as tc_explore's
 * outcomes are printed.  outcome[i] holds atom_count[i] atoms, terms of the
 * program's table unless the report supplies its own table. */
typedef struct {
    size_t outcomes;
    const TcTerm *const *outcome;
    const size_t *atom_count;
    uint32_t spellings;
    uint64_t states, work;
    bool finished, cyclic, memory_ok;
    /* A client can keep the result in a separate term table. The
     * table and its occurrence spellings stay alive until report_free. */
    const TcTerms *terms;
    TcalcWork charges;  /* optional breakdown, including declined attempts */
} TcalcReport;

typedef struct {
    /* Whether the store holds the run of this interpretation.  tcalc's own
     * store explores one it does not hold, and prints the same lines. */
    bool (*runs)(void *env, TcProgram *program, const TcInterpretation *how);
    /* The exploration; false when memory ran out, or with *declined set when
     * the run made an atom the store does not hold.  A declined run prints
     * nothing. Set report->work even then so the next store receives
     * only the remaining allowance. */
    bool (*explore)(void *env, TcProgram *program, const TcInterpretation *how,
                    TcalcReport *report, bool *declined);
    int (*judgments)(void *env, TcJudgments *judgments, TcProgram *program,
                     const TcInterpretation *how, FILE *out, FILE *err);
    void (*report_free)(void *env, TcalcReport *report);
    void *env;
    bool automatic;
    /* A client whose evidence concerns one fixed policy must not claim
     * one component of an all-interpretations request. */
    bool single_policy;
} TcalcExplorer;

/* Optional planning on an already elaborated, fixed interpretation.
 * The program and its term arena are borrowed and stay unchanged. A
 * proposal stages all results privately. On refusal or an incomplete
 * report the ordinary explorer receives only the unspent allowance.
 * Report work even when try_run returns false. Release
 * the zero-initialized plan after each attempt, including refusals. */
typedef struct {
    TcalcReport report;
    void *owner;
} TcalcPlan;

typedef struct TcalcPlanner {
    bool (*try_run)(TcProgram *program, const TcInterpretation *how,
                    uint32_t workers, TcalcPlan *plan, FILE *err);
    void (*release)(TcalcPlan *plan);
    /* Optional diagnostic after any fallback, under the same policy. */
    void (*account)(TcalcWork charges, FILE *err);
} TcalcPlanner;

typedef struct {
    bool rigid_free_collections;   /* read free collection atoms as fixed constants */
    const TcalcPlanner *planner;    /* NULL keeps ordinary search */
    const TcalcExplorer *fallback;  /* NULL uses Transform's own store */
    uint32_t workers;               /* 0 and 1 select a single worker */
    bool (*interrupted)(void);      /* polling for concurrent judgment commands */
    TcalcWork *receipt;            /* optional, one fixed outcome policy */
} TcalcRunOptions;

int tcalc_run_text_options(const char *text, size_t length, const char *syntax,
                           const char *profile,
                           const TcalcRunOptions *options, FILE *out, FILE *err);
int cetta_tcalc_run_file_options(const char *path, const char *profile,
                                const char *syntax, const TcalcRunOptions *options);

/* As tcalc_run_text with an optional exploration strategy on the same
 * source snapshot. A strategy may decline any interpretation. */
int tcalc_run_text_with(const char *text, size_t length, const char *syntax,
                        const char *profile,
                        const TcalcExplorer *explorer, FILE *out, FILE *err);

/* Inspect the same elaborated tcalc program and effective policy as the
 * runner without taking a step. Program and interpretation are borrowed
 * for the callback. With all_steps, no single step policy is selected.
 * With query, the caller is requesting a proof or judgment observation. */
typedef int (*TcalcInspect)(void *env, const TcProgram *program, const TcTerms *terms,
                            const TcInterpretation *how, bool all_steps, bool query);
int tcalc_inspect_text(const char *text, size_t length, TcalcInspect visit,
                       void *env, FILE *err);

/* As cetta_tcalc_run_file, each interpretation explored by EXPLORER. */
int cetta_tcalc_run_file_with(const char *path, const char *profile,
                              const char *syntax, const TcalcExplorer *explorer);
/* A step-one request owns the parsed source, state and provisional
 * successors. Status zero with no scan means a different discipline.
 * A visit returns true while work remains. Write only after the last. */
typedef struct TcalcStep TcalcStep;
TcalcStep *tcalc_step_open(const char *program, size_t length, const char *state, size_t state_length,
                           const char *profile, FILE *err, int *status);
bool tcalc_step_visit(TcalcStep *step);
bool tcalc_step_write(TcalcStep *step, FILE *out);
void tcalc_step_close(TcalcStep *step);

/* One step of a program (canonical form) from a state, atoms alone in the
 * canonical form: for each interpretation, a line (successor ATOM ...) per
 * state reached, (ambiguous (matches N) ATOM ...) under unique, and
 * (stepped (successors K) (finished B)).  Exit status as above. */
int tcalc_step_text(const char *program, size_t length, const char *state, size_t state_length,
                    const char *profile, FILE *out, FILE *err);
/* As above with one exclusively owned slot, initially NULL. A call may
 * keep the parsed theory for another state with the same source and profile. */
typedef struct TcalcStepProgram TcalcStepProgram;
int tcalc_step_reuse(TcalcStepProgram **slot, const char *program, size_t length, const char *state,
                     size_t state_length, const char *profile, FILE *out, FILE *err);
/* Explore with extra initial atoms in STATE. A NULL slot requests a fresh read. */
int tcalc_outcomes_with(TcalcStepProgram **slot, const char *program, size_t length, const char *state,
                        size_t state_length, const char *profile, FILE *out, FILE *err);
void tcalc_step_free(TcalcStepProgram *step);
/* The atoms a read of `pattern` (a term in the canonical form, its $x the
 * read's own unknowns) can select in each outcome: for each interpretation, a
 * line (answers (outcome ATOM ...) ATOM ...) per outcome and the explored
 * line. */
int tcalc_query_text(const char *program, size_t length, const char *pattern, size_t pattern_length,
                     const char *profile, FILE *out, FILE *err);
/* Prints the join plans of the program of a file (tc_program_print_plans),
 * written in `syntax` (NULL: the one its suffix names).  Exit status as
 * above. */
int cetta_tcalc_plans_file(const char *path, const char *syntax);
/* Prints the program of a file, written in syntax `from`, in syntax `to`
 * (tcalc, rho or chr), by way of the canonical form.  Exit status as above. */
int cetta_tcalc_translate_file(const char *path, const char *from, const char *to);

#endif
