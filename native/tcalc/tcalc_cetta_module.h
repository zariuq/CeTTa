/* tcalc_cetta_module.h - tcalc as a module of MeTTa, (import! &self tcalc);
 * see tcalc_cetta_module.c and lib/tcalc.metta. */
#ifndef CETTA_TCALC_CETTA_MODULE_H
#define CETTA_TCALC_CETTA_MODULE_H

#include "atom.h"
#include "call_outcome.h"
#include "session.h"
#include "space.h"

#include <stdbool.h>
#include <stdint.h>

struct CettaLibraryContext;
struct TcalcProofStream;
struct TcalcPlanner;

/* Optional policy supplied by the embedding host. The module borrows
 * the callback table for the duration of a planned outcome request. */
const struct TcalcPlanner *cetta_tcalc_host_planner(void) __attribute__((weak));

/* Open a single-successor expansion. On success either a reader or
 * an ordinary refusal is returned. Both null means the selected
 * discipline requires whole-step execution. */
struct TcalcStep;
bool cetta_tcalc_step_open(Arena *a, Atom **args, struct TcalcStep **reader, Atom **refused);
Atom *cetta_tcalc_step_result(Arena *a, struct TcalcStep *reader);

/* Retained contextual proof discovery, with the same spelling of
 * returned terms as tcalc:outcomes. The caller owns the reader. */
typedef enum {
    CETTA_FRONTIER_CLAIMS, CETTA_FRONTIER_OUTCOMES, CETTA_FRONTIER_PROBES
} CettaFrontierMode;
struct TcalcProofStream *cetta_tcalc_frontier_open(Arena *a, const Atom *source,
                                                   uint64_t budget, CettaFrontierMode mode, Atom **refused);
Atom *cetta_tcalc_frontier_page(Arena *a, struct TcalcProofStream *reader,
                                uint64_t count, uint64_t advances);

typedef enum {
    CETTA_TCALC_OBSERVE_MULTISET = 0,            /* Exact MeTTa answer multiset (explicit) */
    CETTA_TCALC_OBSERVE_PRESENCE = 1,            /* Presence-only set store (e.g. unique) */
    CETTA_TCALC_OBSERVE_MULTISET_AUTO_EARLY = 2, /* Evaluator route before prepared_pure */
    CETTA_TCALC_OBSERVE_MULTISET_AUTO = 3,       /* Evaluator route after prepared_pure */
} CettaTcalcObservation;

/* True only when CETTA_TCALC_EVAL=always (2) was requested. */
bool cetta_tcalc_eval_mode_is_always(void) __attribute__((weak));

/* Zero-allocation syntactic eligibility check for AUTO / AUTO_EARLY: returns
 * false when HEAD in SPACE cannot trigger compiled evaluation in the requested
 * mode (e.g. effectful, reserved, equation-free, or non-branching under EARLY),
 * letting the evaluator skip argument substitution and cache lookup cleanly. */
bool cetta_tcalc_space_head_auto_eligible(Space *space, SymbolId head,
                                          CettaLanguageId language_id,
                                          unsigned rule_forms,
                                          bool early)
    __attribute__((weak));

/* Try evaluating CALL against SPACE using cached demand-driven tcalc rules
 * guarded by per-head version counters.  Returns true and populates *OUT with
 * exact answers for OBSERVATION in LANGUAGE_ID when CALL is in the compiled
 * fragment; returns false when CALL must run on the interpreter. */
bool cetta_tcalc_space_try_eval(struct CettaLibraryContext *ctx, Space *space,
                                Arena *a, Atom *call,
                                CettaLanguageId language_id,
                                CettaTcalcObservation observation,
                                CettaCallOutcome *out)
    __attribute__((weak));

/* The module's operations, heads __cetta_lib_tcalc_load, _outcomes, _planned_outcomes, _step,
 * _query, _space_eval, _space_program, and _space_cache_stats.  False for a
 * head it does not know. */
bool cetta_tcalc_module_call(struct CettaLibraryContext *ctx, Space *space, Arena *a,
                             Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out);

#endif
