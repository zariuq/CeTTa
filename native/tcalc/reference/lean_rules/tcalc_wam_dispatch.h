/* Candidate indexes for the reference Transform scheduler.
 *
 * The rule index uses the first take's space, head and first argument head.
 * The occurrence index uses the space, head and first argument term.
 * Completed candidates go to tr_fire_ext for a firing decision and state
 * update through the selected C11, x86 or checked backend.
 */
#ifndef TCALC_WAM_DISPATCH_H
#define TCALC_WAM_DISPATCH_H

#include "../tcalc_engine.h"
#include "../../tcalc_solver.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct tcalc_wam tcalc_wam;

typedef struct {
  size_t steps;
  size_t vericore_admitted;
  size_t vericore_declined;
  size_t host_admitted;
  size_t checked_admitted;
} tcalc_wam_stats;

tcalc_wam *tcalc_wam_new(tr_state *st, const tc_program *prog);
void tcalc_wam_free(tcalc_wam *w);

/* Notify the dispatcher after external mutations (e.g., inserting a fresh goal
 * or consuming an output occurrence outside tcalc_wam_run). */
void tcalc_wam_notify_add(tcalc_wam *w, tr_occ id);
void tcalc_wam_notify_remove(tcalc_wam *w, tr_occ id);
void tcalc_wam_sync(tcalc_wam *w);

/* Run up to max_steps single-rule firings (TC_STEP_ONE, TC_STORE_MULTISET).
 * Returns the number of admitted steps executed. */
size_t tcalc_wam_run(tcalc_wam *w, size_t max_steps);

void tcalc_wam_get_stats(const tcalc_wam *w, tcalc_wam_stats *out);

#ifndef TCALC_FIRE_OBS_FN_DEFINED
#define TCALC_FIRE_OBS_FN_DEFINED
typedef void (*tcalc_fire_obs_fn)(void *ud, size_t rule_idx,
                                  const tr_term *takes, size_t ntakes,
                                  const tr_term *reads, size_t nreads,
                                  const tr_term *makes, const uint32_t *make_spaces,
                                  size_t nmakes);
#endif

void tcalc_wam_set_observer(tcalc_wam *w, tcalc_fire_obs_fn fn, void *ud,
                            const uint8_t *watch_rules);

#endif /* TCALC_WAM_DISPATCH_H */
