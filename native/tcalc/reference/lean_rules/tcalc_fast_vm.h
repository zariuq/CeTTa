/* Ordered interpreter for ground-store Transform rules.
 *
 * The comparison checker uses this VM to execute a .tcalc catalogue.
 * Terms are hash-consed, and binder shifts and substitutions are memoized
 * during each operation. Reads and guards use occurrence indexes to select
 * candidates. A pattern can require testing several occurrences.
 */
#ifndef TCALC_FAST_VM_H
#define TCALC_FAST_VM_H

#include "../tcalc_engine.h"
#include "../../tcalc_solver.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef struct tcalc_fast_vm tcalc_fast_vm;
typedef uint32_t fv_term;

typedef struct {
  uint64_t steps;
  uint64_t subst_calls;
  uint64_t subst_pruned;
  uint64_t nodes_interned;
  bool     unsupported;
} tcalc_fast_stats;

/* Create a fast VM bound to an existing `tr_ctx` (for symbol IDs & import)
 * and `tc_program`. Returns NULL if any rule uses unsupported features
 * (tells, apart, stored schemas, TR_G_COLLECT, >128 locals). */
tcalc_fast_vm *tcalc_fast_vm_create(tr_ctx *tctx, const tc_program *prog);
void tcalc_fast_vm_destroy(tcalc_fast_vm *vm);

/* Import a `tr_term` into the VM (DAG-memoized) and export back to `tr_ctx`. */
fv_term tcalc_fast_vm_import(tcalc_fast_vm *vm, tr_term t);
tr_term tcalc_fast_vm_export(tcalc_fast_vm *vm, fv_term t);

/* Insert a ground occurrence into `space`. */
bool tcalc_fast_vm_insert(tcalc_fast_vm *vm, uint32_t space, tr_term label);

/* Run up to `max_steps` single-step firings until quiescence or budget hit. */
size_t tcalc_fast_vm_run(tcalc_fast_vm *vm, size_t max_steps);

/* Inspect and consume live occurrences in a space (e.g. SP_OUT verdicts). */
size_t tcalc_fast_vm_space_count(const tcalc_fast_vm *vm, uint32_t space);
bool tcalc_fast_vm_take_first(tcalc_fast_vm *vm, uint32_t space, tr_term *out_tr_label);

/* Iterate over live occurrences in a space; returns false when exhausted. */
bool tcalc_fast_vm_space_get(tcalc_fast_vm *vm, uint32_t space, size_t index, tr_term *out_tr_label);

/* O(1) indexed queries for metadata/axiom inspection (no domain semantics). */
bool tcalc_fast_vm_find_by_key(tcalc_fast_vm *vm, uint32_t space, uint32_t head_sym,
                               tr_term arg0_tr, tr_term *out_tr_label);
size_t tcalc_fast_vm_list_by_head(tcalc_fast_vm *vm, uint32_t space, uint32_t head_sym,
                                  tr_term **out_labels);

/* Read statistics. */
void tcalc_fast_vm_get_stats(const tcalc_fast_vm *vm, tcalc_fast_stats *out);

#ifndef TCALC_FIRE_OBS_FN_DEFINED
#define TCALC_FIRE_OBS_FN_DEFINED
/* Optional firing observer callback invoked after each committed rule firing.
 * Default is NULL (zero overhead). `watch_rules` (if non-NULL) is a boolean
 * array of length `prog->nrules`; rules with `watch_rules[ri] == 0` are skipped
 * without exporting terms. */
typedef void (*tcalc_fire_obs_fn)(void *ud, size_t rule_idx,
                                  const tr_term *takes, size_t ntakes,
                                  const tr_term *reads, size_t nreads,
                                  const tr_term *makes, const uint32_t *make_spaces,
                                  size_t nmakes);
#endif

void tcalc_fast_vm_set_observer(tcalc_fast_vm *vm, tcalc_fire_obs_fn fn, void *ud,
                                const uint8_t *watch_rules);

/* Ensure future fresh names allocated by `vm` have index >= `min_fresh`. */
void tcalc_fast_vm_set_min_fresh(tcalc_fast_vm *vm, uint64_t min_fresh);

/* Dump live occurrences in `space` to `out` (for --trace-stuck debugging). */
void tcalc_fast_vm_dump_space(tcalc_fast_vm *vm, uint32_t space, FILE *out, size_t limit);

#endif /* TCALC_FAST_VM_H */
