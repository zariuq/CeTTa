/* tcalc_rendezvous.h - keyed reflective rendezvous engine for tcalc.
 *
 * Phase 1: single-threaded zero-replan keyed index for ground `await` and
 * `whenever` actors backed directly by CettaShardedRendezvous. */
#ifndef CETTA_TCALC_RENDEZVOUS_H
#define CETTA_TCALC_RENDEZVOUS_H

#include "tcalc_records.h"
#include "tcalc_binder.h"
#include "../../src/space_observer.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum {
    TC_REND_MAX_ARGS = 16,
    TC_REND_MAX_KEYS = 8,
    TC_REND_MAX_LOCALS = 8
};

typedef enum {
    TC_REND_OK = 0,
    TC_REND_NOT_ACTION = 1,
    TC_REND_DECLINED = 2,
    TC_REND_FALLBACK = 3,
    TC_REND_BUDGET = 4,
    TC_REND_OOM = 5
} TcRendezvousStatus;

/* Classified keyed reflective action (`await` or `whenever`). */
typedef struct TcKeyedAction {
    TcTerm code;                               /* canonical ground action atom */
    TcTerm msg_head;                           /* TC_SYMBOL head of the take pattern */
    uint8_t msg_arity;                         /* pattern arg count k in 1..16 */
    uint8_t key_count;                         /* ground key arg count in 0..8 */
    uint8_t locals;                            /* distinct binder count in 0..8 */
    bool persistent;                           /* true for whenever, false for await */
    uint16_t key_mask;                         /* bit j set iff arg j (0..k-1) is a ground key */
    TcTerm keys[TC_REND_MAX_KEYS];             /* ground key terms in ascending arg order */
    uint8_t payload_pos[TC_REND_MAX_LOCALS];   /* local l -> arg index j (item j+1) */
    uint32_t make_count;                       /* number of make templates (0..M) */
    TcTerm *raw_makes;                         /* templates with de Bruijn indices */
} TcKeyedAction;

typedef struct TcRendezvousIndex TcRendezvousIndex;

/* True iff any fixed rule in `v` matches `head` (or has a non-rigid pattern). */
bool tc_rendezvous_head_blocked(const TcTerms *t, const ProgramView *v, TcTerm head);

/* Exact admission and observer-coarsening check for the keyed engine.
 * - `canonical_min == true` preserves exact `RUN_SCHEDULE_CANONICAL` traces
 *   (accepting `TC_OBSERVE_RUN` / `TC_OBSERVE_FINAL` and licensing up to
 *   `SPACE_OBSERVER_TIMED`).
 * - `canonical_min == false` requires `TC_OBSERVE_FINAL` and licenses only
 *   order-insensitive final-bag observations (`SPACE_OBSERVER_BAG` and
 *   coarser: `BAG`, `COUNT`, `PRESENCE`, `ABSENCE`), rejecting `TIMED`,
 *   `ORDERED`, and `FIRST`. */
bool tc_rendezvous_program_eligible(const TcTerms *t,
                                    const ProgramView *v,
                                    const TcInterpretation *how,
                                    bool canonical_min,
                                    SpaceObserverKind requested);

/* Lifecycle: validates `v`'s normalization laws, installs them onto `t` for
 * the duration of the index, and restores the previous snapshot on
 * `tc_rendezvous_free`. */
TcRendezvousIndex *tc_rendezvous_new(TcTerms *t, const ProgramView *v);
void tc_rendezvous_free(TcRendezvousIndex *idx);

/* Normalizes `code` under active norms (if any), then classifies and memoizes
 * a ground atom as a keyed `await`/`whenever`.
 * Returns TC_REND_OK (with `*out_action`), TC_REND_NOT_ACTION (ordinary data),
 * TC_REND_DECLINED (reflective atom outside keyed fragment), or TC_REND_OOM. */
TcRendezvousStatus tc_rendezvous_classify_action(TcRendezvousIndex *idx,
                                                 TcTerm code,
                                                 const TcKeyedAction **out_action);

/* Incremental multiset mutations. Both `add_atom` and `remove_atom` normalize
 * under active norms and unpack open-carrier atoms symmetrically and
 * transactionally (all-or-nothing on validation, overflow, or missing copies). */
TcRendezvousStatus tc_rendezvous_add_atom(TcRendezvousIndex *idx,
                                          TcTerm atom,
                                          uint32_t copies);
TcRendezvousStatus tc_rendezvous_add_atoms(TcRendezvousIndex *idx,
                                           const TcTerm *atoms,
                                           size_t count);
TcRendezvousStatus tc_rendezvous_remove_atom(TcRendezvousIndex *idx,
                                             TcTerm atom,
                                             uint32_t copies);

/* Fires one enabled (waiter, message) pair.
 * - `canonical_min == false`: O(1) fire from the head active bucket.
 * - `canonical_min == true`: exact lex-min canonical state order. */
TcRendezvousStatus tc_rendezvous_fire_one(TcRendezvousIndex *idx,
                                          bool canonical_min,
                                          uint64_t *budget_remaining,
                                          bool *out_fired);

/* Runs until quiescence (`active == 0`), budget exhaustion, or fallback. */
TcRendezvousStatus tc_rendezvous_run_to_quiescence(TcRendezvousIndex *idx,
                                                   bool canonical_min,
                                                   uint64_t *budget_remaining,
                                                   bool *out_quiescent,
                                                   bool *out_fallback);

/* Returns a newly malloc'd sorted array of all live atoms (with multiplicity),
 * matching `tc_outcome_atoms` canonical ordering. Caller frees the array. */
TcTerm *tc_rendezvous_snapshot_atoms(const TcRendezvousIndex *idx,
                                     size_t *out_count);

/* Counters and diagnostics. */
uint64_t tc_rendezvous_active_buckets(const TcRendezvousIndex *idx);
uint64_t tc_rendezvous_total_buckets(const TcRendezvousIndex *idx);
uint64_t tc_rendezvous_total_atoms(const TcRendezvousIndex *idx);
uint64_t tc_rendezvous_steps_fired(const TcRendezvousIndex *idx);
uint64_t tc_rendezvous_action_cache_hits(const TcRendezvousIndex *idx);
uint64_t tc_rendezvous_action_cache_misses(const TcRendezvousIndex *idx);

#endif /* CETTA_TCALC_RENDEZVOUS_H */
