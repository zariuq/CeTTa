/* lean_parallel.h - opt-in prefix-scoped parallel wave checking for Shared Lean.
 *
 * Uses the shared MAM read-only-prefix wave protocol (cetta_mam_prefix_wave.h)
 * with TcTerms read-only-prefix overlays and prefix-scoped declaration limits
 * (wk->count = item->decl_idx) so long runs of theorems, opaques, axioms, and
 * ordinary definitions check concurrently over a frozen master store while
 * preserving strict serial-prefix equivalence, earliest-line refusal provenance,
 * worker-local positive-history reuse, and full --explain diagnostics.
 */
#ifndef CETTA_LEAN_PARALLEL_H
#define CETTA_LEAN_PARALLEL_H

#include "lean_kernel.h"

typedef struct LeanWaveDriver LeanWaveDriver;

typedef bool (*LeanSerialAdmitFn)(void *stream_ctx, const LeanDecl *decl,
                                  bool mentioned, size_t line, LeanTerm attempted,
                                  uint64_t remaining);
typedef bool (*LeanSerialBlockFn)(void *stream_ctx, const LeanBlock *block,
                                  size_t line, LeanTerm attempted,
                                  uint64_t remaining);

/* Resolve thread count: explicit CLI value (> 0) wins; 0 checks CETTA_LEAN_THREADS
 * (default 1 = serial, strictly opt-in). */
uint32_t lean_wave_resolve_threads(uint32_t requested);

/* Resolve opt-in single-worker TcTerms overlay region-drop batch size from
 * CETTA_LEAN_REGION (0 or unset = off; >= 1 = max declarations per region reset;
 * "on"/"yes" = default modest batch 64). Independent of thread count. */
size_t lean_wave_resolve_region_batch(void);

LeanWaveDriver *lean_wave_open(LeanHistory *history, LeanReadStats *stats,
                               uint32_t num_threads, size_t region_batch, bool explain,
                               LeanSerialAdmitFn serial_admit, LeanSerialBlockFn serial_block,
                               void *stream_ctx);
void lean_wave_close(LeanWaveDriver *drv);
size_t lean_wave_pending(const LeanWaveDriver *drv);

/* Try to admit a safe singleton declaration into the open prefix-scoped wave.
 * Returns true if the wave driver handled the declaration (*out_ok reports
 * success/failure). Returns false if the declaration must run serially on
 * master (in which case any earlier open wave has already been flushed cleanly;
 * if that earlier flush failed, returns true with *out_ok = false so the
 * strictly earlier failure wins). */
bool lean_wave_try_queue(LeanWaveDriver *drv, const LeanDecl *decl, bool mentioned,
                         size_t line, LeanTerm attempted, uint64_t remaining,
                         LeanTerm *attempted_out, bool *out_ok);

/* Flush all queued items in declaration order. Returns false on failure. */
bool lean_wave_try_queue_inductive(LeanWaveDriver *drv, const LeanBlock *block,
                                   size_t line, LeanTerm attempted, uint64_t remaining,
                                   LeanTerm *attempted_out, bool *out_ok);
bool lean_wave_flush(LeanWaveDriver *drv, LeanTerm *attempted_out);

#endif /* CETTA_LEAN_PARALLEL_H */
