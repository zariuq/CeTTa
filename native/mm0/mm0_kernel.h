/* mm0_kernel.h - mode control and hole-ledger verification helpers for the
 * rulec-compiled MM0 kernel (MM0Kernel.module + MMBStream.module on RcKernelHost). */
#ifndef CETTA_MM0_KERNEL_H
#define CETTA_MM0_KERNEL_H

#include "mm0.h"
#include "../rule_module/rc_kernel_mode.h"
#include "../rule_module/rc_hole_ledger.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Override the kernel execution mode (default RC_KERNEL_COMPILED; env MM0_KERNEL
 * accepts only "diff" or "native-oracle"). */
void mm0_kernel_set_mode(RcKernelMode mode);
RcKernelMode mm0_kernel_get_mode(void);

/* Phase A hole-ledger test/verification hooks over a compiled MM0 theory handle:
 * runs an MMB load in hole-aware mode, fills a hole by checking a fill proof,
 * and queries transitive (axioms, open_holes) resolution from both MM0Kernel.module
 * and RcHoleLedger. */
typedef struct Mm0CompiledSession Mm0CompiledSession;

typedef enum {
    MM0_VERDICT_ABSENT = 0,
    MM0_VERDICT_AXIOM = 1,
    MM0_VERDICT_VERIFIED = 2,
    MM0_VERDICT_ADMITTED = 3,
    MM0_VERDICT_DEPENDENT = 4
} Mm0ThmVerdict;

Mm0CompiledSession *mm0_compiled_session_new(RcHoleLedger *ledger);
void mm0_compiled_session_free(Mm0CompiledSession *sess);

/* Load an MMB file into `sess` (retaining `sess`'s compiled Thy for hole queries/fills).
 * Honors `options->allow_holes` and `options->hole_ledger`. */
Mm0Status mm0_compiled_session_load_mmb(Mm0CompiledSession *sess, Mm0Theory *theory,
                                        const uint8_t *mmb, size_t mmb_len,
                                        const char *spec, size_t spec_len,
                                        const Mm0Options *options, Mm0Error *error);

/* Query a theorem's resolved verdict and transitive (axioms, open_holes) counts
 * directly from MM0Kernel.module's Thy (cross-checked with RcHoleLedger when attached). */
Mm0ThmVerdict mm0_compiled_session_thm_verdict(Mm0CompiledSession *sess, uint32_t thm_id,
                                               uint32_t *out_axiom_count,
                                               uint32_t *out_open_hole_count);

/* Admit a typed hole theorem entry into `sess`'s compiled Thy + attached RcHoleLedger. */
bool mm0_compiled_session_admit_hole(Mm0CompiledSession *sess, const char *name,
                                     const char *statement, uint32_t *out_thm_id,
                                     uint32_t *out_hole_id);

/* Fill an open hole (recorded in `sess`'s Thy and RcHoleLedger) with transitive fill
 * dependencies `(fill_axioms, fill_holes)`, checking anti-circularity in BOTH
 * MM0Kernel.module (`thy.fill-hole`) and `rc_hole_ledger_fill`. */
bool mm0_compiled_session_fill_hole(Mm0CompiledSession *sess, uint32_t hole_id,
                                    const uint32_t *fill_axioms, uint32_t fill_axiom_count,
                                    const uint32_t *fill_holes, uint32_t fill_hole_count);

#endif /* CETTA_MM0_KERNEL_H */
