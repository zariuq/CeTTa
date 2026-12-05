#ifndef CETTA_MEGALODON_COMPILED_KERNEL_H
#define CETTA_MEGALODON_COMPILED_KERNEL_H

/*
 * Direct C bridge to the rulec-compiled MegalodonKernel.module (native/megalodon_module/).
 *
 * Calls the compiled judgments (tm.infer, tm.isprop, tm.conv, tm.nf, tm.normalize,
 * pf.check, pf.check.ref, thm.check, thy.admit-*, thy.conjecture) directly in-process
 * with no MeTTa harness.  Nothing in the compiled module calls the hand-written native
 * Megalodon kernel rules or conversion engine.
 */

#include <stdio.h>
#include "mg_core.h"

typedef RcKernelStats MgCkStats;

MgCkState *mg_ck_new(void);
void mg_ck_free(MgCkState *ck);
/* Thread-safe lazy accessor for t->ck (synchronised with the compiled kernel lock). */
MgCkState *mg_ck_for_theory(MgTheory *t);

/* Check an admission item via compiled thy.admit-* / thy.fill-hole / thy.conjecture. */
MgStatus mg_ck_item_check(MgCkState *ck, MgCheck *c, const MgItem *item);
MgStatus mg_ck_item_check_deps(MgCkState *ck, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps);
/* Check a closed theorem proof via compiled thm.check / thy.check-thm-deps. */
MgStatus mg_ck_check_theorem_proof(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof);
MgStatus mg_ck_check_theorem_proof_deps(MgCkState *ck, MgCheck *c, MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps);
/* Query a known's authority and resolved transitive (axioms, open holes) via thy.known-meta. */
MgStatus mg_ck_known_meta(MgCkState *ck, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps);
/* Type inference via compiled tm.infer. */
MgTp *mg_ck_infer(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m);
/* Proposition check via compiled tm.isprop. */
bool mg_ck_isprop(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms, MgTm *m);
/* Conversion via compiled tm.conv (checks types first). */
MgStatus mg_ck_conv(MgCkState *ck, MgCheck *c, uint32_t depth, MgTpList *terms,
                    MgTm *a, MgTm *b, bool *equal);
/* Conversion on already-well-typed terms via compiled conv.typed(t, bool.t, a, b). */
MgStatus mg_ck_conv_typed(MgCkState *ck, MgCheck *c, MgTm *a, MgTm *b, bool *equal);
/* Beta-eta normal form via compiled tm.nf. */
MgTm *mg_ck_tm_nf(MgCkState *ck, MgCheck *c, MgTm *m);
/* Beta-eta-delta normal form via compiled tm.normalize (protected). */
MgTm *mg_ck_tm_normalize(MgCkState *ck, MgCheck *c, MgTm *m);
/* Proof inference in a context via compiled pf.check / pf.check.ref. */
MgStatus mg_ck_infer_proof(MgCkState *ck, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           bool reference_mode, MgTm **out_prop);

/* Local lazy inference. Each recursive proof operand has already been
 * issued in its retained premise context. No proof tree enters this API. */
MgStatus mg_ck_lcf_step(MgCkState *ck, MgCheck *c, MgWitness *w, MgCtx *ctx,
                        const MgJudgment *premises, uint32_t count, MgJudgment *out);

MgCkStats mg_ck_stats(const MgCkState *ck);
void mg_ck_stats_reset(MgCkState *ck);
void mg_ck_set_timing(bool on);
void mg_ck_dump_profile(FILE *out);

#endif /* CETTA_MEGALODON_COMPILED_KERNEL_H */
