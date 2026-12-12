#ifndef CETTA_MEGALODON_PAPER_KERNEL_H
#define CETTA_MEGALODON_PAPER_KERNEL_H

/*
 * Direct C bridge to the rulec --tcalc-paper compiled 72-rule single-file
 * declarative Megalodon kernel (tests/megalodon/_archive/via-era-2026-12-09/megalodon_paper.tcalc).
 *
 * Reachable strictly via explicit opt-in MG_KERNEL_PAPER
 * ((kernel-mode paper) in mg:check-document, or --kernel=paper /
 * MG_KERNEL=paper in mg-check).  Default MG_KERNEL_COMPILED and
 * MG_KERNEL_TCALC_BINDER are unchanged.
 */

#include "mg_core.h"

MgPkState *mg_pk_new(void);
void mg_pk_free(MgPkState *pk);
MgPkState *mg_pk_for_theory(MgTheory *t);

MgStatus mg_pk_item_check_deps(MgPkState *pk, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps);
MgStatus mg_pk_admit_item_deps(MgCheck *c, const MgItem *item, MgKnownDeps *out_deps);
MgStatus mg_pk_check_theorem_proof_deps(MgPkState *pk, MgCheck *c,
                                        MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps);
MgStatus mg_pk_known_meta(MgPkState *pk, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps);
MgStatus mg_pk_conv_typed(MgPkState *pk, MgCheck *c, MgTm *a, MgTm *b,
                          bool *equal);
MgStatus mg_pk_review_proposition(MgCheck *c, MgTm *a, MgTm *b, bool *equal);
MgTp *mg_pk_infer(MgPkState *pk, MgCheck *c, uint32_t depth, MgTpList *terms,
                  MgTm *m);
bool mg_pk_isprop(MgPkState *pk, MgCheck *c, uint32_t depth, MgTpList *terms,
                  MgTm *m);
MgStatus mg_pk_infer_proof(MgPkState *pk, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           MgTm **out_prop);

#endif /* CETTA_MEGALODON_PAPER_KERNEL_H */
