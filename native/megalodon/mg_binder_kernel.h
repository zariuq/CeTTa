#ifndef CETTA_MEGALODON_BINDER_KERNEL_H
#define CETTA_MEGALODON_BINDER_KERNEL_H

/*
 * Direct C bridge to the rulec --tcalc-binder compiled 293-rule binder-native
 * Megalodon kernel (native.tcalc + tests/megalodon/megalodon_binder_kernel.tcalc).
 *
 * Reachable strictly via explicit opt-in MG_KERNEL_TCALC_BINDER
 * ((kernel-mode tcalc-binder) in mg:check-document, or --kernel=tcalc-binder
 * / MG_KERNEL=tcalc-binder in mg-check).  Default MG_KERNEL_COMPILED is unchanged.
 */

#include "mg_core.h"

MgBkState *mg_bk_new(void);
void mg_bk_free(MgBkState *bk);
MgBkState *mg_bk_for_theory(MgTheory *t);

MgStatus mg_bk_item_check_deps(MgBkState *bk, MgCheck *c, const MgItem *item,
                               MgKnownDeps *out_deps);
MgStatus mg_bk_check_theorem_proof_deps(MgBkState *bk, MgCheck *c,
                                        MgTm *claim, MgPf *proof,
                                        MgKnownDeps *out_deps);
MgStatus mg_bk_known_meta(MgBkState *bk, MgCheck *c, uint32_t name,
                          MgKnownAuth *out_auth, MgKnownDeps *out_deps);
MgStatus mg_bk_conv_typed(MgBkState *bk, MgCheck *c, MgTm *a, MgTm *b,
                          bool *equal);
MgTp *mg_bk_infer(MgBkState *bk, MgCheck *c, uint32_t depth, MgTpList *terms,
                  MgTm *m);
bool mg_bk_isprop(MgBkState *bk, MgCheck *c, uint32_t depth, MgTpList *terms,
                  MgTm *m);
MgStatus mg_bk_infer_proof(MgBkState *bk, MgCheck *c, MgCtx *ctx, MgPf *proof,
                           MgTm **out_prop);

#endif /* CETTA_MEGALODON_BINDER_KERNEL_H */
