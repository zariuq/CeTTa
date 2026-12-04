#ifndef CETTA_HOL_COMPILED_KERNEL_H
#define CETTA_HOL_COMPILED_KERNEL_H

/*
 * Direct C bridge to the rulec-compiled HOLLightKernel.module
 * (native/hol_light_module/generated/hol_module.c), built on the generic
 * RcKernelHost component (native/rule_module/rc_kernel_host.{h,c}).
 *
 * Calls the compiled fusion.ml judgments directly in-process with no MeTTa
 * harness and no calls into the hand-written native HOL Light inference rules,
 * substitutions, alphaorder, type matching, or standard-axiom parser.
 */

#include <stdio.h>
#include "hol_internal.h"
#include "../rule_module/rc_kernel_mode.h"

typedef struct HolCkState HolCkState;

HolCkState *hol_ck_new(void);
void hol_ck_free(HolCkState *ck);
HolCkState *hol_ck_for_kernel(HolKernel *k);

/* Types & terms */
HolType *hol_ck_mk_type_in(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                           HolType *const *args, uint32_t n);
HolType *hol_ck_type_subst(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                           HolType *ty);
int hol_ck_tyvars_exact(HolCkState *ck, HolKernel *k, HolType *ty, HolVec *out);

HolTerm *hol_ck_mk_const_in(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                            const HolTyPair *theta, size_t n);
HolTerm *hol_ck_mk_const_at(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                            HolType *ty);
HolTerm *hol_ck_tm_comb(HolCkState *ck, HolKernel *k, HolTerm *f, HolTerm *x);
HolTerm *hol_ck_tm_abs(HolCkState *ck, HolKernel *k, HolTerm *v, HolTerm *body);
HolType *hol_ck_type_of(HolCkState *ck, HolKernel *k, HolTerm *tm);

int hol_ck_alphaorder(HolCkState *ck, HolKernel *k, HolTerm *a, HolTerm *b, int *out);
int hol_ck_vfree_in(HolCkState *ck, HolKernel *k, HolTerm *v, HolTerm *tm);
int hol_ck_freesin(HolCkState *ck, HolKernel *k, HolTerm *const *acc, size_t n, HolTerm *tm);
int hol_ck_frees_exact(HolCkState *ck, HolKernel *k, HolTerm *tm, HolVec *out);
int hol_ck_type_vars_in_term_exact(HolCkState *ck, HolKernel *k, HolTerm *tm, HolVec *out);
HolTerm *hol_ck_variant(HolCkState *ck, HolKernel *k, HolTerm *const *avoid, size_t n,
                        HolTerm *v);
HolTerm *hol_ck_vsubst(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                       HolTerm *tm);
HolTerm *hol_ck_inst(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                     HolTerm *tm);

/* The ten primitive inference rules */
HolThm *hol_ck_REFL(HolCkState *ck, HolKernel *k, HolTerm *tm);
HolThm *hol_ck_TRANS(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b);
HolThm *hol_ck_MK_COMB(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b);
HolThm *hol_ck_ABS(HolCkState *ck, HolKernel *k, HolTerm *v, HolThm *th);
HolThm *hol_ck_BETA(HolCkState *ck, HolKernel *k, HolTerm *tm);
HolThm *hol_ck_ASSUME(HolCkState *ck, HolKernel *k, HolTerm *tm);
HolThm *hol_ck_EQ_MP(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b);
HolThm *hol_ck_DEDUCT_ANTISYM_RULE(HolCkState *ck, HolKernel *k, HolThm *a, HolThm *b);
HolThm *hol_ck_INST_TYPE(HolCkState *ck, HolKernel *k, const HolTyPair *p, size_t n,
                         HolThm *th);
HolThm *hol_ck_INST(HolCkState *ck, HolKernel *k, const HolTmPair *p, size_t n,
                    HolThm *th);

/* Theory extension & standard certification checks */
bool hol_ck_check_new_type(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                           uint32_t arity);
bool hol_ck_check_new_constant(HolCkState *ck, HolKernel *k, HolDecl *env, HolName name,
                               HolType *ty);
/* Returns true if admitted; sets *std_auth to 0 or HOL_AUTH_STD_*. */
bool hol_ck_check_new_axiom(HolCkState *ck, HolKernel *k, HolDecl *env, HolTerm *tm,
                            int *std_auth);
/* Returns true if admitted; sets *cname, *ctype, *rhs (from compiled hl:new-basic-definition). */
bool hol_ck_check_new_definition(HolCkState *ck, HolKernel *k, HolDecl *env, HolTerm *tm,
                                 HolName *cname, HolType **ctype, HolTerm **rhs);
/* Checks via compiled hl:new-basic-type-definition; fills tyvars (in *tv_out), pred, rty,
 * and checks atomic refusal (absname == repname -> HOL_R_TYDEF_SAME_NAMES). */
bool hol_ck_check_new_type_definition(HolCkState *ck, HolKernel *k, HolDecl *env,
                                      HolName tyname, HolName absname, HolName repname,
                                      HolThm *witness, HolVec *tv_out,
                                      HolTerm **pred_out, HolType **rty_out);
/* Finishes decoding the two compiled tydef theorems against the newly provisioned dr. */
bool hol_ck_finish_new_type_definition(HolCkState *ck, HolKernel *k, HolDecl *env,
                                       HolDecl *dr, HolName tyname, HolName absname,
                                       HolName repname, HolThm *witness,
                                       HolThm **th1_out, HolThm **th2_out);
int hol_ck_decl_standard(HolCkState *ck, HolKernel *k, HolDecl *d);

RcKernelStats hol_ck_stats(const HolCkState *ck);
RcKernelStats hol_ck_stats_for_kernel(const HolKernel *k);
void hol_ck_stats_reset(HolCkState *ck);
void hol_ck_set_timing(bool on);
void hol_ck_dump_profile(FILE *out);

#endif /* CETTA_HOL_COMPILED_KERNEL_H */
