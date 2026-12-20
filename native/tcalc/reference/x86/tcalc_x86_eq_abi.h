/* tcalc_x86_eq_abi.h: System V AMD64 ABI contract for companion verified
 * rational-tree unification (TR_PROFILE_RATIONAL) and declarative ground
 * congruence-closure equality bubbles x86/tcalc_x86_eq.S
 * (zero ELF relocations, zero .data/.bss, zero 0xff /2 indirect calls).
 *
 * Keeps TR_PROFILE_FINITE (with Huet acyclicity / occurs check) as the default
 * for dependent-type safety per Mettapedia's RationalControls.lean, while
 * providing verified rational-tree bisimilarity/unification and ground EUF
 * congruence closure over hash-consed tr_node DAGs.
 */
#ifndef TCALC_X86_EQ_ABI_H
#define TCALC_X86_EQ_ABI_H

#include "tcalc_x86_ext_abi.h"

#define TC_X86_NEED_UF (-18)

/* 96-byte congruence-closure & rational-tree companion descriptor. */
typedef struct {
  uint32_t       *uf_parent;   /* +0:  union-find parent table [cap_uf] (canonical min root) */
  uint64_t        cap_uf;      /* +8:  length of uf_parent[] (must be >= vm.nnodes) */
  const tr_eq    *eq_pairs;    /* +16: asserted bubble equalities [neq_pairs] */
  uint64_t        neq_pairs;   /* +24: number of asserted bubble equalities */
  uint64_t        nds;         /* +32: active state disequations vm.ds[0..nds) */
  uint32_t        rational_en; /* +40: 1 => TR_PROFILE_RATIONAL active */
  uint32_t        bubble_en;   /* +44: 1 => declarative congruence closure active */
  uint32_t       *active_apps; /* +48: optional scratch buffer of APP node IDs [cap_uf] */
  const uint32_t *slot_opened; /* +56: optional pre-opened schema terms [nsl] */
  uint64_t        nsl;         /* +64: length of slot_opened[] */
  uint32_t       *uf_touched;  /* +72: scratch touched-class markers [cap_uf] */
  uint64_t        pad[2];      /* +80..95 */
} tr_x86_eq_vm;

_Static_assert(sizeof(tr_x86_eq_vm) == 96, "tr_x86_eq_vm size");
_Static_assert(offsetof(tr_x86_eq_vm, uf_parent)   == 0,  "eq.uf_parent");
_Static_assert(offsetof(tr_x86_eq_vm, cap_uf)      == 8,  "eq.cap_uf");
_Static_assert(offsetof(tr_x86_eq_vm, eq_pairs)    == 16, "eq.eq_pairs");
_Static_assert(offsetof(tr_x86_eq_vm, neq_pairs)   == 24, "eq.neq_pairs");
_Static_assert(offsetof(tr_x86_eq_vm, nds)         == 32, "eq.nds");
_Static_assert(offsetof(tr_x86_eq_vm, rational_en) == 40, "eq.rational_en");
_Static_assert(offsetof(tr_x86_eq_vm, bubble_en)   == 44, "eq.bubble_en");
_Static_assert(offsetof(tr_x86_eq_vm, active_apps) == 48, "eq.active_apps");
_Static_assert(offsetof(tr_x86_eq_vm, slot_opened) == 56, "eq.slot_opened");
_Static_assert(offsetof(tr_x86_eq_vm, nsl)         == 64, "eq.nsl");
_Static_assert(offsetof(tr_x86_eq_vm, uf_touched)  == 72, "eq.uf_touched");

#ifndef TCALC_WEAK
#if defined(__GNUC__) || defined(__clang__)
#define TCALC_WEAK __attribute__((weak))
#else
#define TCALC_WEAK
#endif
#endif

/* Zero-relocation companion entry points (defined in x86/tcalc_x86_eq.S). */
TCALC_WEAK int64_t tcalc_x86_eq_same_rational(tr_x86_vm *vm, const tr_x86_eq_vm *eqv,
                                              uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_eq_unify_rational(tr_x86_vm *vm, const tr_x86_eq_vm *eqv,
                                               uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_eq_separated_rational(tr_x86_vm *vm, const tr_x86_eq_vm *eqv);
TCALC_WEAK int64_t tcalc_x86_eq_possible_rational(tr_x86_vm *vm, const tr_x86_eq_vm *eqv,
                                                  uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_eq_cc_close(tr_x86_vm *vm, tr_x86_eq_vm *eqv);
TCALC_WEAK int64_t tcalc_x86_eq_cc_equiv(const tr_x86_eq_vm *eqv, uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_eq_decide_step(tr_x86_vm *vm, tr_x86_eq_vm *eqv,
                                            const tr_x86_ext_step *step,
                                            uint64_t *out_failed_guard);

#endif
