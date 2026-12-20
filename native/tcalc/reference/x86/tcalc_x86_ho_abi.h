/* tcalc_x86_ho_abi.h: System V AMD64 ABI contract for companion verified
 * higher-order Miller/eta/scope-level x86-64 module x86/tcalc_x86_ho.S
 * (zero ELF relocations, zero .data/.bss, zero 0xff /2 indirect calls).
 *
 * Embeds tr_x86_vm at offset 0 so `(tr_x86_vm *)&ho_vm` passes transparently
 * to frozen core helpers (`tcalc_x86_undo`, `tcalc_x86_eval_arith`) without
 * modifying either frozen tcalc_x86_core.o or M1 tcalc_x86_ext.o.
 *
 * Maintains bit-for-bit identical hash-consed tr_node DAGs via pure x86-64
 * interning over tr_ctx's nodes[] / argv[] / slots[], with grow handshakes
 * returning control to the host only for memory reallocation.
 */
#ifndef TCALC_X86_HO_ABI_H
#define TCALC_X86_HO_ABI_H

#include "tcalc_x86_ext_abi.h"

#define TC_X86_NEED_NODES   (-12)
#define TC_X86_NEED_ARGV    (-13)
#define TC_X86_NEED_SLOTS   (-14)
#define TC_X86_NEED_ENV     (-15)
#define TC_X86_NEED_SCRATCH (-16)

/* Maximum Miller pattern spine arity supported natively in x86-64. */
#define TC_X86_HO_MAX_ARITY 32u

/* 456-byte higher-order VM descriptor: frozen 232-byte tr_x86_vm at +0,
 * followed by 224-byte higher-order / hash-consing / scope-level state at +232. */
typedef struct {
  tr_x86_vm       vm;           /* +0..231  standard tr_x86_vm prefix */
  tr_node        *mut_nodes;    /* +232     mutable tr_node table (aliases vm.nodes) */
  uint32_t       *mut_argv;     /* +240     mutable argument pool (aliases vm.argv) */
  uint32_t       *slots;        /* +248     open-addressed hash-consing table (nslots power of 2) */
  uint64_t        nnodes;       /* +256     current node count (mirrors vm.nnodes) */
  uint64_t        capnodes;     /* +264     min(capnodes, capmemo) safe allocation bound */
  uint64_t        nargv;        /* +272     current argv length */
  uint64_t        capargv;      /* +280     argv capacity */
  uint64_t        nslots;       /* +288     slots table size (power of 2) */
  const uint32_t *var_level;    /* +296     frame variable scope levels [vm.capbind] */
  uint32_t       *local_level;  /* +304     firing/auxiliary local scope levels [vm.capenv] */
  const uint32_t *name_level;   /* +312     minted name scope levels [capnames] */
  const uint32_t *apply_syms;   /* +320     symbol id table for "@apply" of arity 0..33 */
  const uint8_t  *is_apply_sym; /* +328     1-byte flag table [nsyms]: 1 iff name == "@apply" */
  uint64_t        nsyms;        /* +336     length of is_apply_sym[] */
  uint32_t        capnames;     /* +344     length of name_level[] */
  uint32_t        ho_top;       /* +348     next auxiliary local index (flex-flex / lowering) */
  uint32_t        eta_enabled;  /* +352     1 => function beta-eta active */
  uint32_t        pair_eta_en;  /* +356     1 => pair beta-eta active */
  uint32_t        pair_sym;     /* +360     symbol id for "pair"/2 (or TR_NIL) */
  uint32_t        fst_sym;      /* +364     symbol id for "fst"/1 (or TR_NIL) */
  uint32_t        snd_sym;      /* +368     symbol id for "snd"/1 (or TR_NIL) */
  uint32_t        has_levels;   /* +372     1 => any non-zero var/local/name scope level active */
  void           (*fn_undo)(tr_x86_vm *vm, uint64_t mark);        /* +376 frozen core undo */
  int64_t        (*fn_eval_arith)(tr_x86_vm *vm, uint32_t t, int64_t *out); /* +384 core eval_arith */
  uint32_t       *ho_scratch;   /* +392     growable scratch arena for arg lists */
  uint64_t        ho_sp;        /* +400     current scratch stack pointer (in uint32_t units) */
  uint64_t        cap_scratch;  /* +408     scratch arena capacity (in uint32_t units) */
  uint64_t        nds;          /* +416     active state disequation count (vm.ds[0..nds)) */
  const tr_term  *slot_opened;  /* +424     pre-opened schema labels [nsl] or NULL */
  uint64_t        nsl;          /* +432     length of slot_opened[] */
  uint32_t        ho_depth_lim; /* +440     recursion depth safety bound (default 256) */
  uint32_t        pad0;         /* +444 */
  uint64_t        pad_reserved; /* +448..455 */
} tr_x86_ho_vm;

_Static_assert(offsetof(tr_x86_ho_vm, vm)            == 0,   "ho.vm");
_Static_assert(sizeof(tr_x86_ho_vm)                  == 456, "tr_x86_ho_vm size");
_Static_assert(offsetof(tr_x86_ho_vm, mut_nodes)     == 232, "ho.mut_nodes");
_Static_assert(offsetof(tr_x86_ho_vm, mut_argv)      == 240, "ho.mut_argv");
_Static_assert(offsetof(tr_x86_ho_vm, slots)         == 248, "ho.slots");
_Static_assert(offsetof(tr_x86_ho_vm, nnodes)        == 256, "ho.nnodes");
_Static_assert(offsetof(tr_x86_ho_vm, capnodes)      == 264, "ho.capnodes");
_Static_assert(offsetof(tr_x86_ho_vm, nargv)         == 272, "ho.nargv");
_Static_assert(offsetof(tr_x86_ho_vm, capargv)       == 280, "ho.capargv");
_Static_assert(offsetof(tr_x86_ho_vm, nslots)        == 288, "ho.nslots");
_Static_assert(offsetof(tr_x86_ho_vm, var_level)     == 296, "ho.var_level");
_Static_assert(offsetof(tr_x86_ho_vm, local_level)   == 304, "ho.local_level");
_Static_assert(offsetof(tr_x86_ho_vm, name_level)    == 312, "ho.name_level");
_Static_assert(offsetof(tr_x86_ho_vm, apply_syms)    == 320, "ho.apply_syms");
_Static_assert(offsetof(tr_x86_ho_vm, is_apply_sym)  == 328, "ho.is_apply_sym");
_Static_assert(offsetof(tr_x86_ho_vm, nsyms)         == 336, "ho.nsyms");
_Static_assert(offsetof(tr_x86_ho_vm, capnames)      == 344, "ho.capnames");
_Static_assert(offsetof(tr_x86_ho_vm, ho_top)        == 348, "ho.ho_top");
_Static_assert(offsetof(tr_x86_ho_vm, eta_enabled)   == 352, "ho.eta_enabled");
_Static_assert(offsetof(tr_x86_ho_vm, pair_eta_en)   == 356, "ho.pair_eta_en");
_Static_assert(offsetof(tr_x86_ho_vm, pair_sym)      == 360, "ho.pair_sym");
_Static_assert(offsetof(tr_x86_ho_vm, fst_sym)       == 364, "ho.fst_sym");
_Static_assert(offsetof(tr_x86_ho_vm, snd_sym)       == 368, "ho.snd_sym");
_Static_assert(offsetof(tr_x86_ho_vm, has_levels)    == 372, "ho.has_levels");
_Static_assert(offsetof(tr_x86_ho_vm, fn_undo)       == 376, "ho.fn_undo");
_Static_assert(offsetof(tr_x86_ho_vm, fn_eval_arith) == 384, "ho.fn_eval_arith");
_Static_assert(offsetof(tr_x86_ho_vm, ho_scratch)    == 392, "ho.ho_scratch");
_Static_assert(offsetof(tr_x86_ho_vm, ho_sp)         == 400, "ho.ho_sp");
_Static_assert(offsetof(tr_x86_ho_vm, cap_scratch)   == 408, "ho.cap_scratch");
_Static_assert(offsetof(tr_x86_ho_vm, nds)           == 416, "ho.nds");
_Static_assert(offsetof(tr_x86_ho_vm, slot_opened)   == 424, "ho.slot_opened");
_Static_assert(offsetof(tr_x86_ho_vm, nsl)           == 432, "ho.nsl");
_Static_assert(offsetof(tr_x86_ho_vm, ho_depth_lim)  == 440, "ho.ho_depth_lim");

#if defined(__GNUC__) || defined(__clang__)
#define TCALC_WEAK __attribute__((weak))
#else
#define TCALC_WEAK
#endif

/* Zero-relocation higher-order companion entry points (defined in x86/tcalc_x86_ho.S).
 * Declared weak so downstream targets linking only core+ext continue to link cleanly. */
TCALC_WEAK int64_t tcalc_x86_ho_intern(tr_x86_ho_vm *ho, uint32_t kind, uint64_t val,
                                       uint32_t nargs, const uint32_t *args);
/* V2 checked arithmetic used by recursive shift. Returns zero on positive
 * overflow and leaves *out untouched. Negative results saturate at zero. */
TCALC_WEAK int tcalc_x86_ho_shift_index(uint64_t index, int32_t delta, uint64_t *out);
TCALC_WEAK int64_t tcalc_x86_ho_shift_bvar(tr_x86_ho_vm *ho, uint32_t term,
                                           int32_t delta, uint32_t cutoff);
TCALC_WEAK int64_t tcalc_x86_ho_subst_bvar(tr_x86_ho_vm *ho, uint32_t term,
                                           uint32_t idx, uint32_t repl);
TCALC_WEAK int64_t tcalc_x86_ho_beta_reduce(tr_x86_ho_vm *ho, uint32_t fn,
                                            const uint32_t *args, uint32_t nargs);
TCALC_WEAK int64_t tcalc_x86_ho_deref(tr_x86_ho_vm *ho, uint32_t term);
TCALC_WEAK int64_t tcalc_x86_ho_same(tr_x86_ho_vm *ho, uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_ho_unify(tr_x86_ho_vm *ho, uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_ho_separated(tr_x86_ho_vm *ho);
TCALC_WEAK int64_t tcalc_x86_ho_possible(tr_x86_ho_vm *ho, uint32_t a, uint32_t b);
TCALC_WEAK int64_t tcalc_x86_ho_decide_step(tr_x86_ho_vm *ho, const tr_x86_ext_step *step,
                                            uint64_t *out_failed_guard);

#endif
