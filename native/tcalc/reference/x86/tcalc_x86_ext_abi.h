/* tcalc_x86_ext_abi.h: System V AMD64 ABI contract for companion verified
 * x86-64 extension module x86/tcalc_x86_ext.S (zero ELF relocations).
 *
 * Composes with the frozen core object (x86/tcalc_x86_core.S) purely through
 * explicit function pointers in tr_x86_ext_vm, keeping tcalc_x86_core.o and
 * all 19 core HOL Light proofs untouched.
 */
#ifndef TCALC_X86_EXT_ABI_H
#define TCALC_X86_EXT_ABI_H

#include "tcalc_x86_abi.h"

#define TC_X86_NEED_DS     (-9)
#define TC_X86_NEED_WS     (-10)
#define TC_X86_NEED_WTRAIL (-11)

/* 176-byte companion extension environment: core function table + mutable
 * watch/disequation buffers + pre-opened stored-schema scratch labels. */
typedef struct {
  uint32_t (*fn_deref)(const tr_x86_vm *vm, uint32_t term);                    /* +0   */
  int64_t  (*fn_same)(tr_x86_vm *vm, uint32_t a, uint32_t b);                  /* +8   */
  int64_t  (*fn_unify)(tr_x86_vm *vm, uint32_t a, uint32_t b);                 /* +16  */
  int64_t  (*fn_separated)(tr_x86_vm *vm);                                     /* +24  */
  int64_t  (*fn_possible)(tr_x86_vm *vm, uint32_t a, uint32_t b);              /* +32  */
  uint32_t (*fn_head_bucket)(const tr_x86_vm *vm, uint32_t t, uint32_t *open); /* +40  */
  int64_t  (*fn_eval_arith)(tr_x86_vm *vm, uint32_t t, int64_t *out);          /* +48  */
  void     (*fn_undo)(tr_x86_vm *vm, uint64_t mark);                           /* +56  */
  tr_diseq       *ds;          /* +64  */
  tr_watch       *ws;          /* +72  */
  uint32_t       *watched;     /* +80  */
  uint32_t       *watched_env; /* +88  */
  tr_wtrail      *wtrail;      /* +96  */
  uint64_t        nds;         /* +104 */
  uint64_t        capds;       /* +112 */
  uint64_t        live_ds;     /* +120 */
  uint64_t        nws;         /* +128 */
  uint64_t        capws;       /* +136 */
  uint64_t        nwtrail;     /* +144 */
  uint64_t        capwtrail;   /* +152 */
  const tr_term  *slot_opened; /* +160 */
  uint64_t        nsl;         /* +168 */
} tr_x86_ext_vm;

/* 40-byte extended native guard descriptor (adds sorted seen[] for COLLECT). */
typedef struct {
  uint32_t        kind;       /* +0  */
  uint32_t        space;      /* +4  */
  tr_term         a;          /* +8  */
  tr_term         b;          /* +12 */
  uint64_t        number;     /* +16: expected count (COUNT) or nseen (COLLECT) */
  uint32_t        bucket_idx; /* +24 */
  uint32_t        head_open;  /* +28 */
  const uint64_t *seen;       /* +32: strictly increasing tr_occ array for COLLECT */
} tr_x86_ext_guard;

/* 80-byte extended Phase-5 step plan (adds apart[] for AskBeforeTells). */
typedef struct {
  const tr_term          *pat;     /* +0  */
  const tr_term          *lab;     /* +8  */
  const tr_term          *tells;   /* +16 */
  const tr_x86_ext_guard *guards;  /* +24 */
  const tr_eq            *apart;   /* +32 */
  uint64_t                nuse;    /* +40 */
  uint64_t                ntells;  /* +48 */
  uint64_t                nguards; /* +56 */
  uint64_t                napart;  /* +64 */
  uint32_t                ask_cut; /* +72 */
  uint32_t                pad;     /* +76 */
} tr_x86_ext_step;

_Static_assert(sizeof(tr_wtrail) == 8, "tr_wtrail size");
_Static_assert(offsetof(tr_wtrail, key)      == 0, "tr_wtrail.key");
_Static_assert(offsetof(tr_wtrail, old_head) == 4, "tr_wtrail.old_head");

_Static_assert(sizeof(tr_x86_ext_vm) == 176, "tr_x86_ext_vm size");
_Static_assert(offsetof(tr_x86_ext_vm, fn_deref)       == 0,   "ext.fn_deref");
_Static_assert(offsetof(tr_x86_ext_vm, fn_same)        == 8,   "ext.fn_same");
_Static_assert(offsetof(tr_x86_ext_vm, fn_unify)       == 16,  "ext.fn_unify");
_Static_assert(offsetof(tr_x86_ext_vm, fn_separated)   == 24,  "ext.fn_separated");
_Static_assert(offsetof(tr_x86_ext_vm, fn_possible)    == 32,  "ext.fn_possible");
_Static_assert(offsetof(tr_x86_ext_vm, fn_head_bucket) == 40,  "ext.fn_head_bucket");
_Static_assert(offsetof(tr_x86_ext_vm, fn_eval_arith)  == 48,  "ext.fn_eval_arith");
_Static_assert(offsetof(tr_x86_ext_vm, fn_undo)        == 56,  "ext.fn_undo");
_Static_assert(offsetof(tr_x86_ext_vm, ds)             == 64,  "ext.ds");
_Static_assert(offsetof(tr_x86_ext_vm, ws)             == 72,  "ext.ws");
_Static_assert(offsetof(tr_x86_ext_vm, watched)        == 80,  "ext.watched");
_Static_assert(offsetof(tr_x86_ext_vm, watched_env)    == 88,  "ext.watched_env");
_Static_assert(offsetof(tr_x86_ext_vm, wtrail)         == 96,  "ext.wtrail");
_Static_assert(offsetof(tr_x86_ext_vm, nds)            == 104, "ext.nds");
_Static_assert(offsetof(tr_x86_ext_vm, capds)          == 112, "ext.capds");
_Static_assert(offsetof(tr_x86_ext_vm, live_ds)        == 120, "ext.live_ds");
_Static_assert(offsetof(tr_x86_ext_vm, nws)            == 128, "ext.nws");
_Static_assert(offsetof(tr_x86_ext_vm, capws)          == 136, "ext.capws");
_Static_assert(offsetof(tr_x86_ext_vm, nwtrail)        == 144, "ext.nwtrail");
_Static_assert(offsetof(tr_x86_ext_vm, capwtrail)      == 152, "ext.capwtrail");
_Static_assert(offsetof(tr_x86_ext_vm, slot_opened)    == 160, "ext.slot_opened");
_Static_assert(offsetof(tr_x86_ext_vm, nsl)            == 168, "ext.nsl");

_Static_assert(sizeof(tr_x86_ext_guard) == 40, "tr_x86_ext_guard size");
_Static_assert(offsetof(tr_x86_ext_guard, kind)       == 0,  "eg.kind");
_Static_assert(offsetof(tr_x86_ext_guard, space)      == 4,  "eg.space");
_Static_assert(offsetof(tr_x86_ext_guard, a)          == 8,  "eg.a");
_Static_assert(offsetof(tr_x86_ext_guard, b)          == 12, "eg.b");
_Static_assert(offsetof(tr_x86_ext_guard, number)     == 16, "eg.number");
_Static_assert(offsetof(tr_x86_ext_guard, bucket_idx) == 24, "eg.bucket_idx");
_Static_assert(offsetof(tr_x86_ext_guard, head_open)  == 28, "eg.head_open");
_Static_assert(offsetof(tr_x86_ext_guard, seen)       == 32, "eg.seen");

_Static_assert(sizeof(tr_x86_ext_step) == 80, "tr_x86_ext_step size");
_Static_assert(offsetof(tr_x86_ext_step, pat)     == 0,  "es.pat");
_Static_assert(offsetof(tr_x86_ext_step, lab)     == 8,  "es.lab");
_Static_assert(offsetof(tr_x86_ext_step, tells)   == 16, "es.tells");
_Static_assert(offsetof(tr_x86_ext_step, guards)  == 24, "es.guards");
_Static_assert(offsetof(tr_x86_ext_step, apart)   == 32, "es.apart");
_Static_assert(offsetof(tr_x86_ext_step, nuse)    == 40, "es.nuse");
_Static_assert(offsetof(tr_x86_ext_step, ntells)  == 48, "es.ntells");
_Static_assert(offsetof(tr_x86_ext_step, nguards) == 56, "es.nguards");
_Static_assert(offsetof(tr_x86_ext_step, napart)  == 64, "es.napart");
_Static_assert(offsetof(tr_x86_ext_step, ask_cut) == 72, "es.ask_cut");

/* Zero-relocation companion entry points (defined in x86/tcalc_x86_ext.S). */
int64_t tcalc_x86_find_residual(tr_x86_vm *vm, const tr_x86_ext_vm *ext,
                                uint32_t a, uint32_t b,
                                uint32_t *v1_out, uint32_t *v2_out);
int64_t tcalc_x86_watch_push(tr_x86_ext_vm *ext, uint32_t key, uint32_t diseq);
int64_t tcalc_x86_separated_ext(tr_x86_vm *vm, tr_x86_ext_vm *ext);
int64_t tcalc_x86_guard_scan_ext(tr_x86_vm *vm, const tr_x86_ext_vm *ext,
                                 const tr_x86_ext_guard *g);
int64_t tcalc_x86_decide_guards_ext(tr_x86_vm *vm, const tr_x86_ext_vm *ext,
                                    const tr_x86_ext_guard *guards, uint64_t nguards,
                                    uint64_t *out_failed_idx);
int64_t tcalc_x86_decide_step_ext(tr_x86_vm *vm, tr_x86_ext_vm *ext,
                                  const tr_x86_ext_step *step,
                                  uint64_t *out_failed_guard);

#endif
