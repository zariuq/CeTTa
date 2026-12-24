/* tcalc_x86_abi.h: exact System V AMD64 ABI contract between C11 and x86/tcalc_x86_core.S.
 *
 * The x86-64 engine operates directly on the real Transform Calculus store (tr_node DAGs,
 * frame bindings, WAM locals, trail, watched disequations, head-indexed occurrence slots,
 * and fuel counter). The host prepares operands and commits admitted firings.
 */
#ifndef TCALC_X86_ABI_H
#define TCALC_X86_ABI_H

#include "../../tcalc_solver_internal.h"
#include <stddef.h>

/* Sentinel in tr_x86_guard.head_open requesting live post-unification bucket lookup in x86-64. */
#define TC_X86_HEAD_DYNAMIC 2u

/* 232-byte VM register-file descriptor passed in %rdi to every x86-64 routine. */
typedef struct {
  const tr_node   *nodes;       /* +0   */
  const uint32_t  *argv;        /* +8   */
  uint32_t        *bind;        /* +16  */
  uint32_t        *env;         /* +24  */
  tr_trail_entry  *trail;       /* +32  */
  uint32_t        *seen;        /* +40  */
  uint32_t        *work;        /* +48  */
  const tr_eq     *told;        /* +56  */
  const tr_diseq  *ds;          /* +64  */
  const tr_watch  *ws;          /* +72  */
  const uint32_t  *watched;     /* +80  */
  const tr_slot   *sl;          /* +88  */
  const tr_bucket *bk;          /* +96  */
  tr_pairslot     *pairs;       /* +104 */
  uint64_t         ntrail;      /* +112 */
  uint64_t         captrail;    /* +120 */
  uint64_t         work_cap;    /* +128 */
  uint64_t         ntold;       /* +136 */
  uint64_t         fuel;        /* +144 */
  uint64_t         pairs_mask;  /* +152 */
  uint32_t         capbind;     /* +160 */
  uint32_t         capenv;      /* +164 */
  uint32_t         seengen;     /* +168 */
  uint32_t         pairgen;     /* +172 */
  uint32_t         has_fuel;    /* +176 */
  uint32_t         plus_sym;    /* +180 */
  uint32_t         first_occ;   /* +184 */
  uint32_t         apply_sym;   /* +188 */
  const uint64_t  *heads_key;   /* +192 */
  const uint32_t  *heads_val;   /* +200 */
  uint64_t         heads_cap;   /* +208 */
  uint32_t         nnodes;      /* +216 */
  uint32_t         sep_mark;    /* +220: trail index already checked by separated() */
  const uint32_t  *watched_env; /* +224: per-local dif/2 watch list heads */
} tr_x86_vm;

/* 64-byte batched Phase-5 firing decision plan executed in one x86-64 call. */
typedef struct {
  const tr_term      *pat;     /* +0:  nuse opened take/read patterns */
  const tr_term      *lab;     /* +8:  nuse opened occurrence labels */
  const tr_term      *tells;   /* +16: 2*ntells opened (left, right) pairs */
  const tr_x86_guard *guards;  /* +24: nguards native x86 guard descriptors */
  uint64_t            nuse;    /* +32 */
  uint64_t            ntells;  /* +40 */
  uint64_t            nguards; /* +48 */
  uint32_t            ask_cut; /* +56: 0 = AskAfterTells, 1 = AskBeforeTells */
  uint32_t            pad;     /* +60 */
} tr_x86_step;

/* Compile-time offset proofs: C11 and x86-64 cannot drift by even one byte. */
_Static_assert(sizeof(tr_node) == 40, "tr_node size");
_Static_assert(offsetof(tr_node, kind)     == 0,  "tr_node.kind");
_Static_assert(offsetof(tr_node, flags)    == 1,  "tr_node.flags");
_Static_assert(offsetof(tr_node, nargs)    == 4,  "tr_node.nargs");
_Static_assert(offsetof(tr_node, args)     == 8,  "tr_node.args");
_Static_assert(offsetof(tr_node, maxvar)   == 12, "tr_node.maxvar");
_Static_assert(offsetof(tr_node, maxname)  == 16, "tr_node.maxname");
_Static_assert(offsetof(tr_node, maxlocal) == 20, "tr_node.maxlocal");
_Static_assert(offsetof(tr_node, val)      == 24, "tr_node.val");

_Static_assert(sizeof(tr_pairslot) == 16, "tr_pairslot size");
_Static_assert(offsetof(tr_pairslot, key) == 0, "tr_pairslot.key");
_Static_assert(offsetof(tr_pairslot, gen) == 8, "tr_pairslot.gen");

_Static_assert(sizeof(tr_slot) == 40, "tr_slot size");
_Static_assert(offsetof(tr_slot, id)     == 0,  "tr_slot.id");
_Static_assert(offsetof(tr_slot, label)  == 8,  "tr_slot.label");
_Static_assert(offsetof(tr_slot, schema) == 12, "tr_slot.schema");
_Static_assert(offsetof(tr_slot, space)  == 16, "tr_slot.space");
_Static_assert(offsetof(tr_slot, next)   == 24, "tr_slot.next");
_Static_assert(offsetof(tr_slot, hnext)  == 32, "tr_slot.hnext");
_Static_assert(offsetof(tr_slot, bucket) == 36, "tr_slot.bucket");

_Static_assert(sizeof(tr_bucket) == 16, "tr_bucket size");
_Static_assert(offsetof(tr_bucket, first) == 0, "tr_bucket.first");

_Static_assert(sizeof(tr_diseq) == 16, "tr_diseq size");
_Static_assert(offsetof(tr_diseq, left)  == 0, "tr_diseq.left");
_Static_assert(offsetof(tr_diseq, right) == 4, "tr_diseq.right");
_Static_assert(offsetof(tr_diseq, live)  == 8, "tr_diseq.live");

_Static_assert(sizeof(tr_watch) == 8, "tr_watch size");
_Static_assert(offsetof(tr_watch, diseq) == 0, "tr_watch.diseq");
_Static_assert(offsetof(tr_watch, next)  == 4, "tr_watch.next");

_Static_assert(sizeof(tr_trail_entry) == 8, "tr_trail_entry size");
_Static_assert(offsetof(tr_trail_entry, slot)    == 0, "tr_trail_entry.slot");
_Static_assert(offsetof(tr_trail_entry, old_val) == 4, "tr_trail_entry.old_val");

_Static_assert(sizeof(tr_eq) == 8, "tr_eq size");
_Static_assert(offsetof(tr_eq, left)  == 0, "tr_eq.left");
_Static_assert(offsetof(tr_eq, right) == 4, "tr_eq.right");

_Static_assert(sizeof(tr_x86_guard) == 32, "tr_x86_guard size");
_Static_assert(offsetof(tr_x86_guard, kind)       == 0,  "tr_x86_guard.kind");
_Static_assert(offsetof(tr_x86_guard, space)      == 4,  "tr_x86_guard.space");
_Static_assert(offsetof(tr_x86_guard, a)          == 8,  "tr_x86_guard.a");
_Static_assert(offsetof(tr_x86_guard, b)          == 12, "tr_x86_guard.b");
_Static_assert(offsetof(tr_x86_guard, number)     == 16, "tr_x86_guard.number");
_Static_assert(offsetof(tr_x86_guard, bucket_idx) == 24, "tr_x86_guard.bucket_idx");
_Static_assert(offsetof(tr_x86_guard, head_open)  == 28, "tr_x86_guard.head_open");

_Static_assert(sizeof(tr_x86_vm) == 232, "tr_x86_vm size");
_Static_assert(offsetof(tr_x86_vm, nodes)       == 0,   "vm.nodes");
_Static_assert(offsetof(tr_x86_vm, argv)        == 8,   "vm.argv");
_Static_assert(offsetof(tr_x86_vm, bind)        == 16,  "vm.bind");
_Static_assert(offsetof(tr_x86_vm, env)         == 24,  "vm.env");
_Static_assert(offsetof(tr_x86_vm, trail)       == 32,  "vm.trail");
_Static_assert(offsetof(tr_x86_vm, seen)        == 40,  "vm.seen");
_Static_assert(offsetof(tr_x86_vm, work)        == 48,  "vm.work");
_Static_assert(offsetof(tr_x86_vm, told)        == 56,  "vm.told");
_Static_assert(offsetof(tr_x86_vm, ds)          == 64,  "vm.ds");
_Static_assert(offsetof(tr_x86_vm, ws)          == 72,  "vm.ws");
_Static_assert(offsetof(tr_x86_vm, watched)     == 80,  "vm.watched");
_Static_assert(offsetof(tr_x86_vm, sl)          == 88,  "vm.sl");
_Static_assert(offsetof(tr_x86_vm, bk)          == 96,  "vm.bk");
_Static_assert(offsetof(tr_x86_vm, pairs)       == 104, "vm.pairs");
_Static_assert(offsetof(tr_x86_vm, ntrail)      == 112, "vm.ntrail");
_Static_assert(offsetof(tr_x86_vm, captrail)    == 120, "vm.captrail");
_Static_assert(offsetof(tr_x86_vm, work_cap)    == 128, "vm.work_cap");
_Static_assert(offsetof(tr_x86_vm, ntold)       == 136, "vm.ntold");
_Static_assert(offsetof(tr_x86_vm, fuel)        == 144, "vm.fuel");
_Static_assert(offsetof(tr_x86_vm, pairs_mask)  == 152, "vm.pairs_mask");
_Static_assert(offsetof(tr_x86_vm, capbind)     == 160, "vm.capbind");
_Static_assert(offsetof(tr_x86_vm, capenv)      == 164, "vm.capenv");
_Static_assert(offsetof(tr_x86_vm, seengen)     == 168, "vm.seengen");
_Static_assert(offsetof(tr_x86_vm, pairgen)     == 172, "vm.pairgen");
_Static_assert(offsetof(tr_x86_vm, has_fuel)    == 176, "vm.has_fuel");
_Static_assert(offsetof(tr_x86_vm, plus_sym)    == 180, "vm.plus_sym");
_Static_assert(offsetof(tr_x86_vm, first_occ)   == 184, "vm.first_occ");
_Static_assert(offsetof(tr_x86_vm, apply_sym)   == 188, "vm.apply_sym");
_Static_assert(offsetof(tr_x86_vm, heads_key)   == 192, "vm.heads_key");
_Static_assert(offsetof(tr_x86_vm, heads_val)   == 200, "vm.heads_val");
_Static_assert(offsetof(tr_x86_vm, heads_cap)   == 208, "vm.heads_cap");
_Static_assert(offsetof(tr_x86_vm, nnodes)      == 216, "vm.nnodes");
_Static_assert(offsetof(tr_x86_vm, sep_mark)    == 220, "vm.sep_mark");
_Static_assert(offsetof(tr_x86_vm, watched_env) == 224, "vm.watched_env");

_Static_assert(sizeof(tr_x86_step) == 64, "tr_x86_step size");
_Static_assert(offsetof(tr_x86_step, pat)     == 0,  "step.pat");
_Static_assert(offsetof(tr_x86_step, lab)     == 8,  "step.lab");
_Static_assert(offsetof(tr_x86_step, tells)   == 16, "step.tells");
_Static_assert(offsetof(tr_x86_step, guards)  == 24, "step.guards");
_Static_assert(offsetof(tr_x86_step, nuse)    == 32, "step.nuse");
_Static_assert(offsetof(tr_x86_step, ntells)  == 40, "step.ntells");
_Static_assert(offsetof(tr_x86_step, nguards) == 48, "step.nguards");
_Static_assert(offsetof(tr_x86_step, ask_cut) == 56, "step.ask_cut");

/* Idiomatic x86-64 assembly entry points (defined in x86/tcalc_x86_core.S). */
uint32_t tcalc_x86_deref(const tr_x86_vm *vm, uint32_t term);
void     tcalc_x86_undo(tr_x86_vm *vm, uint64_t mark);
int64_t  tcalc_x86_acyclic(tr_x86_vm *vm, uint64_t entry_mark);
int64_t  tcalc_x86_same(tr_x86_vm *vm, uint32_t a, uint32_t b);
int64_t  tcalc_x86_unify(tr_x86_vm *vm, uint32_t a, uint32_t b);
int64_t  tcalc_x86_separated(tr_x86_vm *vm);
int64_t  tcalc_x86_possible(tr_x86_vm *vm, uint32_t a, uint32_t b);
int64_t  tcalc_x86_eval_arith(tr_x86_vm *vm, uint32_t term, int64_t *out_val);
int64_t  tcalc_x86_guard_count(tr_x86_vm *vm, uint32_t bucket_idx, uint32_t head_open,
                               uint32_t space, uint32_t pattern, uint64_t expected,
                               uint32_t is_any);
int64_t  tcalc_x86_decide_guards(tr_x86_vm *vm, const tr_x86_guard *guards,
                                 uint64_t nguards, uint64_t *out_failed_idx);
uint32_t tcalc_x86_u64map_find(const uint64_t *keys, const uint32_t *vals,
                               uint64_t cap, uint64_t key);
int64_t  tcalc_x86_open_check(const tr_x86_vm *vm, uint32_t term, uint32_t max_vars,
                              uint32_t max_names, uint32_t max_locals, uint32_t max_fresh);
int64_t  tcalc_x86_resolve_fast(const tr_x86_vm *vm, uint32_t root, uint32_t resolve_env);
uint32_t tcalc_x86_head_bucket(const tr_x86_vm *vm, uint32_t term, uint32_t *out_head_open);
int64_t  tcalc_x86_decide_step(tr_x86_vm *vm, const tr_x86_step *step,
                               uint64_t *out_failed_guard);

#endif
