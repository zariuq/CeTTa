/* tcalc_solver_internal.h: internal ABI-pinned store layout shared by C11 and x86-64.
 *
 * Every field offset accessed by reference/x86/tcalc_x86_core.S is statically verified by
 * _Static_assert in reference/x86/tcalc_x86_abi.h.
 */
#ifndef TCALC_SOLVER_INTERNAL_H
#define TCALC_SOLVER_INTERNAL_H

#include "tcalc_solver.h"

enum {
  TR_FLAG_HAS_VAR   = 1u << 0,
  TR_FLAG_HAS_LOCAL = 1u << 1,
  TR_FLAG_HAS_FRESH = 1u << 2,
  TR_FLAG_HAS_LAM   = 1u << 3,
  TR_FLAG_PRUNE_APPLY = 1u << 4, /* native Miller pruner's conservative work bit */
  TR_FLAG_HAS_APPLY   = 1u << 5, /* immutable syntactic occurrence */
  TR_FLAG_NONNEUTRAL_APPLY = 1u << 6, /* any application other than a bound head with arguments */
  TR_FLAG_NUMBER    = 1u << 7, /* the term itself is a natural number (tcalc_digits.h) */
  TR_FLAG_OPEN      = TR_FLAG_HAS_VAR | TR_FLAG_HAS_LOCAL
};

#define TR_NIL UINT32_MAX
#define TR_LOCAL_BIT 0x80000000u

/* Keep in sync with the machine-code status words. The portable host uses
 * the same statuses when it implements a shared decision operation. */
#define TC_X86_FALSE           0
#define TC_X86_TRUE            1
#define TC_X86_TRUE_REWATCH    2    /* A live residual requires a watch update. */
#define TC_X86_UNDETERMINED  (-1)  /* A stored schema needs a host verdict. */
#define TC_X86_BUDGET        (-2)
#define TC_X86_NEED_WORK     (-3)
#define TC_X86_NEED_TRAIL    (-4)
#define TC_X86_NEED_PAIRS    (-5)
#define TC_X86_NEED_SEENGEN  (-6)
#define TC_X86_NEEDS_HOST    (-7)
#define TC_X86_STEP_GUARD_FAIL (-8)

/* 40-byte hash-consed term DAG node (index * 40 = (i + 4*i) << 3). */
typedef struct {
  uint8_t  kind;       /* +0  */
  uint8_t  flags;      /* +1  */
  uint16_t loose_bvar; /* +2: max loose de Bruijn index + 1 (0 = closed, 65535 = saturated) */
  uint32_t nargs;      /* +4  */
  uint32_t args;       /* +8  */
  uint32_t maxvar;     /* +12 */
  uint32_t maxname;    /* +16 */
  uint32_t maxlocal;   /* +20 */
  uint64_t val;        /* +24 */
  uint64_t hash;       /* +32 */
} tr_node;

/* 16-byte pair-memo slot (index << 4). */
typedef struct {
  uint64_t key; /* +0  */
  uint32_t gen; /* +8  */
  uint32_t pad; /* +12 */
} tr_pairslot;

/* 40-byte occurrence slot (index * 40 = (i + 4*i) << 3). */
typedef struct {
  tr_occ   id;     /* +0  */
  tr_term  label;  /* +8  */
  uint32_t schema; /* +12 */
  uint32_t space;  /* +16 */
  uint32_t prev;   /* +20 */
  uint32_t next;   /* +24 */
  uint32_t hprev;  /* +28 */
  uint32_t hnext;  /* +32 */
  uint32_t bucket; /* +36 */
} tr_slot;

/* 16-byte head bucket (index << 4). */
typedef struct {
  uint32_t first; /* +0  */
  uint32_t last;  /* +4  */
  uint32_t count; /* +8  */
  uint32_t pad;   /* +12 */
} tr_bucket;

/* 16-byte frame disequation (index << 4). */
typedef struct {
  tr_term  left;  /* +0  */
  tr_term  right; /* +4  */
  uint32_t live;  /* +8  */
  uint32_t pad;   /* +12 */
} tr_diseq;

/* 8-byte dif/2 watch list entry (index << 3). */
typedef struct {
  uint32_t diseq; /* +0 */
  uint32_t next;  /* +4 */
} tr_watch;

/* 8-byte value-trail entry (index << 3).
 * old_val == 0 (TR_NONE): fresh binding of an unbound variable/local;
 * old_val != 0: reversible path-compression shortcut restored on undo(). */
typedef struct {
  uint32_t slot;    /* +0: frame var index, or local index | TR_LOCAL_BIT */
  uint32_t old_val; /* +4: previous bind[slot] / env[slot] value */
} tr_trail_entry;

/* 8-byte reversible watch-list undo entry for mid-firing residual re-watching. */
typedef struct {
  uint32_t key;      /* frame var index, or local index | TR_LOCAL_BIT */
  uint32_t old_head; /* previous head of watched[key] / watched_env[key] */
} tr_wtrail;

/* 32-byte compact guard descriptor passed to x86 guard loop. */
typedef struct {
  uint32_t kind;       /* +0:  tr_guard_kind */
  uint32_t space;      /* +4:  space id (or TR_SPACE_ANY) */
  tr_term  a;          /* +8:  opened guard operand a */
  tr_term  b;          /* +12: opened guard operand b */
  uint64_t number;     /* +16: COUNT expected value */
  uint32_t bucket_idx; /* +24: pre-looked-up head bucket (or TR_NIL if absent, 0 if open) */
  uint32_t head_open;  /* +28: 1 if pattern head is open (scan state->first), 0 if bucketed */
} tr_x86_guard;

/* Shared C row view for building and refreshing the occurrence index. */
typedef struct {
  tr_occ id;
  tr_term label;
  uint32_t space;
  uint32_t schema;
} tr_index_row;

bool tr_read_index_row(const tr_state *s, tr_occ id, tr_index_row *out);
void tr_visit_index_rows(const tr_state *s, void (*visit)(void *, tr_index_row), void *env);
bool tr_term_is_rigid(const tr_ctx *ctx, tr_term term);

/* Scope of a most general answer. Equations include entry bindings.
 * The other terms are the makes, disequations and observations.
 * value writes an unknown under the proposal. TR_NONE means it could
 * not be written. */
typedef tr_term (*tr_solution_value)(void *env, tr_term unknown);
bool tr_general_scope(tr_ctx *ctx, const tr_term *equations, size_t nequations,
                      const tr_term *other, size_t nother,
                      const tr_trail_entry *proposal, size_t writes,
                      tr_solution_value value, void *env);

#endif
