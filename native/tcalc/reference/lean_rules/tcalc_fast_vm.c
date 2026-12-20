/* Ground terms share nodes in the comparison interpreter. Per-call tables
 * reuse binder shifts and substitutions, and separate indexes select matching
 * rules and candidate occurrences in the store.
 */
#include "tcalc_fast_vm.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define FV_MAX_SPACES 16u
#define FV_WILD_SYM   UINT32_MAX
#define FV_MAX_LOCALS 128u
#define FV_MAX_FRESH  16u
#define FV_MAX_LEGS   16u
#define FV_MAX_MAKES  32u
#define FV_NONE       0u
#define FV_KEY_ABSENT UINT32_MAX
#define FV_LBR_MASK   0x1FFFu
#define FV_LBR_SAT    0x1FFFu
#define FV_FLAG_LOCAL 0x2000u
#define FV_FLAG_FRESH 0x4000u
#define FV_FLAG_APPLY 0x8000u
#define FV_FLAG_ANY   (FV_FLAG_LOCAL | FV_FLAG_FRESH | FV_FLAG_APPLY)
#define FV_NODE_LBR(n) ((uint32_t)((n)->lbr & FV_LBR_MASK))

typedef enum {
  FV_CODE = 1,
  FV_STR,
  FV_NAME,
  FV_BVAR,
  FV_LAM,
  FV_APP,
  FV_LOCAL,
  FV_FRESH,
  FV_APPLY
} fv_kind;

typedef struct {
  uint8_t  kind;
  uint8_t  nargs;
  uint16_t lbr;      /* loose bvar range; UINT16_MAX = saturated/unknown */
  uint32_t arg_off;  /* offset in vm->args[] for LAM/APP/APPLY */
  uint64_t val;      /* code / str_idx / name_id / bvar_idx / sym_id / local_idx / fresh_idx */
  uint64_t hash;
} fv_node;

typedef struct {
  char  *bytes;
  size_t len;
  uint64_t hash;
} fv_str;

typedef struct {
  uint64_t key;
  fv_term  val;
  uint32_t gen;
} fv_memo_slot;

typedef struct {
  fv_memo_slot *slots;
  size_t        cap;
  size_t        count;
  uint32_t      gen;
} fv_memo;

typedef struct {
  uint32_t *items;
  size_t    n, cap;
} fv_u32_vec;

typedef struct {
  bool       used;
  uint32_t   space;
  uint32_t   head_sym;
  uint32_t   arg0_sym;
  fv_u32_vec rules;
} fv_rule_bucket;

typedef struct {
  fv_rule_bucket *slots;
  size_t          cap;
  size_t          count;
} fv_rule_map;

typedef struct {
  uint32_t id;
  fv_term  label;
  uint32_t space;
  uint32_t head_sym;
  fv_term  arg0;
  bool     has_head;
  bool     has_arg0;
  bool     alive;
  bool     flat;          /* uninterned top-level FV_APP in unindexed non-wild space */
  uint8_t  flat_nargs;
  fv_term  flat_args[16];
  size_t   sp_pos;
  size_t   omap_wild_pos;
  size_t   omap_arg0_pos;
} fv_occ;

typedef struct {
  bool       used;
  bool       tomb;
  uint32_t   space;
  uint32_t   head_sym;
  fv_term    arg0; /* FV_NONE for head-only bucket */
  fv_u32_vec slots;
} fv_occ_bucket;

typedef struct {
  fv_occ_bucket *slots;
  size_t         cap;
  size_t         count;
  size_t         tombs;
} fv_occ_map;

typedef struct {
  uint32_t space;
  fv_term  pat;
} fv_pat;

typedef struct {
  tr_guard_kind kind;
  uint32_t      space;
  fv_term       a;
  fv_term       b;
  uint64_t      number;
  bool          a_ground; /* precomputed: contains no FV_LOCAL */
  bool          b_ground;
} fv_guard;

typedef struct {
  uint32_t  locals;
  uint32_t  fresh;
  uint32_t  ntakes;
  uint32_t  nreads;
  uint32_t  nmakes;
  uint32_t  nguards;
  uint8_t   takes0_kind;
  uint8_t   takes0_nargs;
  bool      inplace_single; /* ntakes==1 && nmakes==1 && same space && !space_needs_omap */
  bool      inplace_flat;   /* inplace_single && space_wild_rules==0 && makes[0] is small FV_APP */
  uint32_t  makes0_sym;
  uint8_t   makes0_nargs;
  uint32_t  makes0_arg_off;
  fv_pat    takes[FV_MAX_LEGS];
  fv_pat    reads[FV_MAX_LEGS];
  fv_pat    makes[FV_MAX_MAKES];
  fv_guard *guards;
} fv_rule;

typedef struct {
  bool    used;
  tr_term tr;
  fv_term fv;
} tr_to_fv_slot;

struct tcalc_fast_vm {
  tr_ctx *tctx;

  /* Hash-consed term table */
  fv_node  *nodes;
  size_t    nnodes, cap_nodes;
  fv_term  *args;
  size_t    nargs, cap_args;
  uint64_t *intern_ht; /* 0 = empty; otherwise (hash & ~0xFFFFFFFFULL) | id */
  size_t    intern_cap;
  size_t    pinned_nodes; /* [0 .. pinned_nodes) are rule terms; never moved by GC */
  size_t    pinned_args;
  size_t    gc_threshold;

  /* String pool */
  fv_str   *strs;
  size_t    nstrs, cap_strs;
  uint32_t *str_ht; /* 1-based index into strs, 0 = empty */
  size_t    str_ht_cap;

  /* Separate memo tables for shiftBVar and substBVar so nested shift inside
   * subst never invalidates subst's generation! */
  fv_memo   shift_memo;
  fv_memo   subst_memo;

  /* tr_term -> fv_term import cache */
  tr_to_fv_slot *imp_ht;
  size_t         imp_cap;
  size_t         imp_count;

  /* Compiled rules + direct symbol-array & WAM rule index */
  fv_rule    *rules;
  size_t      nrules;
  fv_rule_map rmap;
  size_t      sym_cap;
  fv_u32_vec *sym_wild_rules; /* [sp * sym_cap + hsym]: rules with takes[0] head=hsym, arg0=WILD */
  uint8_t    *sym_has_a0;     /* [sp * sym_cap + hsym]: 1 iff any rule specializes arg0_sym */
  fv_u32_vec  space_wild_rules[FV_MAX_SPACES]; /* rules with head=WILD in space */
  uint32_t    active_spaces[FV_MAX_SPACES];
  uint32_t    nactive_spaces;
  fv_u32_vec  zero_take_rules;
  bool        has_rules_in_space[FV_MAX_SPACES];
  bool        space_needs_omap[FV_MAX_SPACES];

  /* Live occurrence store + O(1) index */
  fv_occ    *occs;
  size_t     noccs, cap_occs;
  fv_u32_vec free_occ_slots;
  fv_u32_vec space_occs[FV_MAX_SPACES];
  fv_occ_map omap;

  uint64_t next_fresh;
  tcalc_fast_stats stats;

  /* Optional firing observer + persistent GC-invalidated export cache */
  tcalc_fire_obs_fn obs;
  void             *obs_ud;
  const uint8_t    *obs_watch;
  tr_term          *exp_cache;
  size_t            exp_cache_cap;
};

/* -------------------------------------------------------------------------
 * Hashing helpers
 * ------------------------------------------------------------------------- */
static inline uint64_t fv_mix64(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdULL;
  x ^= x >> 33;
  x *= 0xc4ceb9fe1a85ec53ULL;
  x ^= x >> 33;
  return x;
}

static inline uint64_t fv_mix3(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = fv_mix64(((uint64_t)a << 32) | (uint64_t)b);
  return fv_mix64(h ^ ((uint64_t)c * 0x9e3779b97f4a7c15ULL));
}

static void fv_u32_push(fv_u32_vec *v, uint32_t x) {
  if (v->n >= v->cap) {
    v->cap = v->cap ? v->cap * 2u : 4u;
    v->items = (uint32_t *)realloc(v->items, v->cap * sizeof *v->items);
  }
  v->items[v->n++] = x;
}

/* -------------------------------------------------------------------------
 * Memo table (generation-stamped open addressing)
 * ------------------------------------------------------------------------- */
static void fv_memo_init(fv_memo *m, size_t cap) {
  m->cap = cap;
  m->count = 0;
  m->gen = 1;
  m->slots = (fv_memo_slot *)calloc(cap, sizeof *m->slots);
}

static void fv_memo_free(fv_memo *m) {
  free(m->slots);
  m->slots = NULL;
  m->cap = m->count = m->gen = 0;
}

static inline void fv_memo_begin(fv_memo *m) {
  m->count = 0;
  if (++m->gen == 0u) {
    memset(m->slots, 0, m->cap * sizeof *m->slots);
    m->gen = 1u;
  }
}

static void fv_memo_grow(fv_memo *m) {
  size_t ncap = m->cap ? m->cap * 2u : 256u;
  fv_memo_slot *ns = (fv_memo_slot *)calloc(ncap, sizeof *ns);
  size_t mask = ncap - 1u;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->slots[i].gen != m->gen) continue;
    size_t idx = (size_t)(fv_mix64(m->slots[i].key) & mask);
    while (ns[idx].gen == m->gen) idx = (idx + 1u) & mask;
    ns[idx] = m->slots[i];
  }
  free(m->slots);
  m->slots = ns;
  m->cap = ncap;
}

static inline fv_term fv_memo_get(const fv_memo *m, uint64_t key) {
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(fv_mix64(key) & mask);
  for (;;) {
    const fv_memo_slot *s = &m->slots[idx];
    if (s->gen != m->gen) return FV_NONE;
    if (s->key == key) return s->val;
    idx = (idx + 1u) & mask;
  }
}

static inline void fv_memo_put(fv_memo *m, uint64_t key, fv_term val) {
  if ((m->count + 1u) * 2u >= m->cap) fv_memo_grow(m);
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(fv_mix64(key) & mask);
  for (;;) {
    fv_memo_slot *s = &m->slots[idx];
    if (s->gen != m->gen) {
      s->key = key;
      s->val = val;
      s->gen = m->gen;
      m->count++;
      return;
    }
    if (s->key == key) { s->val = val; return; }
    idx = (idx + 1u) & mask;
  }
}

/* -------------------------------------------------------------------------
 * Hash-consed term store
 * ------------------------------------------------------------------------- */
static uint32_t fv_intern_str_idx(tcalc_fast_vm *vm, const char *bytes, size_t len) {
  uint64_t h = 14695981039346656037ULL;
  for (size_t i = 0; i < len; i++) { h ^= (uint8_t)bytes[i]; h *= 1099511628211ULL; }
  if (h == 0) h = 1;
  if ((vm->nstrs + 1u) * 2u >= vm->str_ht_cap) {
    size_t ncap = vm->str_ht_cap ? vm->str_ht_cap * 2u : 512u;
    uint32_t *nh = (uint32_t *)calloc(ncap, sizeof *nh);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < vm->nstrs; i++) {
      size_t idx = (size_t)(vm->strs[i].hash & mask);
      while (nh[idx] != 0) idx = (idx + 1u) & mask;
      nh[idx] = (uint32_t)(i + 1u);
    }
    free(vm->str_ht);
    vm->str_ht = nh;
    vm->str_ht_cap = ncap;
  }
  size_t mask = vm->str_ht_cap - 1u;
  size_t idx = (size_t)(h & mask);
  for (;;) {
    uint32_t e = vm->str_ht[idx];
    if (e == 0) break;
    const fv_str *s = &vm->strs[e - 1u];
    if (s->hash == h && s->len == len && (len == 0 || memcmp(s->bytes, bytes, len) == 0))
      return e - 1u;
    idx = (idx + 1u) & mask;
  }
  if (vm->nstrs >= vm->cap_strs) {
    vm->cap_strs = vm->cap_strs ? vm->cap_strs * 2u : 256u;
    vm->strs = (fv_str *)realloc(vm->strs, vm->cap_strs * sizeof *vm->strs);
  }
  uint32_t si = (uint32_t)vm->nstrs++;
  char *cp = (char *)malloc(len + 1u);
  if (len) memcpy(cp, bytes, len);
  cp[len] = '\0';
  vm->strs[si] = (fv_str){cp, len, h};
  vm->str_ht[idx] = si + 1u;
  return si;
}

static void fv_intern_rehash(tcalc_fast_vm *vm) {
  size_t ncap = vm->intern_cap ? vm->intern_cap * 2u : 16384u;
  uint64_t *nh = (uint64_t *)calloc(ncap, sizeof *nh);
  size_t mask = ncap - 1u;
  for (size_t i = 1; i < vm->nnodes; i++) {
    uint64_t h = vm->nodes[i].hash;
    size_t idx = (size_t)(h & mask);
    while (nh[idx] != 0u) idx = (idx + 1u) & mask;
    nh[idx] = (h & 0xFFFFFFFF00000000ULL) | (uint64_t)i;
  }
  free(vm->intern_ht);
  vm->intern_ht = nh;
  vm->intern_cap = ncap;
}

static inline uint64_t fv_hash_node(fv_kind kind, uint64_t val,
                                    const fv_term *ch, uint8_t nargs) {
  uint64_t h = (((uint64_t)kind << 56) ^ ((uint64_t)nargs << 48) ^ val) * 0x9e3779b97f4a7c15ULL;
  for (uint8_t i = 0; i < nargs; i++)
    h = (h ^ ((uint64_t)ch[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2))) * 0xbf58476d1ce4e5b9ULL;
  h ^= h >> 31;
  return h ? h : 1u;
}

static fv_term fv_intern(tcalc_fast_vm *vm, fv_kind kind, uint64_t val,
                         const fv_term *ch, uint8_t nargs) {
  uint64_t h = fv_hash_node(kind, val, ch, nargs);
  uint64_t tag = h & 0xFFFFFFFF00000000ULL;

  if (vm->nnodes * 3u >= vm->intern_cap) fv_intern_rehash(vm);
  size_t mask = vm->intern_cap - 1u;
  size_t idx = (size_t)(h & mask);
  for (;;) {
    uint64_t slot = vm->intern_ht[idx];
    if (slot == 0u) break;
    if ((slot & 0xFFFFFFFF00000000ULL) == tag) {
      fv_term id = (fv_term)(slot & 0xFFFFFFFFu);
      const fv_node *n = &vm->nodes[id];
      if (n->hash == h && n->kind == (uint8_t)kind && n->nargs == nargs && n->val == val) {
        if (nargs == 0) return id;
        const fv_term *na = &vm->args[n->arg_off];
        if (nargs == 1) { if (na[0] == ch[0]) return id; }
        else if (nargs == 2) { if (na[0] == ch[0] && na[1] == ch[1]) return id; }
        else if (nargs == 3) { if (na[0] == ch[0] && na[1] == ch[1] && na[2] == ch[2]) return id; }
        else if (memcmp(na, ch, nargs * sizeof *ch) == 0) return id;
      }
    }
    idx = (idx + 1u) & mask;
  }

  if (vm->nnodes >= vm->cap_nodes) {
    vm->cap_nodes = vm->cap_nodes ? vm->cap_nodes * 2u : 8192u;
    vm->nodes = (fv_node *)realloc(vm->nodes, vm->cap_nodes * sizeof *vm->nodes);
  }
  uint32_t aoff = 0;
  if (nargs > 0) {
    if (vm->nargs + nargs > vm->cap_args) {
      size_t nc = vm->cap_args ? vm->cap_args * 2u : 16384u;
      while (nc < vm->nargs + nargs) nc *= 2u;
      vm->args = (fv_term *)realloc(vm->args, nc * sizeof *vm->args);
      vm->cap_args = nc;
    }
    aoff = (uint32_t)vm->nargs;
    memcpy(&vm->args[aoff], ch, nargs * sizeof *ch);
    vm->nargs += nargs;
  }

  uint16_t lbr = 0;
  uint16_t flags = 0;
  if (kind == FV_BVAR) {
    lbr = (val + 1u >= FV_LBR_SAT) ? FV_LBR_SAT : (uint16_t)(val + 1u);
  } else if (kind == FV_LOCAL) {
    flags = FV_FLAG_LOCAL;
  } else if (kind == FV_FRESH) {
    flags = FV_FLAG_FRESH;
  } else if (kind == FV_LAM) {
    uint16_t raw = vm->nodes[ch[0]].lbr;
    uint16_t bl = raw & FV_LBR_MASK;
    lbr = (bl == FV_LBR_SAT) ? FV_LBR_SAT : (bl > 0u ? (uint16_t)(bl - 1u) : 0u);
    flags = raw & FV_FLAG_ANY;
  } else if (kind == FV_APP || kind == FV_APPLY) {
    if (kind == FV_APPLY) flags = FV_FLAG_APPLY;
    for (uint8_t i = 0; i < nargs; i++) {
      uint16_t raw = vm->nodes[ch[i]].lbr;
      uint16_t cl = raw & FV_LBR_MASK;
      if (cl > lbr) lbr = cl;
      flags |= (raw & FV_FLAG_ANY);
    }
  }

  fv_term id = (fv_term)vm->nnodes++;
  vm->nodes[id] = (fv_node){(uint8_t)kind, nargs, (uint16_t)(lbr | flags), aoff, val, h};
  vm->intern_ht[idx] = tag | (uint64_t)id;
  vm->stats.nodes_interned++;
  return id;
}

static inline fv_term fv_mk_bvar(tcalc_fast_vm *vm, uint64_t i) { return fv_intern(vm, FV_BVAR, i, NULL, 0); }
static inline fv_term fv_mk_lam(tcalc_fast_vm *vm, fv_term b) { return fv_intern(vm, FV_LAM, 0, &b, 1); }
static inline fv_term fv_mk_app(tcalc_fast_vm *vm, uint32_t sym, const fv_term *a, uint8_t na) {
  return fv_intern(vm, FV_APP, sym, a, na);
}
static inline fv_term fv_mk_name(tcalc_fast_vm *vm, uint64_t nid) { return fv_intern(vm, FV_NAME, nid, NULL, 0); }

/* -------------------------------------------------------------------------
 * O(N) DAG-memoized shiftBVar & substBVar with O(1) loose_bvar_range pruning
 * ------------------------------------------------------------------------- */
static fv_term fv_shift_rec(tcalc_fast_vm *vm, fv_term t, int32_t delta, uint64_t cutoff) {
  const fv_node *n = &vm->nodes[t];
  uint32_t nlbr = FV_NODE_LBR(n);
  if (nlbr != FV_LBR_SAT && nlbr <= cutoff) {
    vm->stats.subst_pruned++;
    return t;
  }
  if (n->kind == FV_BVAR) {
    if (n->val < cutoff) return t;
    if (delta < 0) {
      uint64_t d = (uint64_t)(-(int64_t)delta);
      return fv_mk_bvar(vm, n->val < d ? 0 : n->val - d);
    }
    return fv_mk_bvar(vm, n->val + (uint32_t)delta);
  }
  uint64_t mkey = ((uint64_t)t << 32) | (uint32_t)cutoff;
  fv_term hit = fv_memo_get(&vm->shift_memo, mkey);
  if (hit != FV_NONE) return hit;

  fv_term out = t;
  if (n->kind == FV_LAM) {
    fv_term b = vm->args[n->arg_off];
    fv_term b2 = fv_shift_rec(vm, b, delta, cutoff + 1u);
    out = (b2 == b) ? t : fv_mk_lam(vm, b2);
  } else if ((n->kind == FV_APP || n->kind == FV_APPLY) && n->nargs > 0) {
    uint8_t k = n->nargs;
    uint8_t kind = n->kind;
    uint32_t sym = (uint32_t)n->val;
    uint32_t aoff = n->arg_off;
    fv_term small[16];
    fv_term *buf = k <= 16 ? small : (fv_term *)malloc(k * sizeof *buf);
    bool changed = false;
    for (uint8_t i = 0; i < k; i++) {
      fv_term a = vm->args[aoff + i];
      buf[i] = fv_shift_rec(vm, a, delta, cutoff);
      changed |= (buf[i] != a);
    }
    out = changed ? (kind == FV_APP ? fv_mk_app(vm, sym, buf, k) : fv_intern(vm, FV_APPLY, 0, buf, k)) : t;
    if (buf != small) free(buf);
  }
  fv_memo_put(&vm->shift_memo, mkey, out);
  return out;
}

static fv_term fv_shift_top(tcalc_fast_vm *vm, fv_term t, int32_t delta, uint64_t cutoff) {
  const fv_node *n = &vm->nodes[t];
  uint32_t nlbr = FV_NODE_LBR(n);
  if (nlbr != FV_LBR_SAT && nlbr <= cutoff) {
    vm->stats.subst_pruned++;
    return t;
  }
  fv_memo_begin(&vm->shift_memo);
  return fv_shift_rec(vm, t, delta, cutoff);
}

static fv_term fv_subst_rec(tcalc_fast_vm *vm, fv_term t, uint64_t idx, fv_term repl) {
  const fv_node *n = &vm->nodes[t];
  uint32_t nlbr = FV_NODE_LBR(n);
  if (nlbr != FV_LBR_SAT && nlbr <= idx) {
    vm->stats.subst_pruned++;
    return t;
  }
  if (n->kind == FV_BVAR) {
    uint64_t i = n->val;
    if (i == idx) return repl;
    if (i > idx) return fv_mk_bvar(vm, i - 1u);
    return t;
  }
  uint64_t mkey = ((uint64_t)t << 32) | (uint32_t)idx;
  fv_term hit = fv_memo_get(&vm->subst_memo, mkey);
  if (hit != FV_NONE) return hit;

  fv_term out = t;
  if (n->kind == FV_LAM) {
    fv_term b = vm->args[n->arg_off];
    fv_term shifted = fv_shift_top(vm, repl, 1, 0);
    fv_term b2 = fv_subst_rec(vm, b, idx + 1u, shifted);
    out = (b2 == b) ? t : fv_mk_lam(vm, b2);
  } else if ((n->kind == FV_APP || n->kind == FV_APPLY) && n->nargs > 0) {
    uint8_t k = n->nargs;
    uint8_t kind = n->kind;
    uint32_t sym = (uint32_t)n->val;
    uint32_t aoff = n->arg_off;
    fv_term small[16];
    fv_term *buf = k <= 16 ? small : (fv_term *)malloc(k * sizeof *buf);
    bool changed = false;
    for (uint8_t i = 0; i < k; i++) {
      fv_term a = vm->args[aoff + i];
      buf[i] = fv_subst_rec(vm, a, idx, repl);
      changed |= (buf[i] != a);
    }
    out = changed ? (kind == FV_APP ? fv_mk_app(vm, sym, buf, k) : fv_intern(vm, FV_APPLY, 0, buf, k)) : t;
    if (buf != small) free(buf);
  }
  fv_memo_put(&vm->subst_memo, mkey, out);
  return out;
}

static fv_term fv_beta_reduce(tcalc_fast_vm *vm, fv_term fn, const fv_term *args, uint8_t nargs);

static fv_term fv_norm_apply(tcalc_fast_vm *vm, fv_term t, uint32_t depth) {
  if (depth > 8192u) return t;
  const fv_node *n = &vm->nodes[t];
  if (!(n->lbr & FV_FLAG_APPLY)) return t;
  if (n->kind == FV_LAM) {
    fv_term b = vm->args[n->arg_off];
    fv_term b2 = fv_norm_apply(vm, b, depth + 1u);
    return b2 == b ? t : fv_mk_lam(vm, b2);
  }
  if ((n->kind == FV_APP || n->kind == FV_APPLY) && n->nargs > 0) {
    uint8_t k = n->nargs;
    uint8_t kind = n->kind;
    uint32_t sym = (uint32_t)n->val;
    uint32_t aoff = n->arg_off;
    fv_term small[6];
    fv_term *buf = k <= 6 ? small : (fv_term *)malloc(k * sizeof *buf);
    bool changed = false;
    for (uint8_t i = 0; i < k; i++) {
      fv_term a = vm->args[aoff + i];
      buf[i] = fv_norm_apply(vm, a, depth + 1u);
      changed |= (buf[i] != a);
    }
    fv_term out = t;
    if (kind == FV_APPLY && k >= 2 &&
        (vm->nodes[buf[0]].kind == FV_LAM ||
         (vm->nodes[buf[0]].kind == FV_APPLY &&
          (uint32_t)vm->nodes[buf[0]].nargs + (uint32_t)(k - 1u) <= 255u))) {
      bool was_lam = (vm->nodes[buf[0]].kind == FV_LAM);
      out = fv_beta_reduce(vm, buf[0], buf + 1, (uint8_t)(k - 1u));
      if (was_lam && out != t && (vm->nodes[out].lbr & FV_FLAG_APPLY))
        out = fv_norm_apply(vm, out, depth + 1u);
    } else if (changed) {
      out = (kind == FV_APP) ? fv_mk_app(vm, sym, buf, k) : fv_intern(vm, FV_APPLY, 0, buf, k);
    }
    if (buf != small) free(buf);
    return out;
  }
  return t;
}

static fv_term fv_beta_reduce(tcalc_fast_vm *vm, fv_term fn, const fv_term *args, uint8_t nargs) {
  fv_term cur = fn;
  uint8_t pos = 0;
  while (pos < nargs && vm->nodes[cur].kind == FV_LAM) {
    vm->stats.subst_calls++;
    fv_term body = vm->args[vm->nodes[cur].arg_off];
    fv_term repl = args[pos++];
    if (FV_NODE_LBR(&vm->nodes[body]) == 0u) {
      vm->stats.subst_pruned++;
      cur = body;
    } else {
      fv_memo_begin(&vm->subst_memo);
      cur = fv_subst_rec(vm, body, 0u, repl);
    }
    if (vm->nodes[cur].lbr & FV_FLAG_APPLY)
      cur = fv_norm_apply(vm, cur, 0u);
  }
  if (pos < nargs) {
    /* Flatten nested FV_APPLY head when combined arity fits uint8_t; otherwise keep curried. */
    uint32_t rem = (uint32_t)(nargs - pos);
    if (vm->nodes[cur].kind == FV_APPLY &&
        (uint32_t)vm->nodes[cur].nargs + rem <= 255u) {
      uint8_t hn = vm->nodes[cur].nargs;
      uint32_t hoff = vm->nodes[cur].arg_off;
      uint8_t tot = (uint8_t)(hn + rem);
      fv_term buf[24];
      fv_term *tmp = (tot <= 24u) ? buf : (fv_term *)malloc(tot * sizeof *tmp);
      memcpy(tmp, &vm->args[hoff], hn * sizeof *tmp);
      memcpy(tmp + hn, args + pos, rem * sizeof *args);
      fv_term res = fv_intern(vm, FV_APPLY, 0, tmp, tot);
      if (tmp != buf) free(tmp);
      return res;
    }
    while (pos < nargs) {
      uint32_t chunk = (uint32_t)(nargs - pos);
      if (chunk > 254u) chunk = 254u;
      fv_term buf[16];
      uint8_t tot = (uint8_t)(chunk + 1u);
      fv_term *tmp = (tot <= 16u) ? buf : (fv_term *)malloc(tot * sizeof *tmp);
      tmp[0] = cur;
      memcpy(tmp + 1, args + pos, chunk * sizeof *args);
      cur = fv_intern(vm, FV_APPLY, 0, tmp, tot);
      if (tmp != buf) free(tmp);
      pos = (uint8_t)(pos + chunk);
    }
    return cur;
  }
  return cur;
}

/* -------------------------------------------------------------------------
 * tr_term <-> fv_term import/export (DAG-memoized)
 * ------------------------------------------------------------------------- */
static fv_term fv_imp_get(const tcalc_fast_vm *vm, tr_term t) {
  size_t mask = vm->imp_cap - 1u;
  size_t idx = (size_t)(fv_mix64(t) & mask);
  for (;;) {
    const tr_to_fv_slot *s = &vm->imp_ht[idx];
    if (!s->used) return FV_NONE;
    if (s->tr == t) return s->fv;
    idx = (idx + 1u) & mask;
  }
}

static void fv_imp_put(tcalc_fast_vm *vm, tr_term tr, fv_term fv) {
  if ((vm->imp_count + 1u) * 2u >= vm->imp_cap) {
    size_t ncap = vm->imp_cap ? vm->imp_cap * 2u : 8192u;
    tr_to_fv_slot *ns = (tr_to_fv_slot *)calloc(ncap, sizeof *ns);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < vm->imp_cap; i++) {
      if (!vm->imp_ht[i].used) continue;
      size_t idx = (size_t)(fv_mix64(vm->imp_ht[i].tr) & mask);
      while (ns[idx].used) idx = (idx + 1u) & mask;
      ns[idx] = vm->imp_ht[i];
    }
    free(vm->imp_ht);
    vm->imp_ht = ns;
    vm->imp_cap = ncap;
  }
  size_t mask = vm->imp_cap - 1u;
  size_t idx = (size_t)(fv_mix64(tr) & mask);
  while (vm->imp_ht[idx].used) {
    if (vm->imp_ht[idx].tr == tr) { vm->imp_ht[idx].fv = fv; return; }
    idx = (idx + 1u) & mask;
  }
  vm->imp_ht[idx] = (tr_to_fv_slot){true, tr, fv};
  vm->imp_count++;
}

typedef struct {
  tr_term tr;
  uint8_t expanded;
} fv_imp_frame;

fv_term tcalc_fast_vm_import(tcalc_fast_vm *vm, tr_term t) {
  if (t == TR_NONE) return FV_NONE;
  fv_term hit = fv_imp_get(vm, t);
  if (hit != FV_NONE) return hit;

  tr_ctx *tc = vm->tctx;
  size_t cap = 256u, top = 0u;
  fv_imp_frame *stk = (fv_imp_frame *)malloc(cap * sizeof *stk);
  stk[top++] = (fv_imp_frame){t, 0u};

  while (top > 0u) {
    fv_imp_frame fr = stk[--top];
    tr_term cur = fr.tr;
    if (fv_imp_get(vm, cur) != FV_NONE) continue;
    tr_kind k = tr_term_kind(tc, cur);

    if (!fr.expanded) {
      fv_term res = FV_NONE;
      switch (k) {
      case TR_CODE:
        res = fv_intern(vm, FV_CODE, (uint64_t)tr_term_code(tc, cur), NULL, 0);
        fv_imp_put(vm, cur, res);
        continue;
      case TR_STRING: {
        size_t slen = 0;
        const char *s = tr_term_string(tc, cur, &slen);
        uint32_t si = fv_intern_str_idx(vm, s, slen);
        res = fv_intern(vm, FV_STR, si, NULL, 0);
        fv_imp_put(vm, cur, res);
        continue;
      }
      case TR_NAME: {
        uint64_t nid = (uint64_t)tr_term_index(tc, cur);
        if (nid + 1u > vm->next_fresh) vm->next_fresh = nid + 1u;
        res = fv_mk_name(vm, nid);
        fv_imp_put(vm, cur, res);
        continue;
      }
      case TR_BVAR:
        /* Each generated lift increases an index by one and allocates a new
         * 32-bit handle. Reserve enough headroom for exporting every result. */
        if (tr_bvar_index(tc, cur) > (uint64_t)INT64_MAX - UINT32_MAX) {
          vm->stats.unsupported = true;
          free(stk);
          return FV_NONE;
        }
        res = fv_mk_bvar(vm, tr_bvar_index(tc, cur));
        fv_imp_put(vm, cur, res);
        continue;
      case TR_LOCAL:
        res = fv_intern(vm, FV_LOCAL, tr_term_index(tc, cur), NULL, 0);
        fv_imp_put(vm, cur, res);
        continue;
      case TR_FRESH:
        res = fv_intern(vm, FV_FRESH, tr_term_index(tc, cur), NULL, 0);
        fv_imp_put(vm, cur, res);
        continue;
      case TR_LAM: {
        if (top + 2u > cap) {
          cap *= 2u;
          stk = (fv_imp_frame *)realloc(stk, cap * sizeof *stk);
        }
        stk[top++] = (fv_imp_frame){cur, 1u};
        tr_term ch = tr_term_arg(tc, cur, 0);
        if (fv_imp_get(vm, ch) == FV_NONE) stk[top++] = (fv_imp_frame){ch, 0u};
        continue;
      }
      case TR_APP: {
        uint32_t sym = tr_term_symbol(tc, cur);
        uint32_t na = tr_term_arity(tc, cur);
        const char *sname = tr_symbol_name(tc, sym);
        bool is_apply = (sname && strcmp(sname, "@apply") == 0);
        if (na > 250u || (is_apply && na == 0u)) {
          vm->stats.unsupported = true;
          free(stk);
          return FV_NONE;
        }
        if (na == 0u) {
          res = fv_mk_app(vm, sym, NULL, 0u);
          fv_imp_put(vm, cur, res);
          continue;
        }
        while (top + 1u + na > cap) {
          cap *= 2u;
          stk = (fv_imp_frame *)realloc(stk, cap * sizeof *stk);
        }
        stk[top++] = (fv_imp_frame){cur, 1u};
        for (uint32_t i = na; i > 0u; i--) {
          tr_term ch = tr_term_arg(tc, cur, i - 1u);
          if (fv_imp_get(vm, ch) == FV_NONE) stk[top++] = (fv_imp_frame){ch, 0u};
        }
        continue;
      }
      default:
        vm->stats.unsupported = true;
        free(stk);
        return FV_NONE;
      }
    } else {
      fv_term res = FV_NONE;
      if (k == TR_LAM) {
        fv_term b = fv_imp_get(vm, tr_term_arg(tc, cur, 0));
        if (b == FV_NONE) { free(stk); return FV_NONE; }
        res = fv_mk_lam(vm, b);
      } else {
        uint32_t sym = tr_term_symbol(tc, cur);
        uint32_t na = tr_term_arity(tc, cur);
        const char *sname = tr_symbol_name(tc, sym);
        bool is_apply = (sname && strcmp(sname, "@apply") == 0);
        fv_term small[16];
        fv_term *buf = na <= 16u ? small : (fv_term *)malloc(na * sizeof *buf);
        for (uint32_t i = 0; i < na; i++) {
          buf[i] = fv_imp_get(vm, tr_term_arg(tc, cur, i));
          if (buf[i] == FV_NONE) {
            if (buf != small) free(buf);
            free(stk);
            return FV_NONE;
          }
        }
        /* FV_LOCAL already copies the supplied text under binders. */
        if (na == 1 && sname && strcmp(sname, "@text") == 0 && vm->nodes[buf[0]].kind == FV_LOCAL)
          res = buf[0];
        else
          res = is_apply ? fv_intern(vm, FV_APPLY, 0, buf, (uint8_t)na)
                         : fv_mk_app(vm, sym, buf, (uint8_t)na);
        if (buf != small) free(buf);
      }
      fv_imp_put(vm, cur, res);
    }
  }
  free(stk);
  return fv_imp_get(vm, t);
}

typedef struct {
  fv_term fv;
  uint8_t expanded;
} fv_exp_frame;

static tr_term fv_export_rec(tcalc_fast_vm *vm, fv_term t, tr_term *cache) {
  if (t == FV_NONE) return TR_NONE;
  if (cache[t] != TR_NONE) return cache[t];
  tr_ctx *tc = vm->tctx;
  size_t cap = 256u, top = 0u;
  fv_exp_frame *stk = (fv_exp_frame *)malloc(cap * sizeof *stk);
  stk[top++] = (fv_exp_frame){t, 0u};

  while (top > 0u) {
    fv_exp_frame fr = stk[--top];
    fv_term cur = fr.fv;
    if (cur == FV_NONE || cache[cur] != TR_NONE) continue;
    const fv_node *n = &vm->nodes[cur];

    if (!fr.expanded) {
      switch ((fv_kind)n->kind) {
      case FV_CODE:  cache[cur] = tr_code(tc, (int64_t)n->val); continue;
      case FV_STR:   cache[cur] = tr_string(tc, vm->strs[n->val].bytes, vm->strs[n->val].len); continue;
      case FV_NAME:  cache[cur] = tr_name(tc, (uint32_t)n->val); continue;
      case FV_BVAR:  cache[cur] = tr_bvar(tc, n->val); continue;
      case FV_LOCAL: cache[cur] = tr_local(tc, (uint32_t)n->val); continue;
      case FV_FRESH: cache[cur] = tr_fresh(tc, (uint32_t)n->val); continue;
      case FV_LAM:
      case FV_APP:
      case FV_APPLY: {
        uint8_t na = n->nargs;
        if (n->kind == FV_APP && na == 0u) {
          cache[cur] = tr_app(tc, (uint32_t)n->val, NULL);
          continue;
        }
        while (top + 1u + na > cap) {
          cap *= 2u;
          stk = (fv_exp_frame *)realloc(stk, cap * sizeof *stk);
        }
        stk[top++] = (fv_exp_frame){cur, 1u};
        uint32_t aoff = n->arg_off;
        for (uint8_t i = na; i > 0u; i--) {
          fv_term ch = vm->args[aoff + i - 1u];
          if (ch != FV_NONE && cache[ch] == TR_NONE) stk[top++] = (fv_exp_frame){ch, 0u};
        }
        continue;
      }
      }
    } else {
      tr_term out = TR_NONE;
      if (n->kind == FV_LAM) {
        out = tr_lam(tc, cache[vm->args[n->arg_off]]);
      } else if (n->kind == FV_APP) {
        uint8_t na = n->nargs;
        uint32_t aoff = n->arg_off;
        tr_term small[16] = {0};
        tr_term *buf = na <= 16u ? small : (tr_term *)malloc(na * sizeof *buf);
        for (uint8_t i = 0; i < na; i++) buf[i] = cache[vm->args[aoff + i]];
        out = tr_app(tc, (uint32_t)n->val, na ? buf : NULL);
        if (buf != small) free(buf);
      } else if (n->kind == FV_APPLY) {
        uint8_t na = n->nargs;
        uint32_t aoff = n->arg_off;
        tr_term fn = cache[vm->args[aoff]];
        tr_term small[16];
        tr_term *buf = (na - 1u) <= 16u ? small : (tr_term *)malloc((na - 1u) * sizeof *buf);
        for (uint8_t i = 1; i < na; i++) buf[i - 1u] = cache[vm->args[aoff + i]];
        out = tr_apply(tc, fn, buf, (uint32_t)(na - 1u));
        if (buf != small) free(buf);
      }
      cache[cur] = out;
    }
  }
  free(stk);
  return cache[t];
}

static tr_term fv_export_cached(tcalc_fast_vm *vm, fv_term t) {
  if (t == FV_NONE) return TR_NONE;
  if (vm->nnodes > vm->exp_cache_cap) {
    size_t nc = vm->exp_cache_cap ? vm->exp_cache_cap : 16384u;
    while (nc < vm->nnodes) nc *= 2u;
    vm->exp_cache = (tr_term *)realloc(vm->exp_cache, nc * sizeof *vm->exp_cache);
    memset(vm->exp_cache + vm->exp_cache_cap, 0, (nc - vm->exp_cache_cap) * sizeof *vm->exp_cache);
    vm->exp_cache_cap = nc;
  }
  return fv_export_rec(vm, t, vm->exp_cache);
}

static tr_term fv_export_occ(tcalc_fast_vm *vm, const fv_occ *o) {
  if (!o->flat) return fv_export_cached(vm, o->label);
  tr_term a[16];
  for (uint8_t i = 0; i < o->flat_nargs; i++) a[i] = fv_export_cached(vm, o->flat_args[i]);
  return tr_app(vm->tctx, o->head_sym, o->flat_nargs ? a : NULL);
}

tr_term tcalc_fast_vm_export(tcalc_fast_vm *vm, fv_term t) {
  return fv_export_cached(vm, t);
}

/* -------------------------------------------------------------------------
 * Rule map & Occurrence map
 * ------------------------------------------------------------------------- */
static void fv_rmap_init(fv_rule_map *m, size_t cap) {
  m->cap = cap; m->count = 0;
  m->slots = (fv_rule_bucket *)calloc(cap, sizeof *m->slots);
}
static void fv_rmap_free(fv_rule_map *m) {
  if (!m->slots) return;
  for (size_t i = 0; i < m->cap; i++) free(m->slots[i].rules.items);
  free(m->slots);
  m->slots = NULL; m->cap = m->count = 0;
}
static fv_rule_bucket *fv_rmap_get(fv_rule_map *m, uint32_t sp, uint32_t hsym, uint32_t a0sym, bool create) {
  if (create && (m->count + 1u) * 2u >= m->cap) {
    size_t ncap = m->cap ? m->cap * 2u : 2048u;
    fv_rule_bucket *ns = (fv_rule_bucket *)calloc(ncap, sizeof *ns);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < m->cap; i++) {
      if (!m->slots[i].used) continue;
      size_t idx = (size_t)(fv_mix3(m->slots[i].space, m->slots[i].head_sym, m->slots[i].arg0_sym) & mask);
      while (ns[idx].used) idx = (idx + 1u) & mask;
      ns[idx] = m->slots[i];
    }
    free(m->slots);
    m->slots = ns; m->cap = ncap;
  }
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(fv_mix3(sp, hsym, a0sym) & mask);
  for (;;) {
    fv_rule_bucket *b = &m->slots[idx];
    if (!b->used) {
      if (!create) return NULL;
      b->used = true; b->space = sp; b->head_sym = hsym; b->arg0_sym = a0sym;
      m->count++;
      return b;
    }
    if (b->space == sp && b->head_sym == hsym && b->arg0_sym == a0sym) return b;
    idx = (idx + 1u) & mask;
  }
}

static void fv_omap_init(fv_occ_map *m, size_t cap) {
  m->cap = cap; m->count = m->tombs = 0;
  m->slots = (fv_occ_bucket *)calloc(cap, sizeof *m->slots);
}
static void fv_omap_free(fv_occ_map *m) {
  if (!m->slots) return;
  for (size_t i = 0; i < m->cap; i++) free(m->slots[i].slots.items);
  free(m->slots);
  m->slots = NULL; m->cap = m->count = m->tombs = 0;
}
static void fv_omap_rehash(fv_occ_map *m, size_t ncap) {
  fv_occ_bucket *ns = (fv_occ_bucket *)calloc(ncap, sizeof *ns);
  size_t mask = ncap - 1u;
  size_t kept = 0;
  for (size_t i = 0; i < m->cap; i++) {
    if (!m->slots[i].used || m->slots[i].tomb || m->slots[i].slots.n == 0) {
      free(m->slots[i].slots.items);
      continue;
    }
    size_t idx = (size_t)(fv_mix3(m->slots[i].space, m->slots[i].head_sym, m->slots[i].arg0) & mask);
    while (ns[idx].used) idx = (idx + 1u) & mask;
    ns[idx] = m->slots[i];
    kept++;
  }
  free(m->slots);
  m->slots = ns; m->cap = ncap; m->count = kept; m->tombs = 0;
}
static inline fv_occ_bucket *fv_omap_find(const fv_occ_map *m, uint32_t sp, uint32_t hsym, fv_term arg0) {
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(fv_mix3(sp, hsym, arg0) & mask);
  for (;;) {
    fv_occ_bucket *b = &m->slots[idx];
    if (!b->used) return NULL;
    if (!b->tomb && b->space == sp && b->head_sym == hsym && b->arg0 == arg0) return b;
    idx = (idx + 1u) & mask;
  }
}
static size_t fv_omap_add(fv_occ_map *m, uint32_t sp, uint32_t hsym, fv_term arg0, uint32_t sidx) {
  if ((m->count + m->tombs + 1u) * 2u >= m->cap) {
    size_t ncap = (m->count * 4u >= m->cap) ? m->cap * 2u : m->cap;
    fv_omap_rehash(m, ncap);
  }
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(fv_mix3(sp, hsym, arg0) & mask);
  size_t first_tomb = SIZE_MAX;
  for (;;) {
    fv_occ_bucket *b = &m->slots[idx];
    if (!b->used) {
      if (first_tomb != SIZE_MAX) { b = &m->slots[first_tomb]; m->tombs--; }
      b->used = true; b->tomb = false; b->space = sp; b->head_sym = hsym; b->arg0 = arg0;
      size_t pos = b->slots.n;
      fv_u32_push(&b->slots, sidx);
      m->count++;
      return pos;
    }
    if (b->tomb) {
      if (first_tomb == SIZE_MAX) first_tomb = idx;
    } else if (b->space == sp && b->head_sym == hsym && b->arg0 == arg0) {
      size_t pos = b->slots.n;
      fv_u32_push(&b->slots, sidx);
      return pos;
    }
    idx = (idx + 1u) & mask;
  }
}
static void fv_omap_del_pos(fv_occ_map *m, fv_occ *occs, uint32_t sp, uint32_t hsym,
                            fv_term arg0, size_t pos, bool is_arg0) {
  fv_occ_bucket *b = fv_omap_find(m, sp, hsym, arg0);
  if (!b || pos >= b->slots.n) return;
  uint32_t last = b->slots.items[--b->slots.n];
  if (pos < b->slots.n) {
    b->slots.items[pos] = last;
    if (is_arg0) occs[last].omap_arg0_pos = pos;
    else occs[last].omap_wild_pos = pos;
  }
}

static uint32_t fv_store_add(tcalc_fast_vm *vm, uint32_t sp, fv_term lbl) {
  if (sp >= FV_MAX_SPACES) return UINT32_MAX;
  uint32_t sidx;
  if (vm->free_occ_slots.n > 0) {
    sidx = vm->free_occ_slots.items[--vm->free_occ_slots.n];
  } else {
    if (vm->noccs >= vm->cap_occs) {
      vm->cap_occs = vm->cap_occs ? vm->cap_occs * 2u : 4096u;
      vm->occs = (fv_occ *)realloc(vm->occs, vm->cap_occs * sizeof *vm->occs);
    }
    sidx = (uint32_t)vm->noccs++;
  }
  fv_occ *o = &vm->occs[sidx];
  o->id = sidx + 1u;
  o->label = lbl;
  o->space = sp;
  o->alive = true;
  o->flat = false;
  o->flat_nargs = 0u;
  const fv_node *n = &vm->nodes[lbl];
  if (n->kind == FV_APP) {
    o->has_head = true;
    o->head_sym = (uint32_t)n->val;
    o->has_arg0 = (n->nargs >= 1u);
    o->arg0 = o->has_arg0 ? vm->args[n->arg_off] : FV_NONE;
  } else {
    o->has_head = false;
    o->head_sym = FV_WILD_SYM;
    o->has_arg0 = false;
    o->arg0 = FV_NONE;
  }
  o->sp_pos = vm->space_occs[sp].n;
  fv_u32_push(&vm->space_occs[sp], sidx);
  o->omap_wild_pos = 0;
  o->omap_arg0_pos = 0;
  if (vm->space_needs_omap[sp] && o->has_head) {
    o->omap_wild_pos = fv_omap_add(&vm->omap, sp, o->head_sym, FV_NONE, sidx);
    if (o->has_arg0) o->omap_arg0_pos = fv_omap_add(&vm->omap, sp, o->head_sym, o->arg0, sidx);
  }
  return sidx;
}

static void fv_store_del(tcalc_fast_vm *vm, uint32_t sidx) {
  fv_occ *o = &vm->occs[sidx];
  if (!o->alive) return;
  o->alive = false;
  o->flat = false;
  o->flat_nargs = 0u;
  fv_u32_vec *sv = &vm->space_occs[o->space];
  size_t pos = o->sp_pos;
  uint32_t last = sv->items[--sv->n];
  if (pos < sv->n) {
    sv->items[pos] = last;
    vm->occs[last].sp_pos = pos;
  }
  if (vm->space_needs_omap[o->space] && o->has_head) {
    fv_omap_del_pos(&vm->omap, vm->occs, o->space, o->head_sym, FV_NONE, o->omap_wild_pos, false);
    if (o->has_arg0) fv_omap_del_pos(&vm->omap, vm->occs, o->space, o->head_sym, o->arg0, o->omap_arg0_pos, true);
  }
  fv_u32_push(&vm->free_occ_slots, sidx);
}

/* -------------------------------------------------------------------------
 * Pattern matching, exact local unification, guards, and instantiation
 * ------------------------------------------------------------------------- */
static bool fv_pat_is_ground(const tcalc_fast_vm *vm, fv_term t) {
  const fv_node *n = &vm->nodes[t];
  if (n->kind == FV_LOCAL || n->kind == FV_FRESH) return false;
  if (n->kind == FV_LAM) return fv_pat_is_ground(vm, vm->args[n->arg_off]);
  if (n->kind == FV_APP || n->kind == FV_APPLY) {
    for (uint8_t i = 0; i < n->nargs; i++)
      if (!fv_pat_is_ground(vm, vm->args[n->arg_off + i])) return false;
  }
  return true;
}

/* Match pattern `pat` against ground occurrence label `lbl` under `env`. */
static inline bool fv_match_ground(const tcalc_fast_vm *vm, fv_term pat, fv_term lbl, fv_term *env) {
  const fv_node *pn = &vm->nodes[pat];
  if (!(pn->lbr & FV_FLAG_LOCAL)) return pat == lbl;
  if (pn->kind == FV_LOCAL) {
    uint32_t ix = (uint32_t)pn->val;
    if (env[ix] == FV_NONE) { env[ix] = lbl; return true; }
    return env[ix] == lbl;
  }
  const fv_node *ln = &vm->nodes[lbl];
  if (pn->kind != ln->kind) return false;
  if (pn->kind == FV_APP) {
    uint8_t na = pn->nargs;
    if (pn->val != ln->val || na != ln->nargs) return false;
    if (na == 0u) return true;
    const fv_term *pa = &vm->args[pn->arg_off];
    const fv_term *la = &vm->args[ln->arg_off];
    if (na == 1u) return fv_match_ground(vm, pa[0], la[0], env);
    if (na == 2u) return fv_match_ground(vm, pa[0], la[0], env) && fv_match_ground(vm, pa[1], la[1], env);
    if (na == 3u) return fv_match_ground(vm, pa[0], la[0], env) && fv_match_ground(vm, pa[1], la[1], env) && fv_match_ground(vm, pa[2], la[2], env);
    for (uint8_t i = 0; i < na; i++)
      if (!fv_match_ground(vm, pa[i], la[i], env))
        return false;
    return true;
  }
  if (pn->kind == FV_LAM)
    return fv_match_ground(vm, vm->args[pn->arg_off], vm->args[ln->arg_off], env);
  return pat == lbl;
}

/* Exact first-order/Miller unification of two pattern terms under `env`
 * (where `env[i]` may be ground or another pattern term / FV_NONE).
 * Used for `TR_G_DIFFERENT` and `TR_G_EQUAL` with unbound guard locals! */
static fv_term fv_deref_pat(const tcalc_fast_vm *vm, fv_term t, const fv_term *env) {
  while (t != FV_NONE && vm->nodes[t].kind == FV_LOCAL) {
    uint32_t ix = (uint32_t)vm->nodes[t].val;
    if (env[ix] == FV_NONE || env[ix] == t) break;
    t = env[ix];
  }
  return t;
}

static bool fv_occurs_in(const tcalc_fast_vm *vm, uint32_t var_ix, fv_term t, const fv_term *env) {
  t = fv_deref_pat(vm, t, env);
  const fv_node *n = &vm->nodes[t];
  if (!(n->lbr & FV_FLAG_LOCAL)) return false;
  if (n->kind == FV_LOCAL) return (uint32_t)n->val == var_ix;
  if (n->kind == FV_LAM) return fv_occurs_in(vm, var_ix, vm->args[n->arg_off], env);
  if (n->kind == FV_APP) {
    for (uint8_t i = 0; i < n->nargs; i++)
      if (fv_occurs_in(vm, var_ix, vm->args[n->arg_off + i], env)) return true;
  }
  return false;
}

static bool fv_unify_pat(const tcalc_fast_vm *vm, fv_term a, fv_term b, fv_term *env) {
  a = fv_deref_pat(vm, a, env);
  b = fv_deref_pat(vm, b, env);
  if (a == b) return true;
  const fv_node *na = &vm->nodes[a];
  const fv_node *nb = &vm->nodes[b];
  if (!((na->lbr | nb->lbr) & FV_FLAG_LOCAL)) return false;
  if (na->kind == FV_LOCAL) {
    uint32_t ix = (uint32_t)na->val;
    if (fv_occurs_in(vm, ix, b, env)) return false;
    env[ix] = b;
    return true;
  }
  if (nb->kind == FV_LOCAL) {
    uint32_t ix = (uint32_t)nb->val;
    if (fv_occurs_in(vm, ix, a, env)) return false;
    env[ix] = a;
    return true;
  }
  if (na->kind != nb->kind) return false;
  if (na->kind == FV_APP) {
    if (na->val != nb->val || na->nargs != nb->nargs) return false;
    for (uint8_t i = 0; i < na->nargs; i++)
      if (!fv_unify_pat(vm, vm->args[na->arg_off + i], vm->args[nb->arg_off + i], env))
        return false;
    return true;
  }
  if (na->kind == FV_LAM)
    return fv_unify_pat(vm, vm->args[na->arg_off], vm->args[nb->arg_off], env);
  return false;
}

/* Read-only intern table probe: returns exact interned fv_term or FV_KEY_ABSENT. */
static inline fv_term fv_intern_lookup(const tcalc_fast_vm *vm, fv_kind kind, uint64_t val,
                                       const fv_term *ch, uint8_t nargs) {
  uint64_t h = fv_hash_node(kind, val, ch, nargs);
  uint64_t tag = h & 0xFFFFFFFF00000000ULL;
  size_t mask = vm->intern_cap - 1u;
  size_t idx = (size_t)(h & mask);
  for (;;) {
    uint64_t slot = vm->intern_ht[idx];
    if (slot == 0u) return FV_KEY_ABSENT;
    if ((slot & 0xFFFFFFFF00000000ULL) == tag) {
      fv_term id = (fv_term)(slot & 0xFFFFFFFFu);
      const fv_node *n = &vm->nodes[id];
      if (n->hash == h && n->kind == (uint8_t)kind && n->nargs == nargs && n->val == val) {
        if (nargs == 0) return id;
        const fv_term *na = &vm->args[n->arg_off];
        if (nargs == 1) { if (na[0] == ch[0]) return id; }
        else if (nargs == 2) { if (na[0] == ch[0] && na[1] == ch[1]) return id; }
        else if (nargs == 3) { if (na[0] == ch[0] && na[1] == ch[1] && na[2] == ch[2]) return id; }
        else if (memcmp(na, ch, nargs * sizeof *ch) == 0) return id;
      }
    }
    idx = (idx + 1u) & mask;
  }
}

/* Resolve a pattern to a ground interned term without allocating.
 * Returns:
 *   - FV_NONE:       pattern contains an unbound local/fresh (must use wildcard)
 *   - FV_KEY_ABSENT: pattern is ground, and its ground term is not yet interned
 *                    (guaranteed to match zero live occurrences!)
 *   - other fv_term: exact interned ground term ID. */
static fv_term fv_fast_ground_key(const tcalc_fast_vm *vm, fv_term pat, const fv_term *env) {
  const fv_node *n = &vm->nodes[pat];
  if (!(n->lbr & FV_FLAG_ANY)) return pat;
  switch ((fv_kind)n->kind) {
  case FV_LOCAL:
    return env[(uint32_t)n->val];
  case FV_CODE:
  case FV_STR:
  case FV_NAME:
  case FV_BVAR:
    return pat;
  case FV_LAM: {
    fv_term c0 = vm->args[n->arg_off];
    fv_term b = fv_fast_ground_key(vm, c0, env);
    if (b == FV_NONE || b == FV_KEY_ABSENT) return b;
    if (b == c0) return pat;
    return fv_intern_lookup(vm, FV_LAM, 0u, &b, 1u);
  }
  case FV_APP: {
    uint8_t k = n->nargs;
    if (k == 0u) return pat;
    if (k > 16u) return FV_NONE;
    fv_term buf[16];
    uint32_t aoff = n->arg_off;
    bool changed = false;
    bool absent = false;
    for (uint8_t i = 0; i < k; i++) {
      fv_term c = vm->args[aoff + i];
      fv_term a = fv_fast_ground_key(vm, c, env);
      if (a == FV_NONE) return FV_NONE;
      if (a == FV_KEY_ABSENT) absent = true;
      buf[i] = a;
      changed |= (a != c);
    }
    if (absent) return FV_KEY_ABSENT;
    if (!changed) return pat;
    return fv_intern_lookup(vm, FV_APP, n->val, buf, k);
  }
  default:
    return FV_NONE;
  }
}

/* Instantiate a `makes` template (supporting FV_LOCAL, FV_FRESH, FV_APPLY). */
static fv_term fv_inst_make(tcalc_fast_vm *vm, fv_term tmpl, const fv_term *env, const fv_term *freshes) {
  const fv_node *n = &vm->nodes[tmpl];
  if (!(n->lbr & FV_FLAG_ANY)) return tmpl;
  switch ((fv_kind)n->kind) {
  case FV_CODE:
  case FV_STR:
  case FV_NAME:
  case FV_BVAR:
    return tmpl;
  case FV_LOCAL:
    return env[(uint32_t)n->val];
  case FV_FRESH:
    return freshes[(uint32_t)n->val];
  case FV_LAM: {
    fv_term b = vm->args[n->arg_off];
    fv_term b2 = fv_inst_make(vm, b, env, freshes);
    return (b2 == b) ? tmpl : fv_mk_lam(vm, b2);
  }
  case FV_APP: {
    uint8_t k = n->nargs;
    if (k == 0u) return tmpl;
    uint32_t sym = (uint32_t)n->val;
    uint32_t aoff = n->arg_off;
    fv_term small[16];
    fv_term *buf = k <= 16u ? small : (fv_term *)malloc(k * sizeof *buf);
    bool changed = false;
    for (uint8_t i = 0; i < k; i++) {
      fv_term a = vm->args[aoff + i];
      buf[i] = fv_inst_make(vm, a, env, freshes);
      changed |= (buf[i] != a);
    }
    fv_term res = changed ? fv_mk_app(vm, sym, buf, k) : tmpl;
    if (buf != small) free(buf);
    return res;
  }
  case FV_APPLY: {
    uint8_t k = n->nargs;
    uint32_t aoff = n->arg_off;
    fv_term fn = fv_inst_make(vm, vm->args[aoff], env, freshes);
    fv_term small[16];
    fv_term *buf = (k - 1u) <= 16u ? small : (fv_term *)malloc((k - 1u) * sizeof *buf);
    for (uint8_t i = 1; i < k; i++) buf[i - 1u] = fv_inst_make(vm, vm->args[aoff + i], env, freshes);
    fv_term res = fv_beta_reduce(vm, fn, buf, (uint8_t)(k - 1u));
    if (buf != small) free(buf);
    return res;
  }
  }
  return tmpl;
}

/* Evaluate all guards of rule `r` under current `env` (O(1) for TR_G_NONE!). */
static bool fv_check_guards(const tcalc_fast_vm *vm, const fv_rule *r, const fv_term *env) {
  for (uint32_t gi = 0; gi < r->nguards; gi++) {
    const fv_guard *g = &r->guards[gi];
    switch (g->kind) {
    case TR_G_DIFFERENT: {
      /* Fast 1-instruction path when both sides resolve directly to ground! */
      fv_term ga = fv_fast_ground_key(vm, g->a, env);
      fv_term gb = fv_fast_ground_key(vm, g->b, env);
      if (ga != FV_NONE && gb != FV_NONE && !(ga == FV_KEY_ABSENT && gb == FV_KEY_ABSENT)) {
        if (ga == gb) return false;
        break;
      }
      fv_term ecopy[FV_MAX_LOCALS];
      memcpy(ecopy, env, r->locals * sizeof *ecopy);
      if (fv_unify_pat(vm, g->a, g->b, ecopy)) return false;
      break;
    }
    case TR_G_EQUAL: {
      fv_term ecopy[FV_MAX_LOCALS];
      memcpy(ecopy, env, r->locals * sizeof *ecopy);
      if (!fv_unify_pat(vm, g->a, g->b, ecopy)) return false;
      break;
    }
    case TR_G_LESS:
    case TR_G_LE: {
      fv_term ga = fv_deref_pat(vm, g->a, env);
      fv_term gb = fv_deref_pat(vm, g->b, env);
      if (vm->nodes[ga].kind != FV_CODE || vm->nodes[gb].kind != FV_CODE) return false;
      int64_t va = (int64_t)vm->nodes[ga].val;
      int64_t vb = (int64_t)vm->nodes[gb].val;
      if (g->kind == TR_G_LESS ? !(va < vb) : !(va <= vb)) return false;
      break;
    }
    case TR_G_NONE:
    case TR_G_ANY:
    case TR_G_COUNT: {
      uint32_t sp = g->space;
      if (sp >= FV_MAX_SPACES) {
        if (g->kind == TR_G_ANY || (g->kind == TR_G_COUNT && g->number != 0)) return false;
        break;
      }
      const fv_u32_vec *cands = NULL;
      const fv_node *pn = &vm->nodes[g->a];
      if (pn->kind == FV_APP) {
        uint32_t hsym = (uint32_t)pn->val;
        fv_term key = FV_NONE;
        if (pn->nargs >= 1u) key = fv_fast_ground_key(vm, vm->args[pn->arg_off], env);
        fv_occ_bucket *ob = (key == FV_KEY_ABSENT) ? NULL : fv_omap_find(&vm->omap, sp, hsym, key);
        if (!ob || ob->slots.n == 0) {
          if (g->kind == TR_G_ANY) return false;
          if (g->kind == TR_G_COUNT && g->number != 0) return false;
          break;
        }
        cands = &ob->slots;
      } else {
        cands = &vm->space_occs[sp];
        if (cands->n == 0) {
          if (g->kind == TR_G_ANY) return false;
          if (g->kind == TR_G_COUNT && g->number != 0) return false;
          break;
        }
      }
      uint64_t matches = 0;
      for (size_t i = 0; i < cands->n; i++) {
        uint32_t sidx = cands->items[i];
        if (!vm->occs[sidx].alive) continue;
        fv_term ecopy[FV_MAX_LOCALS];
        memcpy(ecopy, env, r->locals * sizeof *ecopy);
        if (fv_match_ground(vm, g->a, vm->occs[sidx].label, ecopy)) {
          matches++;
          if (g->kind == TR_G_NONE) return false;
          if (g->kind == TR_G_ANY) break;
        }
      }
      if (g->kind == TR_G_ANY && matches == 0) return false;
      if (g->kind == TR_G_COUNT && matches != g->number) return false;
      break;
    }
    default:
      return false;
    }
  }
  return true;
}

static inline bool sidx_used(const uint32_t *chosen, size_t n, uint32_t sidx) {
  for (size_t i = 0; i < n; i++) if (chosen[i] == sidx) return true;
  return false;
}

static void fv_commit(tcalc_fast_vm *vm, const fv_rule *r, const uint32_t *chosen, const fv_term *env) {
  fv_term freshes[FV_MAX_FRESH];
  for (uint32_t i = 0; i < r->fresh; i++) freshes[i] = fv_mk_name(vm, vm->next_fresh++);

  size_t ri = (size_t)(r - vm->rules);
  bool obs_fire = __builtin_expect(vm->obs != NULL, 0) &&
                  (!vm->obs_watch || vm->obs_watch[ri]);
  tr_term obs_takes[FV_MAX_LEGS];
  tr_term obs_reads[FV_MAX_LEGS];
  tr_term obs_makes[FV_MAX_MAKES];
  uint32_t obs_msp[FV_MAX_MAKES];
  if (__builtin_expect(obs_fire, 0)) {
    for (uint32_t i = 0; i < r->ntakes; i++) obs_takes[i] = fv_export_occ(vm, &vm->occs[chosen[i]]);
    for (uint32_t i = 0; i < r->nreads; i++) obs_reads[i] = fv_export_occ(vm, &vm->occs[chosen[r->ntakes + i]]);
  }

  /* Fast in-place uninterned flat root for linear single-take/single-make rules
   * in unindexed non-wild spaces (eliminates top-level root fv_intern calls!). */
  if (r->inplace_flat) {
    uint8_t k = r->makes0_nargs;
    uint32_t aoff = r->makes0_arg_off;
    fv_term tmp[16];
    for (uint8_t i = 0; i < k; i++)
      tmp[i] = fv_inst_make(vm, vm->args[aoff + i], env, freshes);
    fv_occ *o = &vm->occs[chosen[0]];
    o->flat = true;
    o->label = FV_NONE;
    o->has_head = true;
    o->head_sym = r->makes0_sym;
    o->flat_nargs = k;
    for (uint8_t i = 0; i < k; i++) o->flat_args[i] = tmp[i];
    o->has_arg0 = (k >= 1u);
    o->arg0 = k ? tmp[0] : FV_NONE;
    vm->stats.steps++;
    if (__builtin_expect(obs_fire, 0)) {
      obs_makes[0] = fv_export_occ(vm, o);
      obs_msp[0] = r->makes[0].space;
      vm->obs(vm->obs_ud, ri, obs_takes, r->ntakes, obs_reads, r->nreads, obs_makes, obs_msp, 1u);
    }
    return;
  }

  /* Fast in-place update for linear single-take/single-make rules in unindexed spaces
   * (exact multiset semantics, zero space_occs / free_occ_slots / omap churn!). */
  if (r->inplace_single) {
    fv_term lbl = fv_inst_make(vm, r->makes[0].pat, env, freshes);
    fv_occ *o = &vm->occs[chosen[0]];
    o->flat = false;
    o->flat_nargs = 0u;
    o->label = lbl;
    const fv_node *n = &vm->nodes[lbl];
    if (n->kind == FV_APP) {
      o->has_head = true;
      o->head_sym = (uint32_t)n->val;
      o->has_arg0 = (n->nargs >= 1u);
      o->arg0 = o->has_arg0 ? vm->args[n->arg_off] : FV_NONE;
    } else {
      o->has_head = false;
      o->head_sym = FV_WILD_SYM;
      o->has_arg0 = false;
      o->arg0 = FV_NONE;
    }
    vm->stats.steps++;
    if (__builtin_expect(obs_fire, 0)) {
      obs_makes[0] = fv_export_cached(vm, lbl);
      obs_msp[0] = r->makes[0].space;
      vm->obs(vm->obs_ud, ri, obs_takes, r->ntakes, obs_reads, r->nreads, obs_makes, obs_msp, 1u);
    }
    return;
  }

  /* Instantiate all makes BEFORE deleting takes (safe even though env holds fv_terms) */
  fv_term made_lbls[FV_MAX_MAKES];
  for (uint32_t i = 0; i < r->nmakes; i++)
    made_lbls[i] = fv_inst_make(vm, r->makes[i].pat, env, freshes);

  for (uint32_t i = 0; i < r->ntakes; i++) fv_store_del(vm, chosen[i]);
  for (uint32_t i = 0; i < r->nmakes; i++) fv_store_add(vm, r->makes[i].space, made_lbls[i]);
  vm->stats.steps++;
  if (__builtin_expect(obs_fire, 0)) {
    for (uint32_t i = 0; i < r->nmakes; i++) {
      obs_makes[i] = fv_export_cached(vm, made_lbls[i]);
      obs_msp[i] = r->makes[i].space;
    }
    vm->obs(vm->obs_ud, ri, obs_takes, r->ntakes, obs_reads, r->nreads, obs_makes, obs_msp, r->nmakes);
  }
}

static bool fv_search_legs(tcalc_fast_vm *vm, const fv_rule *r, uint32_t leg,
                           uint32_t *chosen, const fv_term *env) {
  uint32_t total = r->ntakes + r->nreads;
  if (leg == total) {
    if (!fv_check_guards(vm, r, env)) return false;
    fv_commit(vm, r, chosen, env);
    return true;
  }
  const fv_pat lp = (leg < r->ntakes) ? r->takes[leg] : r->reads[leg - r->ntakes];
  uint32_t sp = lp.space;
  if (sp >= FV_MAX_SPACES) return false;

  const fv_u32_vec *cands = NULL;
  const fv_node *pn = &vm->nodes[lp.pat];
  if (pn->kind == FV_APP) {
    uint32_t hsym = (uint32_t)pn->val;
    fv_term key = FV_NONE;
    if (pn->nargs >= 1u) key = fv_fast_ground_key(vm, vm->args[pn->arg_off], env);
    if (key == FV_KEY_ABSENT) return false;
    fv_occ_bucket *ob = fv_omap_find(&vm->omap, sp, hsym, key);
    if (!ob || ob->slots.n == 0) return false;
    cands = &ob->slots;
  } else {
    cands = &vm->space_occs[sp];
    if (cands->n == 0) return false;
  }

  uint32_t distinct_limit = (leg < r->ntakes) ? leg : r->ntakes;
  for (size_t i = 0; i < cands->n; i++) {
    uint32_t sidx = cands->items[i];
    if (!vm->occs[sidx].alive) continue;
    if (sidx_used(chosen, distinct_limit, sidx)) continue;
    fv_term next_env[FV_MAX_LOCALS];
    memcpy(next_env, env, r->locals * sizeof *next_env);
    if (!fv_match_ground(vm, lp.pat, vm->occs[sidx].label, next_env)) continue;
    chosen[leg] = sidx;
    if (fv_search_legs(vm, r, leg + 1u, chosen, next_env)) return true;
  }
  return false;
}

static inline bool fv_try_rule_occ0(tcalc_fast_vm *vm, uint32_t ri, uint32_t sidx, fv_term lbl0) {
  const fv_rule *r = &vm->rules[ri];
  if (r->takes0_kind == FV_APP) {
    const fv_node *ln = &vm->nodes[lbl0];
    if (ln->nargs != r->takes0_nargs) return false;
  }
  fv_term env[FV_MAX_LOCALS];
  memset(env, 0, r->locals * sizeof *env);
  if (!fv_match_ground(vm, r->takes[0].pat, lbl0, env)) return false;
  uint32_t chosen[FV_MAX_LEGS];
  chosen[0] = sidx;
  if (r->ntakes == 1u && r->nreads == 0u) {
    if (r->nguards > 0u && !fv_check_guards(vm, r, env)) return false;
    fv_commit(vm, r, chosen, env);
    return true;
  }
  return fv_search_legs(vm, r, 1u, chosen, env);
}

static inline bool fv_try_vec(tcalc_fast_vm *vm, const fv_u32_vec *vec, uint32_t sidx, fv_term lbl0) {
  for (size_t i = 0; i < vec->n; i++) {
    if (fv_try_rule_occ0(vm, vec->items[i], sidx, lbl0)) return true;
  }
  return false;
}

static inline bool fv_try_bucket(tcalc_fast_vm *vm, uint32_t sp, uint32_t hsym,
                                 uint32_t a0sym, uint32_t sidx, fv_term lbl0) {
  fv_rule_bucket *b = fv_rmap_get(&vm->rmap, sp, hsym, a0sym, false);
  if (!b) return false;
  return fv_try_vec(vm, &b->rules, sidx, lbl0);
}

static inline bool fv_try_rule_occ0_flat(tcalc_fast_vm *vm, uint32_t ri, uint32_t sidx, const fv_occ *o0) {
  const fv_rule *r = &vm->rules[ri];
  uint8_t na = r->takes0_nargs;
  if (o0->flat_nargs != na) return false;
  fv_term env[FV_MAX_LOCALS];
  memset(env, 0, r->locals * sizeof *env);
  if (na > 0u) {
    const fv_term *pa = &vm->args[vm->nodes[r->takes[0].pat].arg_off];
    if (na == 1u) {
      if (!fv_match_ground(vm, pa[0], o0->flat_args[0], env)) return false;
    } else if (na == 2u) {
      if (!fv_match_ground(vm, pa[0], o0->flat_args[0], env) ||
          !fv_match_ground(vm, pa[1], o0->flat_args[1], env)) return false;
    } else if (na == 3u) {
      if (!fv_match_ground(vm, pa[0], o0->flat_args[0], env) ||
          !fv_match_ground(vm, pa[1], o0->flat_args[1], env) ||
          !fv_match_ground(vm, pa[2], o0->flat_args[2], env)) return false;
    } else {
      for (uint8_t i = 0; i < na; i++)
        if (!fv_match_ground(vm, pa[i], o0->flat_args[i], env)) return false;
    }
  }
  uint32_t chosen[FV_MAX_LEGS];
  chosen[0] = sidx;
  if (r->ntakes == 1u && r->nreads == 0u) {
    if (r->nguards > 0u && !fv_check_guards(vm, r, env)) return false;
    fv_commit(vm, r, chosen, env);
    return true;
  }
  return fv_search_legs(vm, r, 1u, chosen, env);
}

static inline bool fv_try_vec_flat(tcalc_fast_vm *vm, const fv_u32_vec *vec, uint32_t sidx, const fv_occ *o0) {
  for (size_t i = 0; i < vec->n; i++) {
    if (fv_try_rule_occ0_flat(vm, vec->items[i], sidx, o0)) return true;
  }
  return false;
}

static inline bool fv_try_bucket_flat(tcalc_fast_vm *vm, uint32_t sp, uint32_t hsym,
                                      uint32_t a0sym, uint32_t sidx, const fv_occ *o0) {
  fv_rule_bucket *b = fv_rmap_get(&vm->rmap, sp, hsym, a0sym, false);
  if (!b) return false;
  return fv_try_vec_flat(vm, &b->rules, sidx, o0);
}

static bool fv_step_one(tcalc_fast_vm *vm) {
  for (uint32_t ai = 0; ai < vm->nactive_spaces; ai++) {
    uint32_t sp = vm->active_spaces[ai];
    const fv_u32_vec *sv = &vm->space_occs[sp];
    const size_t base = (size_t)sp * vm->sym_cap;
    for (size_t i = 0; i < sv->n; i++) {
      uint32_t sidx = sv->items[i];
      const fv_occ *o0 = &vm->occs[sidx];
      if (!o0->alive) continue;
      if (o0->flat) {
        if (o0->head_sym < vm->sym_cap) {
          size_t slot = base + o0->head_sym;
          if (vm->sym_has_a0[slot] && o0->has_arg0 && vm->nodes[o0->arg0].kind == FV_APP) {
            uint32_t a0sym = (uint32_t)vm->nodes[o0->arg0].val;
            if (fv_try_bucket_flat(vm, sp, o0->head_sym, a0sym, sidx, o0)) return true;
          }
          const fv_u32_vec *wv = &vm->sym_wild_rules[slot];
          if (wv->n > 0 && fv_try_vec_flat(vm, wv, sidx, o0)) return true;
        }
        continue;
      }
      if (o0->has_head && o0->head_sym < vm->sym_cap) {
        size_t slot = base + o0->head_sym;
        if (vm->sym_has_a0[slot] && o0->has_arg0 && vm->nodes[o0->arg0].kind == FV_APP) {
          uint32_t a0sym = (uint32_t)vm->nodes[o0->arg0].val;
          if (fv_try_bucket(vm, sp, o0->head_sym, a0sym, sidx, o0->label)) return true;
        }
        const fv_u32_vec *wv = &vm->sym_wild_rules[slot];
        if (wv->n > 0 && fv_try_vec(vm, wv, sidx, o0->label)) return true;
      }
      if (vm->space_wild_rules[sp].n > 0 &&
          fv_try_vec(vm, &vm->space_wild_rules[sp], sidx, o0->label))
        return true;
    }
  }
  for (size_t i = 0; i < vm->zero_take_rules.n; i++) {
    const fv_rule *r = &vm->rules[vm->zero_take_rules.items[i]];
    fv_term env[FV_MAX_LOCALS];
    memset(env, 0, r->locals * sizeof *env);
    uint32_t chosen[FV_MAX_LEGS];
    if (fv_search_legs(vm, r, 0u, chosen, env)) return true;
  }
  return false;
}

/* -------------------------------------------------------------------------
 * Public lifecycle & API
 * ------------------------------------------------------------------------- */
tcalc_fast_vm *tcalc_fast_vm_create(tr_ctx *tctx, const tc_program *prog) {
  if (!tctx || !prog) return NULL;
  tcalc_fast_vm *vm = (tcalc_fast_vm *)calloc(1, sizeof *vm);
  vm->tctx = tctx;
  vm->cap_nodes = 16384u;
  vm->nodes = (fv_node *)calloc(vm->cap_nodes, sizeof *vm->nodes);
  vm->nnodes = 1u; /* slot 0 = FV_NONE */
  vm->cap_args = 32768u;
  vm->args = (fv_term *)calloc(vm->cap_args, sizeof *vm->args);
  vm->intern_cap = 32768u;
  vm->intern_ht = (uint64_t *)calloc(vm->intern_cap, sizeof *vm->intern_ht);
  vm->imp_cap = 16384u;
  vm->imp_ht = (tr_to_fv_slot *)calloc(vm->imp_cap, sizeof *vm->imp_ht);
  fv_memo_init(&vm->shift_memo, 512u);
  fv_memo_init(&vm->subst_memo, 1024u);
  fv_rmap_init(&vm->rmap, 4096u);
  fv_omap_init(&vm->omap, 16384u);
  vm->next_fresh = 1u;

  vm->nrules = prog->nrules;
  vm->rules = (fv_rule *)calloc(prog->nrules, sizeof *vm->rules);

  for (size_t ri = 0; ri < prog->nrules; ri++) {
    const tc_rule *sr = &prog->rules[ri];
    fv_rule *dr = &vm->rules[ri];
    if (sr->ntells > 0 || sr->napart > 0 || sr->locals > FV_MAX_LOCALS ||
        sr->fresh > FV_MAX_FRESH || sr->ntakes > FV_MAX_LEGS ||
        sr->nreads > FV_MAX_LEGS || sr->nmakes > FV_MAX_MAKES) {
      tcalc_fast_vm_destroy(vm);
      return NULL;
    }
    dr->locals = (uint32_t)sr->locals;
    dr->fresh  = (uint32_t)sr->fresh;
    dr->ntakes = (uint32_t)sr->ntakes;
    dr->nreads = (uint32_t)sr->nreads;
    dr->nmakes = (uint32_t)sr->nmakes;
    dr->nguards = (uint32_t)sr->nguards;

    for (size_t i = 0; i < sr->ntakes; i++) {
      fv_term p = tcalc_fast_vm_import(vm, sr->takes[i].pattern);
      if (p == FV_NONE || sr->takes[i].space >= FV_MAX_SPACES) { tcalc_fast_vm_destroy(vm); return NULL; }
      dr->takes[i] = (fv_pat){sr->takes[i].space, p};
      if (i > 0) vm->space_needs_omap[sr->takes[i].space] = true;
    }
    for (size_t i = 0; i < sr->nreads; i++) {
      fv_term p = tcalc_fast_vm_import(vm, sr->reads[i].pattern);
      if (p == FV_NONE || sr->reads[i].space >= FV_MAX_SPACES) { tcalc_fast_vm_destroy(vm); return NULL; }
      dr->reads[i] = (fv_pat){sr->reads[i].space, p};
      vm->space_needs_omap[sr->reads[i].space] = true;
    }
    for (size_t i = 0; i < sr->nmakes; i++) {
      if (sr->makes[i].schema_locals > 0 || sr->makes[i].space >= FV_MAX_SPACES) {
        tcalc_fast_vm_destroy(vm); return NULL;
      }
      fv_term l = tcalc_fast_vm_import(vm, sr->makes[i].label);
      if (l == FV_NONE) { tcalc_fast_vm_destroy(vm); return NULL; }
      dr->makes[i] = (fv_pat){sr->makes[i].space, l};
    }
    if (sr->nguards > 0) {
      dr->guards = (fv_guard *)calloc(sr->nguards, sizeof *dr->guards);
      for (size_t gi = 0; gi < sr->nguards; gi++) {
        const tr_guard *sg = &sr->guards[gi];
        if (sg->kind == TR_G_COLLECT) { tcalc_fast_vm_destroy(vm); return NULL; }
        fv_term ga = tcalc_fast_vm_import(vm, sg->a);
        fv_term gb = (sg->b != TR_NONE) ? tcalc_fast_vm_import(vm, sg->b) : FV_NONE;
        if (ga == FV_NONE || (sg->b != TR_NONE && gb == FV_NONE)) {
          tcalc_fast_vm_destroy(vm); return NULL;
        }
        uint32_t gsp = (sr->guard_exts) ? sr->guard_exts[gi].space : 0u;
        if ((sg->kind == TR_G_NONE || sg->kind == TR_G_ANY || sg->kind == TR_G_COUNT) &&
            gsp < FV_MAX_SPACES) {
          vm->space_needs_omap[gsp] = true;
        }
        dr->guards[gi] = (fv_guard){
          sg->kind, gsp, ga, gb, sg->number,
          fv_pat_is_ground(vm, ga),
          gb != FV_NONE ? fv_pat_is_ground(vm, gb) : true
        };
      }
    }

    /* Index rule on takes[0] */
    if (dr->ntakes == 0) {
      fv_u32_push(&vm->zero_take_rules, (uint32_t)ri);
    } else {
      uint32_t sp = dr->takes[0].space;
      vm->has_rules_in_space[sp] = true;
      fv_term p0 = dr->takes[0].pat;
      dr->takes0_kind = vm->nodes[p0].kind;
      dr->takes0_nargs = vm->nodes[p0].nargs;
      uint32_t hsym = FV_WILD_SYM, a0sym = FV_WILD_SYM;
      if (vm->nodes[p0].kind == FV_APP) {
        hsym = (uint32_t)vm->nodes[p0].val;
        if ((size_t)hsym + 1u > vm->sym_cap) vm->sym_cap = (size_t)hsym + 1u;
        if (vm->nodes[p0].nargs >= 1u) {
          fv_term a0 = vm->args[vm->nodes[p0].arg_off];
          if (vm->nodes[a0].kind == FV_APP) a0sym = (uint32_t)vm->nodes[a0].val;
        }
      }
      if (hsym != FV_WILD_SYM && a0sym != FV_WILD_SYM) {
        fv_rule_bucket *rb = fv_rmap_get(&vm->rmap, sp, hsym, a0sym, true);
        fv_u32_push(&rb->rules, (uint32_t)ri);
      }
    }
  }
  /* Populate direct symbol-indexed dispatch arrays & active spaces & inplace_single flags */
  if (vm->sym_cap == 0u) vm->sym_cap = 1u;
  vm->sym_wild_rules = (fv_u32_vec *)calloc(FV_MAX_SPACES * vm->sym_cap, sizeof *vm->sym_wild_rules);
  vm->sym_has_a0     = (uint8_t *)calloc(FV_MAX_SPACES * vm->sym_cap, 1u);
  for (uint32_t sp = 0; sp < FV_MAX_SPACES; sp++) {
    if (vm->has_rules_in_space[sp]) vm->active_spaces[vm->nactive_spaces++] = sp;
  }
  for (size_t ri = 0; ri < vm->nrules; ri++) {
    fv_rule *dr = &vm->rules[ri];
    if (dr->ntakes == 0u) continue;
    uint32_t sp = dr->takes[0].space;
    fv_term p0 = dr->takes[0].pat;
    if (vm->nodes[p0].kind == FV_APP) {
      uint32_t hsym = (uint32_t)vm->nodes[p0].val;
      bool has_a0 = false;
      if (vm->nodes[p0].nargs >= 1u) {
        fv_term a0 = vm->args[vm->nodes[p0].arg_off];
        if (vm->nodes[a0].kind == FV_APP) has_a0 = true;
      }
      size_t slot = (size_t)sp * vm->sym_cap + hsym;
      if (has_a0) vm->sym_has_a0[slot] = 1u;
      else fv_u32_push(&vm->sym_wild_rules[slot], (uint32_t)ri);
    } else {
      fv_u32_push(&vm->space_wild_rules[sp], (uint32_t)ri);
    }
  }
  for (size_t ri = 0; ri < vm->nrules; ri++) {
    fv_rule *dr = &vm->rules[ri];
    if (dr->ntakes == 1u && dr->nmakes == 1u &&
        dr->takes[0].space == dr->makes[0].space &&
        !vm->space_needs_omap[dr->takes[0].space]) {
      dr->inplace_single = true;
      fv_term mp = dr->makes[0].pat;
      const fv_node *mn = &vm->nodes[mp];
      if (vm->space_wild_rules[dr->takes[0].space].n == 0u &&
          mn->kind == FV_APP && mn->nargs <= 16u) {
        dr->inplace_flat = true;
        dr->makes0_sym = (uint32_t)mn->val;
        dr->makes0_nargs = mn->nargs;
        dr->makes0_arg_off = mn->arg_off;
      }
    }
  }
  /* Pin compiled rule nodes [0 .. pinned_nodes) and initialize GC threshold */
  vm->pinned_nodes = vm->nnodes;
  vm->pinned_args  = vm->nargs;
  vm->gc_threshold = vm->pinned_nodes + 262144u;
  return vm;
}

/* Exact, generic, domain-blind mark-and-compact GC of transient hash-consed
 * nodes [pinned_nodes .. nnodes). Runs strictly between steps when no C stack
 * holds fv_term IDs; preserves all rule terms in place and rebuilds intern_ht
 * and omap over live occurrences. */
static void fv_gc(tcalc_fast_vm *vm) {
  size_t n = vm->nnodes;
  if (n <= vm->pinned_nodes) return;

  uint8_t *mark = (uint8_t *)calloc(n, 1u);
  size_t stk_cap = 4096u, stk_n = 0;
  fv_term *stk = (fv_term *)malloc(stk_cap * sizeof *stk);

  for (uint32_t sp = 0; sp < FV_MAX_SPACES; sp++) {
    const fv_u32_vec *sv = &vm->space_occs[sp];
    for (size_t i = 0; i < sv->n; i++) {
      uint32_t sidx = sv->items[i];
      const fv_occ *o = &vm->occs[sidx];
      if (!o->alive) continue;
      if (o->flat) {
        for (uint8_t k = 0; k < o->flat_nargs; k++) {
          fv_term root = o->flat_args[k];
          if (root >= vm->pinned_nodes && !mark[root]) {
            mark[root] = 1u;
            if (stk_n >= stk_cap) { stk_cap *= 2u; stk = (fv_term *)realloc(stk, stk_cap * sizeof *stk); }
            stk[stk_n++] = root;
          }
        }
      } else {
        fv_term root = o->label;
        if (root >= vm->pinned_nodes && !mark[root]) {
          mark[root] = 1u;
          if (stk_n >= stk_cap) { stk_cap *= 2u; stk = (fv_term *)realloc(stk, stk_cap * sizeof *stk); }
          stk[stk_n++] = root;
        }
      }
    }
  }

  while (stk_n > 0) {
    fv_term t = stk[--stk_n];
    const fv_node *nd = &vm->nodes[t];
    if (nd->kind == FV_LAM || nd->kind == FV_APP || nd->kind == FV_APPLY) {
      uint32_t off = nd->arg_off;
      for (uint8_t i = 0; i < nd->nargs; i++) {
        fv_term ch = vm->args[off + i];
        if (ch >= vm->pinned_nodes && !mark[ch]) {
          mark[ch] = 1u;
          if (stk_n >= stk_cap) { stk_cap *= 2u; stk = (fv_term *)realloc(stk, stk_cap * sizeof *stk); }
          stk[stk_n++] = ch;
        }
      }
    }
  }
  free(stk);

  fv_term *remap = (fv_term *)malloc(n * sizeof *remap);
  for (size_t i = 0; i < vm->pinned_nodes; i++) remap[i] = (fv_term)i;
  size_t new_nnodes = vm->pinned_nodes;
  size_t new_nargs = vm->pinned_args;
  for (size_t i = vm->pinned_nodes; i < n; i++) {
    if (mark[i]) {
      remap[i] = (fv_term)new_nnodes++;
      new_nargs += vm->nodes[i].nargs;
    } else {
      remap[i] = FV_NONE;
    }
  }

  size_t new_cap_args = 32768u;
  while (new_cap_args < new_nargs + 1024u) new_cap_args *= 2u;
  fv_term *new_args = (fv_term *)malloc(new_cap_args * sizeof *new_args);
  if (vm->pinned_args > 0)
    memcpy(new_args, vm->args, vm->pinned_args * sizeof *new_args);

  size_t cur_arg = vm->pinned_args;
  for (size_t i = vm->pinned_nodes; i < n; i++) {
    if (!mark[i]) continue;
    fv_node nd = vm->nodes[i];
    if (nd.nargs > 0) {
      uint32_t old_off = nd.arg_off;
      nd.arg_off = (uint32_t)cur_arg;
      for (uint8_t k = 0; k < nd.nargs; k++)
        new_args[cur_arg + k] = remap[vm->args[old_off + k]];
      nd.hash = fv_hash_node((fv_kind)nd.kind, nd.val, &new_args[cur_arg], nd.nargs);
      cur_arg += nd.nargs;
    } else {
      nd.arg_off = 0u;
    }
    vm->nodes[remap[i]] = nd;
  }

  free(vm->args);
  vm->args = new_args;
  vm->nargs = cur_arg;
  vm->cap_args = new_cap_args;
  vm->nnodes = new_nnodes;

  /* Shrink nodes array if it had grown far beyond live working set */
  size_t want_nodes_cap = 16384u;
  while (want_nodes_cap < new_nnodes * 2u) want_nodes_cap *= 2u;
  if (vm->cap_nodes > want_nodes_cap * 2u) {
    vm->nodes = (fv_node *)realloc(vm->nodes, want_nodes_cap * sizeof *vm->nodes);
    vm->cap_nodes = want_nodes_cap;
  }

  /* Rebuild hash-consing table */
  size_t new_ht_cap = 32768u;
  while (new_ht_cap < new_nnodes * 4u) new_ht_cap *= 2u;
  free(vm->intern_ht);
  vm->intern_ht = (uint64_t *)calloc(new_ht_cap, sizeof *vm->intern_ht);
  vm->intern_cap = new_ht_cap;
  size_t ht_mask = new_ht_cap - 1u;
  for (size_t i = 1; i < new_nnodes; i++) {
    uint64_t h = vm->nodes[i].hash;
    size_t idx = (size_t)(h & ht_mask);
    while (vm->intern_ht[idx] != 0u) idx = (idx + 1u) & ht_mask;
    vm->intern_ht[idx] = (h & 0xFFFFFFFF00000000ULL) | (uint64_t)i;
  }

  /* Remap all live occurrences and rebuild omap cleanly */
  fv_omap_free(&vm->omap);
  fv_omap_init(&vm->omap, 16384u);
  for (uint32_t sp = 0; sp < FV_MAX_SPACES; sp++) {
    const fv_u32_vec *sv = &vm->space_occs[sp];
    for (size_t i = 0; i < sv->n; i++) {
      uint32_t sidx = sv->items[i];
      fv_occ *o = &vm->occs[sidx];
      if (!o->alive) continue;
      if (o->flat) {
        for (uint8_t k = 0; k < o->flat_nargs; k++) o->flat_args[k] = remap[o->flat_args[k]];
        o->arg0 = o->flat_nargs ? o->flat_args[0] : FV_NONE;
      } else {
        o->label = remap[o->label];
        if (o->has_arg0) o->arg0 = remap[o->arg0];
      }
      o->omap_wild_pos = 0;
      o->omap_arg0_pos = 0;
      if (vm->space_needs_omap[sp] && o->has_head) {
        o->omap_wild_pos = fv_omap_add(&vm->omap, sp, o->head_sym, FV_NONE, sidx);
        if (o->has_arg0) o->omap_arg0_pos = fv_omap_add(&vm->omap, sp, o->head_sym, o->arg0, sidx);
      }
    }
  }

  /* Clear tr_term -> fv_term import cache (re-populated lazily on next insert/query) */
  free(vm->imp_ht);
  vm->imp_cap = 16384u;
  vm->imp_count = 0;
  vm->imp_ht = (tr_to_fv_slot *)calloc(vm->imp_cap, sizeof *vm->imp_ht);
  if (vm->exp_cache) memset(vm->exp_cache, 0, vm->exp_cache_cap * sizeof *vm->exp_cache);

  fv_memo_begin(&vm->shift_memo);
  fv_memo_begin(&vm->subst_memo);

  free(remap);
  free(mark);

  size_t headroom = new_nnodes > 262144u ? new_nnodes : 262144u;
  vm->gc_threshold = new_nnodes + headroom;
}

void tcalc_fast_vm_destroy(tcalc_fast_vm *vm) {
  if (!vm) return;
  free(vm->nodes);
  free(vm->args);
  free(vm->intern_ht);
  for (size_t i = 0; i < vm->nstrs; i++) free(vm->strs[i].bytes);
  free(vm->strs);
  free(vm->str_ht);
  fv_memo_free(&vm->shift_memo);
  fv_memo_free(&vm->subst_memo);
  free(vm->imp_ht);
  free(vm->exp_cache);
  if (vm->rules) {
    for (size_t i = 0; i < vm->nrules; i++) free(vm->rules[i].guards);
    free(vm->rules);
  }
  if (vm->sym_wild_rules) {
    for (size_t i = 0; i < FV_MAX_SPACES * vm->sym_cap; i++) free(vm->sym_wild_rules[i].items);
    free(vm->sym_wild_rules);
  }
  free(vm->sym_has_a0);
  for (uint32_t sp = 0; sp < FV_MAX_SPACES; sp++) free(vm->space_wild_rules[sp].items);
  fv_rmap_free(&vm->rmap);
  free(vm->zero_take_rules.items);
  free(vm->occs);
  free(vm->free_occ_slots.items);
  for (uint32_t sp = 0; sp < FV_MAX_SPACES; sp++) free(vm->space_occs[sp].items);
  fv_omap_free(&vm->omap);
  free(vm);
}

bool tcalc_fast_vm_insert(tcalc_fast_vm *vm, uint32_t space, tr_term label) {
  fv_term f = tcalc_fast_vm_import(vm, label);
  if (f == FV_NONE) return false;
  return fv_store_add(vm, space, f) != UINT32_MAX;
}

size_t tcalc_fast_vm_run(tcalc_fast_vm *vm, size_t max_steps) {
  size_t done = 0;
  while (done < max_steps) {
    if (!fv_step_one(vm)) break;
    done++;
    if ((done & 1023u) == 0u && vm->nnodes >= vm->gc_threshold)
      fv_gc(vm);
  }
  if (vm->nnodes >= vm->gc_threshold)
    fv_gc(vm);
  return done;
}

size_t tcalc_fast_vm_space_count(const tcalc_fast_vm *vm, uint32_t space) {
  if (space >= FV_MAX_SPACES) return 0;
  return vm->space_occs[space].n;
}

static inline fv_term fv_occ_materialize(tcalc_fast_vm *vm, fv_occ *o) {
  if (!o->flat) return o->label;
  fv_term lbl = fv_mk_app(vm, o->head_sym, o->flat_args, o->flat_nargs);
  o->label = lbl;
  o->flat = false;
  o->flat_nargs = 0u;
  return lbl;
}

bool tcalc_fast_vm_take_first(tcalc_fast_vm *vm, uint32_t space, tr_term *out_tr_label) {
  if (space >= FV_MAX_SPACES || vm->space_occs[space].n == 0) return false;
  uint32_t sidx = vm->space_occs[space].items[0];
  fv_term lbl = fv_occ_materialize(vm, &vm->occs[sidx]);
  fv_store_del(vm, sidx);
  if (out_tr_label) *out_tr_label = tcalc_fast_vm_export(vm, lbl);
  return true;
}

bool tcalc_fast_vm_space_get(tcalc_fast_vm *vm, uint32_t space, size_t index, tr_term *out_tr_label) {
  if (space >= FV_MAX_SPACES || index >= vm->space_occs[space].n) return false;
  uint32_t sidx = vm->space_occs[space].items[index];
  fv_term lbl = fv_occ_materialize(vm, &vm->occs[sidx]);
  if (out_tr_label) *out_tr_label = tcalc_fast_vm_export(vm, lbl);
  return true;
}

bool tcalc_fast_vm_find_by_key(tcalc_fast_vm *vm, uint32_t space, uint32_t head_sym,
                               tr_term arg0_tr, tr_term *out_tr_label) {
  if (space >= FV_MAX_SPACES) return false;
  fv_term k = tcalc_fast_vm_import(vm, arg0_tr);
  if (k == FV_NONE) return false;
  fv_occ_bucket *ob = fv_omap_find(&vm->omap, space, head_sym, k);
  if (!ob) return false;
  for (size_t i = 0; i < ob->slots.n; i++) {
    uint32_t sidx = ob->slots.items[i];
    if (!vm->occs[sidx].alive) continue;
    if (out_tr_label) *out_tr_label = tcalc_fast_vm_export(vm, vm->occs[sidx].label);
    return true;
  }
  return false;
}

size_t tcalc_fast_vm_list_by_head(tcalc_fast_vm *vm, uint32_t space, uint32_t head_sym,
                                  tr_term **out_labels) {
  if (out_labels) *out_labels = NULL;
  if (space >= FV_MAX_SPACES) return 0;
  fv_occ_bucket *ob = fv_omap_find(&vm->omap, space, head_sym, FV_NONE);
  if (!ob || ob->slots.n == 0) return 0;
  tr_term *arr = (tr_term *)malloc(ob->slots.n * sizeof *arr);
  tr_term *cache = (tr_term *)calloc(vm->nnodes, sizeof *cache);
  size_t n = 0;
  for (size_t i = 0; i < ob->slots.n; i++) {
    uint32_t sidx = ob->slots.items[i];
    if (!vm->occs[sidx].alive) continue;
    arr[n++] = fv_export_rec(vm, vm->occs[sidx].label, cache);
  }
  free(cache);
  if (out_labels) *out_labels = arr;
  else free(arr);
  return n;
}

void tcalc_fast_vm_get_stats(const tcalc_fast_vm *vm, tcalc_fast_stats *out) {
  if (vm && out) *out = vm->stats;
}

void tcalc_fast_vm_set_observer(tcalc_fast_vm *vm, tcalc_fire_obs_fn fn, void *ud,
                                const uint8_t *watch_rules) {
  if (!vm) return;
  vm->obs = fn;
  vm->obs_ud = ud;
  vm->obs_watch = watch_rules;
}

static void fv_print_bounded(const tcalc_fast_vm *vm, fv_term t, FILE *out, int depth) {
  if (t == FV_NONE || t >= vm->nnodes) { fputs("?", out); return; }
  const fv_node *nd = &vm->nodes[t];
  if (nd->kind == FV_STR) {
    size_t idx = (size_t)nd->val;
    if (idx < vm->nstrs)
      fprintf(out, "\"%.*s\"", (int)(vm->strs[idx].len > 40 ? 40 : vm->strs[idx].len), vm->strs[idx].bytes);
    else
      fprintf(out, "\"?str%zu\"", idx);
    return;
  }
  if (nd->kind == FV_BVAR) { fprintf(out, "^%llu", (unsigned long long)nd->val); return; }
  if (nd->kind == FV_NAME) { fprintf(out, "#%u", (unsigned)nd->val); return; }
  if (nd->kind == FV_LAM) {
    if (depth <= 0) { fputs("(lam ...)", out); return; }
    fputs("(lam ", out); fv_print_bounded(vm, vm->args[nd->arg_off], out, depth - 1); fputc(')', out);
    return;
  }
  if (nd->kind == FV_APP) {
    const char *nm = tr_symbol_name(vm->tctx, (uint32_t)nd->val);
    if (nd->nargs == 0) { fputs(nm ? nm : "?", out); return; }
    if (depth <= 0) { fprintf(out, "(%s ...)", nm ? nm : "?"); return; }
    fprintf(out, "(%s", nm ? nm : "?");
    for (uint32_t i = 0; i < nd->nargs; i++) {
      fputc(' ', out);
      fv_print_bounded(vm, vm->args[nd->arg_off + i], out, depth - 1);
    }
    fputc(')', out);
    return;
  }
  fprintf(out, "?k%u", (unsigned)nd->kind);
}

void tcalc_fast_vm_set_min_fresh(tcalc_fast_vm *vm, uint64_t min_fresh) {
  if (vm && min_fresh > vm->next_fresh) vm->next_fresh = min_fresh;
}

void tcalc_fast_vm_dump_space(tcalc_fast_vm *vm, uint32_t space, FILE *out, size_t limit) {
  if (space >= FV_MAX_SPACES) return;
  const fv_u32_vec *sv = &vm->space_occs[space];
  size_t n = sv->n < limit ? sv->n : limit;
  for (size_t i = 0; i < n; i++) {
    fv_occ *o = &vm->occs[sv->items[i]];
    fv_term lbl = fv_occ_materialize(vm, o);
    fprintf(out, "  [fv_occ %u] ", o->id);
    fv_print_bounded(vm, lbl, out, 6);
    fputc('\n', out);
  }
}
