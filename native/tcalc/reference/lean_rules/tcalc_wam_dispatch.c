/* Rule and occurrence indexes for the reference scheduler.
 * tr_fire_ext checks each completed candidate and commits an admitted firing.
 */
#include "tcalc_wam_dispatch.h"

#include <stdlib.h>
#include <string.h>

#define WAM_MAX_SPACES 16u
#define WAM_WILD_SYM   UINT32_MAX
#define WAM_MAX_LOCALS 128u
#define WAM_MAX_LEGS   16u
#define WAM_MAX_MAKES  32u

static inline uint64_t hash_u64(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdULL;
  x ^= x >> 33;
  x *= 0xc4ceb9fe1a85ec53ULL;
  x ^= x >> 33;
  return x;
}

static inline uint64_t mix3(uint32_t a, uint32_t b, uint32_t c) {
  uint64_t h = hash_u64(((uint64_t)a << 32) | (uint64_t)b);
  return hash_u64(h ^ ((uint64_t)c * 0x9e3779b97f4a7c15ULL));
}

/* -------------------------------------------------------------------------
 * Rule index: (space, head_sym, arg0_sym) -> dynamic array of rule indices
 * ------------------------------------------------------------------------- */
typedef struct {
  uint32_t *items;
  size_t    n, cap;
} u32_vec;

static void u32_vec_push(u32_vec *v, uint32_t x) {
  if (v->n >= v->cap) {
    v->cap = v->cap ? v->cap * 2u : 4u;
    v->items = (uint32_t *)realloc(v->items, v->cap * sizeof *v->items);
  }
  v->items[v->n++] = x;
}

typedef struct {
  bool     used;
  uint32_t space;
  uint32_t head_sym;
  uint32_t arg0_sym;
  u32_vec  rules;
} rule_bucket;

typedef struct {
  rule_bucket *slots;
  size_t       cap;
  size_t       count;
} rule_map;

static void rule_map_init(rule_map *m, size_t cap_pow2) {
  m->cap = cap_pow2;
  m->count = 0;
  m->slots = (rule_bucket *)calloc(cap_pow2, sizeof *m->slots);
}

static void rule_map_free(rule_map *m) {
  if (!m->slots) return;
  for (size_t i = 0; i < m->cap; i++) free(m->slots[i].rules.items);
  free(m->slots);
  m->slots = NULL;
  m->cap = m->count = 0;
}

static rule_bucket *rule_map_find_or_add(rule_map *m, uint32_t sp, uint32_t hsym, uint32_t a0sym, bool create) {
  if (create && (m->count + 1u) * 2u >= m->cap) {
    size_t ncap = m->cap ? m->cap * 2u : 2048u;
    rule_bucket *ns = (rule_bucket *)calloc(ncap, sizeof *ns);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < m->cap; i++) {
      if (!m->slots[i].used) continue;
      size_t idx = (size_t)(mix3(m->slots[i].space, m->slots[i].head_sym, m->slots[i].arg0_sym) & mask);
      while (ns[idx].used) idx = (idx + 1u) & mask;
      ns[idx] = m->slots[i];
    }
    free(m->slots);
    m->slots = ns;
    m->cap = ncap;
  }
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(mix3(sp, hsym, a0sym) & mask);
  for (;;) {
    rule_bucket *b = &m->slots[idx];
    if (!b->used) {
      if (!create) return NULL;
      b->used = true;
      b->space = sp;
      b->head_sym = hsym;
      b->arg0_sym = a0sym;
      m->count++;
      return b;
    }
    if (b->space == sp && b->head_sym == hsym && b->arg0_sym == a0sym) return b;
    idx = (idx + 1u) & mask;
  }
}

/* -------------------------------------------------------------------------
 * Occurrence store index:
 *   - occ_slot per live occurrence id (hash map id -> slot index)
 *   - per-space live list (for SP_WORK scan and bare-var take/read legs)
 *   - occ_map keyed by (space, head_sym, arg0_term) and (space, head_sym, 0)
 * ------------------------------------------------------------------------- */
typedef struct {
  tr_occ   id;
  tr_term  label;
  uint32_t space;
  uint32_t head_sym;
  tr_term  arg0;
  bool     has_head;
  bool     has_arg0;
  size_t   sp_pos; /* index inside space_occs[space] */
} occ_info;

typedef struct {
  occ_info *items;
  size_t    n, cap;
} occ_vec;

typedef struct {
  bool     used;
  bool     tomb;
  uint32_t space;
  uint32_t head_sym;
  tr_term  arg0; /* TR_NONE (0) for head-only bucket */
  u32_vec  occ_slots; /* indices into w->occs[] (actually occ_slot idx) */
} occ_bucket;

typedef struct {
  occ_bucket *slots;
  size_t      cap;
  size_t      count;
  size_t      tombs;
} occ_map;

typedef struct {
  bool    used;
  bool    tomb;
  tr_occ  id;
  uint32_t slot_idx;
} id_entry;

typedef struct {
  id_entry *slots;
  size_t    cap;
  size_t    count;
  size_t    tombs;
} id_map;

static void id_map_init(id_map *m, size_t cap) {
  m->cap = cap;
  m->count = m->tombs = 0;
  m->slots = (id_entry *)calloc(cap, sizeof *m->slots);
}

static void id_map_free(id_map *m) {
  free(m->slots);
  m->slots = NULL;
  m->cap = m->count = m->tombs = 0;
}

static void id_map_rehash(id_map *m, size_t ncap) {
  id_entry *ns = (id_entry *)calloc(ncap, sizeof *ns);
  size_t mask = ncap - 1u;
  for (size_t i = 0; i < m->cap; i++) {
    if (!m->slots[i].used || m->slots[i].tomb) continue;
    size_t idx = (size_t)(hash_u64(m->slots[i].id) & mask);
    while (ns[idx].used) idx = (idx + 1u) & mask;
    ns[idx] = m->slots[i];
  }
  free(m->slots);
  m->slots = ns;
  m->cap = ncap;
  m->tombs = 0;
}

static bool id_map_get(const id_map *m, tr_occ id, uint32_t *out) {
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(hash_u64(id) & mask);
  for (;;) {
    const id_entry *e = &m->slots[idx];
    if (!e->used) return false;
    if (!e->tomb && e->id == id) { *out = e->slot_idx; return true; }
    idx = (idx + 1u) & mask;
  }
}

static void id_map_put(id_map *m, tr_occ id, uint32_t slot_idx) {
  if ((m->count + m->tombs + 1u) * 2u >= m->cap) {
    size_t ncap = (m->count * 4u >= m->cap) ? m->cap * 2u : m->cap;
    id_map_rehash(m, ncap);
  }
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(hash_u64(id) & mask);
  size_t first_tomb = SIZE_MAX;
  for (;;) {
    id_entry *e = &m->slots[idx];
    if (!e->used) {
      if (first_tomb != SIZE_MAX) { e = &m->slots[first_tomb]; m->tombs--; }
      e->used = true;
      e->tomb = false;
      e->id = id;
      e->slot_idx = slot_idx;
      m->count++;
      return;
    }
    if (e->tomb) {
      if (first_tomb == SIZE_MAX) first_tomb = idx;
    } else if (e->id == id) {
      e->slot_idx = slot_idx;
      return;
    }
    idx = (idx + 1u) & mask;
  }
}

static bool id_map_del(id_map *m, tr_occ id, uint32_t *out) {
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(hash_u64(id) & mask);
  for (;;) {
    id_entry *e = &m->slots[idx];
    if (!e->used) return false;
    if (!e->tomb && e->id == id) {
      *out = e->slot_idx;
      e->tomb = true;
      m->count--;
      m->tombs++;
      return true;
    }
    idx = (idx + 1u) & mask;
  }
}

static void occ_map_init(occ_map *m, size_t cap) {
  m->cap = cap;
  m->count = m->tombs = 0;
  m->slots = (occ_bucket *)calloc(cap, sizeof *m->slots);
}

static void occ_map_free(occ_map *m) {
  if (!m->slots) return;
  for (size_t i = 0; i < m->cap; i++) free(m->slots[i].occ_slots.items);
  free(m->slots);
  m->slots = NULL;
  m->cap = m->count = m->tombs = 0;
}

static void occ_map_rehash(occ_map *m, size_t ncap) {
  occ_bucket *ns = (occ_bucket *)calloc(ncap, sizeof *ns);
  size_t mask = ncap - 1u;
  for (size_t i = 0; i < m->cap; i++) {
    if (!m->slots[i].used || m->slots[i].tomb) {
      free(m->slots[i].occ_slots.items);
      continue;
    }
    if (m->slots[i].occ_slots.n == 0) {
      free(m->slots[i].occ_slots.items);
      m->count--;
      continue;
    }
    size_t idx = (size_t)(mix3(m->slots[i].space, m->slots[i].head_sym, m->slots[i].arg0) & mask);
    while (ns[idx].used) idx = (idx + 1u) & mask;
    ns[idx] = m->slots[i];
  }
  free(m->slots);
  m->slots = ns;
  m->cap = ncap;
  m->tombs = 0;
}

static occ_bucket *occ_map_find(const occ_map *m, uint32_t sp, uint32_t hsym, tr_term arg0) {
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(mix3(sp, hsym, arg0) & mask);
  for (;;) {
    occ_bucket *b = &m->slots[idx];
    if (!b->used) return NULL;
    if (!b->tomb && b->space == sp && b->head_sym == hsym && b->arg0 == arg0) return b;
    idx = (idx + 1u) & mask;
  }
}

static void occ_map_add(occ_map *m, uint32_t sp, uint32_t hsym, tr_term arg0, uint32_t occ_slot) {
  if ((m->count + m->tombs + 1u) * 2u >= m->cap) {
    size_t ncap = (m->count * 4u >= m->cap) ? m->cap * 2u : m->cap;
    occ_map_rehash(m, ncap);
  }
  size_t mask = m->cap - 1u;
  size_t idx = (size_t)(mix3(sp, hsym, arg0) & mask);
  size_t first_tomb = SIZE_MAX;
  for (;;) {
    occ_bucket *b = &m->slots[idx];
    if (!b->used) {
      if (first_tomb != SIZE_MAX) { b = &m->slots[first_tomb]; m->tombs--; }
      b->used = true;
      b->tomb = false;
      b->space = sp;
      b->head_sym = hsym;
      b->arg0 = arg0;
      u32_vec_push(&b->occ_slots, occ_slot);
      m->count++;
      return;
    }
    if (b->tomb) {
      if (first_tomb == SIZE_MAX) first_tomb = idx;
    } else if (b->space == sp && b->head_sym == hsym && b->arg0 == arg0) {
      u32_vec_push(&b->occ_slots, occ_slot);
      return;
    }
    idx = (idx + 1u) & mask;
  }
}

static void occ_map_del(occ_map *m, uint32_t sp, uint32_t hsym, tr_term arg0, uint32_t occ_slot) {
  occ_bucket *b = occ_map_find(m, sp, hsym, arg0);
  if (!b) return;
  for (size_t i = 0; i < b->occ_slots.n; i++) {
    if (b->occ_slots.items[i] == occ_slot) {
      b->occ_slots.items[i] = b->occ_slots.items[--b->occ_slots.n];
      break;
    }
  }
}

/* Precomputed metadata for TR_G_NONE fast rejection (sound under-approx:
 * only returns true when a matching occurrence is GUARANTEED present). */
typedef struct {
  bool     simple_arg0_none; /* guard is TR_G_NONE(sp, (h key _ ... _)) with all non-arg0 locals unique */
  uint32_t space;
  uint32_t head_sym;
  tr_term  arg0_pat;
} none_hint;

typedef struct {
  none_hint *guards;
  size_t     nguards;
} rule_guard_hints;

struct tcalc_wam {
  tr_state         *st;
  const tc_program *prog;
  rule_map          rmap;
  u32_vec           zero_take_rules;
  bool              has_rules_in_space[WAM_MAX_SPACES];
  rule_guard_hints *ghints;

  /* Live occurrence slab with free list */
  occ_info *slots;
  bool     *alive;
  size_t    nslots, cap_slots;
  u32_vec   free_slots;
  id_map    id_to_slot;
  occ_map   omap;
  u32_vec   space_occs[WAM_MAX_SPACES];

  uint64_t  last_rev;
  tcalc_wam_stats stats;

  /* Optional firing observer (NULL by default) */
  tcalc_fire_obs_fn obs;
  void             *obs_ud;
  const uint8_t    *obs_watch;
};

/* Count occurrences of each TR_LOCAL index in a term. */
static void count_locals_rec(const tr_ctx *ctx, tr_term t, uint16_t *cnt) {
  if (t == TR_NONE) return;
  switch (tr_term_kind(ctx, t)) {
  case TR_LOCAL: {
    uint32_t ix = tr_term_index(ctx, t);
    if (ix < WAM_MAX_LOCALS) cnt[ix]++;
    break;
  }
  case TR_LAM:
    count_locals_rec(ctx, tr_term_arg(ctx, t, 0), cnt);
    break;
  case TR_APP: {
    uint32_t na = tr_term_arity(ctx, t);
    for (uint32_t i = 0; i < na; i++) count_locals_rec(ctx, tr_term_arg(ctx, t, i), cnt);
    break;
  }
  default: break;
  }
}

static void init_rule_guard_hints(tcalc_wam *w) {
  const tr_ctx *ctx = tr_state_ctx(w->st);
  size_t nr = w->prog->nrules;
  w->ghints = nr ? (rule_guard_hints *)calloc(nr, sizeof *w->ghints) : NULL;
  for (size_t ri = 0; ri < nr; ri++) {
    const tc_rule *r = &w->prog->rules[ri];
    if (r->nguards == 0) continue;
    uint16_t cnt[WAM_MAX_LOCALS];
    memset(cnt, 0, sizeof cnt);
    for (size_t j = 0; j < r->ntakes; j++) count_locals_rec(ctx, r->takes[j].pattern, cnt);
    for (size_t j = 0; j < r->nreads; j++) count_locals_rec(ctx, r->reads[j].pattern, cnt);
    for (size_t j = 0; j < r->nmakes; j++) count_locals_rec(ctx, r->makes[j].label, cnt);
    for (size_t j = 0; j < r->ntells; j++) {
      count_locals_rec(ctx, r->tells[j].left, cnt);
      count_locals_rec(ctx, r->tells[j].right, cnt);
    }
    for (size_t j = 0; j < r->napart; j++) {
      count_locals_rec(ctx, r->apart[j].left, cnt);
      count_locals_rec(ctx, r->apart[j].right, cnt);
    }
    for (size_t j = 0; j < r->nguards; j++) {
      count_locals_rec(ctx, r->guards[j].a, cnt);
      count_locals_rec(ctx, r->guards[j].b, cnt);
    }

    w->ghints[ri].nguards = r->nguards;
    w->ghints[ri].guards = (none_hint *)calloc(r->nguards, sizeof(none_hint));
    for (size_t gi = 0; gi < r->nguards; gi++) {
      const tr_guard *g = &r->guards[gi];
      if (g->kind != TR_G_NONE) continue;
      uint32_t gsp = r->guard_exts ? r->guard_exts[gi].space : TR_SPACE_DEFAULT;
      if (gsp >= WAM_MAX_SPACES) continue;
      if (tr_term_kind(ctx, g->a) != TR_APP) continue;
      uint32_t na = tr_term_arity(ctx, g->a);
      if (na < 1u) continue;
      bool all_rest_wild = true;
      for (uint32_t a = 1u; a < na; a++) {
        tr_term arg = tr_term_arg(ctx, g->a, a);
        if (tr_term_kind(ctx, arg) != TR_LOCAL) { all_rest_wild = false; break; }
        uint32_t ix = tr_term_index(ctx, arg);
        if (ix >= WAM_MAX_LOCALS || cnt[ix] != 1u) { all_rest_wild = false; break; }
      }
      if (all_rest_wild) {
        w->ghints[ri].guards[gi].simple_arg0_none = true;
        w->ghints[ri].guards[gi].space = gsp;
        w->ghints[ri].guards[gi].head_sym = tr_term_symbol(ctx, g->a);
        w->ghints[ri].guards[gi].arg0_pat = tr_term_arg(ctx, g->a, 0);
      }
    }
  }
}

static void wam_index_add_occ(tcalc_wam *w, tr_occ id) {
  uint32_t existing = 0;
  if (id_map_get(&w->id_to_slot, id, &existing)) return;
  tr_term lbl = TR_NONE;
  if (!tr_present(w->st, id, &lbl)) return;
  uint32_t sp = 0;
  if (!tr_occ_space(w->st, id, &sp) || sp >= WAM_MAX_SPACES) return;

  uint32_t sidx;
  if (w->free_slots.n > 0) {
    sidx = w->free_slots.items[--w->free_slots.n];
  } else {
    if (w->nslots >= w->cap_slots) {
      size_t ncap = w->cap_slots ? w->cap_slots * 2u : 1024u;
      w->slots = (occ_info *)realloc(w->slots, ncap * sizeof *w->slots);
      w->alive = (bool *)realloc(w->alive, ncap * sizeof *w->alive);
      memset(w->alive + w->cap_slots, 0, (ncap - w->cap_slots) * sizeof *w->alive);
      w->cap_slots = ncap;
    }
    sidx = (uint32_t)w->nslots++;
  }

  const tr_ctx *ctx = tr_state_ctx(w->st);
  occ_info *o = &w->slots[sidx];
  o->id = id;
  o->label = lbl;
  o->space = sp;
  o->has_head = (tr_term_kind(ctx, lbl) == TR_APP);
  o->head_sym = o->has_head ? tr_term_symbol(ctx, lbl) : 0u;
  o->has_arg0 = (o->has_head && tr_term_arity(ctx, lbl) >= 1u);
  o->arg0 = o->has_arg0 ? tr_term_arg(ctx, lbl, 0) : TR_NONE;
  o->sp_pos = w->space_occs[sp].n;
  u32_vec_push(&w->space_occs[sp], sidx);
  w->alive[sidx] = true;

  id_map_put(&w->id_to_slot, id, sidx);
  if (o->has_head) {
    occ_map_add(&w->omap, sp, o->head_sym, TR_NONE, sidx);
    if (o->has_arg0) occ_map_add(&w->omap, sp, o->head_sym, o->arg0, sidx);
  }
}

static void wam_index_del_occ(tcalc_wam *w, tr_occ id) {
  uint32_t sidx = 0;
  if (!id_map_del(&w->id_to_slot, id, &sidx)) return;
  if (!w->alive[sidx]) return;
  occ_info *o = &w->slots[sidx];
  w->alive[sidx] = false;

  /* Remove from space_occs[sp] in O(1) swap-pop */
  u32_vec *sv = &w->space_occs[o->space];
  size_t pos = o->sp_pos;
  uint32_t last_sidx = sv->items[--sv->n];
  if (pos < sv->n) {
    sv->items[pos] = last_sidx;
    w->slots[last_sidx].sp_pos = pos;
  }

  if (o->has_head) {
    occ_map_del(&w->omap, o->space, o->head_sym, TR_NONE, sidx);
    if (o->has_arg0) occ_map_del(&w->omap, o->space, o->head_sym, o->arg0, sidx);
  }
  u32_vec_push(&w->free_slots, sidx);
}

void tcalc_wam_sync(tcalc_wam *w) {
  w->nslots = 0;
  w->free_slots.n = 0;
  for (uint32_t sp = 0; sp < WAM_MAX_SPACES; sp++) w->space_occs[sp].n = 0;
  id_map_free(&w->id_to_slot);
  id_map_init(&w->id_to_slot, 2048u);
  occ_map_free(&w->omap);
  occ_map_init(&w->omap, 4096u);

  tr_term lbl = TR_NONE;
  for (tr_occ id = tr_next_present(w->st, 0, &lbl); id; id = tr_next_present(w->st, id, &lbl))
    wam_index_add_occ(w, id);
  w->last_rev = tr_state_revision(w->st);
}

void tcalc_wam_notify_add(tcalc_wam *w, tr_occ id) {
  wam_index_add_occ(w, id);
  w->last_rev = tr_state_revision(w->st);
}

void tcalc_wam_notify_remove(tcalc_wam *w, tr_occ id) {
  wam_index_del_occ(w, id);
  w->last_rev = tr_state_revision(w->st);
}

tcalc_wam *tcalc_wam_new(tr_state *st, const tc_program *prog) {
  tcalc_wam *w = (tcalc_wam *)calloc(1, sizeof *w);
  w->st = st;
  w->prog = prog;
  rule_map_init(&w->rmap, 4096u);
  id_map_init(&w->id_to_slot, 2048u);
  occ_map_init(&w->omap, 4096u);

  const tr_ctx *ctx = tr_state_ctx(st);
  for (size_t ri = 0; ri < prog->nrules; ri++) {
    const tc_rule *r = &prog->rules[ri];
    if (r->ntakes == 0) {
      u32_vec_push(&w->zero_take_rules, (uint32_t)ri);
      continue;
    }
    uint32_t sp = r->takes[0].space;
    if (sp < WAM_MAX_SPACES) w->has_rules_in_space[sp] = true;
    tr_term pat = r->takes[0].pattern;
    uint32_t hsym = WAM_WILD_SYM;
    uint32_t a0sym = WAM_WILD_SYM;
    if (tr_term_kind(ctx, pat) == TR_APP) {
      hsym = tr_term_symbol(ctx, pat);
      if (tr_term_arity(ctx, pat) >= 1u) {
        tr_term a0 = tr_term_arg(ctx, pat, 0);
        if (tr_term_kind(ctx, a0) == TR_APP) a0sym = tr_term_symbol(ctx, a0);
      }
    }
    rule_bucket *b = rule_map_find_or_add(&w->rmap, sp, hsym, a0sym, true);
    u32_vec_push(&b->rules, (uint32_t)ri);
  }
  init_rule_guard_hints(w);
  tcalc_wam_sync(w);
  return w;
}

void tcalc_wam_free(tcalc_wam *w) {
  if (!w) return;
  rule_map_free(&w->rmap);
  free(w->zero_take_rules.items);
  if (w->ghints) {
    for (size_t i = 0; i < w->prog->nrules; i++) free(w->ghints[i].guards);
    free(w->ghints);
  }
  free(w->slots);
  free(w->alive);
  free(w->free_slots.items);
  id_map_free(&w->id_to_slot);
  occ_map_free(&w->omap);
  for (uint32_t sp = 0; sp < WAM_MAX_SPACES; sp++) free(w->space_occs[sp].items);
  free(w);
}

/* -------------------------------------------------------------------------
 * Fast syntactic pre-match (ground candidate filter ONLY; tr_fire_ext is the
 * sole authority for soundness, guards, Miller unification, and commit!).
 * ------------------------------------------------------------------------- */
static bool fast_match(const tr_ctx *ctx, tr_term pat, tr_term lbl, tr_term *env) {
  tr_kind pk = tr_term_kind(ctx, pat);
  if (pk == TR_LOCAL) {
    uint32_t ix = tr_term_index(ctx, pat);
    if (ix >= WAM_MAX_LOCALS) return true;
    if (env[ix] == TR_NONE) { env[ix] = lbl; return true; }
    return env[ix] == lbl;
  }
  tr_kind lk = tr_term_kind(ctx, lbl);
  if (lk == TR_VAR) return true; /* conservative on open labels */
  if (pk != lk) return false;
  if (pk == TR_APP) {
    if (tr_term_symbol(ctx, pat) != tr_term_symbol(ctx, lbl)) return false;
    uint32_t na = tr_term_arity(ctx, pat);
    if (na != tr_term_arity(ctx, lbl)) return false;
    for (uint32_t i = 0; i < na; i++)
      if (!fast_match(ctx, tr_term_arg(ctx, pat, i), tr_term_arg(ctx, lbl, i), env))
        return false;
    return true;
  }
  if (pk == TR_LAM)
    return fast_match(ctx, tr_term_arg(ctx, pat, 0), tr_term_arg(ctx, lbl, 0), env);
  return pat == lbl;
}

/* Resolve a pattern term to a ground term if all its locals are bound; else TR_NONE. */
static tr_term fast_ground_inst(const tr_ctx *ctx, tr_term pat, const tr_term *env) {
  tr_kind pk = tr_term_kind(ctx, pat);
  if (pk == TR_LOCAL) {
    uint32_t ix = tr_term_index(ctx, pat);
    return (ix < WAM_MAX_LOCALS) ? env[ix] : TR_NONE;
  }
  if (pk == TR_APP) {
    uint32_t na = tr_term_arity(ctx, pat);
    if (na == 0u) return pat;
    /* Only resolve already-ground terms or 0-arg constants without allocating */
    return TR_NONE;
  }
  if (pk == TR_CODE || pk == TR_STRING || pk == TR_NAME) return pat;
  return TR_NONE;
}

/* Soundness-preserving quick pre-check: returns false ONLY if a guard is
 * provably violated on the current ground local binding! */
static bool fast_guards_plausible(const tcalc_wam *w, size_t ri, const tr_term *env) {
  const tc_rule *r = &w->prog->rules[ri];
  if (r->nguards == 0) return true;
  const tr_ctx *ctx = tr_state_ctx(w->st);
  const rule_guard_hints *gh = &w->ghints[ri];
  for (size_t gi = 0; gi < r->nguards; gi++) {
    const tr_guard *g = &r->guards[gi];
    if (g->kind == TR_G_DIFFERENT) {
      tr_term ga = fast_ground_inst(ctx, g->a, env);
      tr_term gb = fast_ground_inst(ctx, g->b, env);
      if (ga != TR_NONE && gb != TR_NONE && ga == gb) return false;
      /* Also catch (cDifferent vX (ctor _ ... _)) when head sym matches and all args are fresh */
      if (ga != TR_NONE && tr_term_kind(ctx, ga) == TR_APP && tr_term_kind(ctx, g->b) == TR_APP &&
          tr_term_symbol(ctx, ga) == tr_term_symbol(ctx, g->b) &&
          tr_term_arity(ctx, ga) == tr_term_arity(ctx, g->b)) {
        tr_term env_copy[WAM_MAX_LOCALS];
        memcpy(env_copy, env, sizeof env_copy);
        if (fast_match(ctx, g->b, ga, env_copy)) return false;
      }
    } else if (g->kind == TR_G_NONE && gh && gh->guards[gi].simple_arg0_none) {
      const none_hint *nh = &gh->guards[gi];
      tr_term key = fast_ground_inst(ctx, nh->arg0_pat, env);
      if (key != TR_NONE) {
        occ_bucket *ob = occ_map_find(&w->omap, nh->space, nh->head_sym, key);
        if (ob && ob->occ_slots.n > 0) return false;
      }
    }
  }
  return true;
}

static bool occ_used_before(const tr_occ *chosen, size_t n, tr_occ id) {
  for (size_t i = 0; i < n; i++) if (chosen[i] == id) return true;
  return false;
}

static bool try_commit_rule(tcalc_wam *w, size_t ri, const tr_occ *chosen_occs, bool *declined_out) {
  const tc_rule *r = &w->prog->rules[ri];
  tr_use takes[WAM_MAX_LEGS];
  tr_use reads[WAM_MAX_LEGS];
  tr_make makes[WAM_MAX_MAKES];
  uint32_t make_spaces[WAM_MAX_MAKES];
  tr_occ made_ids[WAM_MAX_MAKES];

  if (r->ntakes > WAM_MAX_LEGS || r->nreads > WAM_MAX_LEGS || r->nmakes > WAM_MAX_MAKES)
    return false;

  for (size_t i = 0; i < r->ntakes; i++) {
    takes[i].pattern = r->takes[i].pattern;
    takes[i].occ = chosen_occs[i];
  }
  for (size_t i = 0; i < r->nreads; i++) {
    reads[i].pattern = r->reads[i].pattern;
    reads[i].occ = chosen_occs[r->ntakes + i];
  }
  for (size_t i = 0; i < r->nmakes; i++) {
    makes[i].label = r->makes[i].label;
    makes[i].id = 0;
    makes[i].schema_locals = r->makes[i].schema_locals;
    make_spaces[i] = r->makes[i].space;
  }

  tr_firing f = {0};
  f.locals = r->locals;
  f.fresh = r->fresh;
  f.takes = takes;     f.ntakes = r->ntakes;
  f.reads = reads;     f.nreads = r->nreads;
  f.makes = makes;     f.nmakes = r->nmakes;
  f.tells = r->tells;  f.ntells = r->ntells;
  f.apart = r->apart;  f.napart = r->napart;
  f.guards = r->guards; f.nguards = r->nguards;

  tr_firing_ext ext = {0};
  ext.make_spaces = make_spaces;
  ext.guards = r->guard_exts;
  ext.ask_cut = r->ask_cut;

  bool obs_fire = __builtin_expect(w->obs != NULL, 0) &&
                  (!w->obs_watch || w->obs_watch[ri]);
  tr_term obs_takes[WAM_MAX_LEGS];
  tr_term obs_reads[WAM_MAX_LEGS];
  tr_term obs_makes[WAM_MAX_MAKES];
  if (__builtin_expect(obs_fire, 0)) {
    for (size_t i = 0; i < r->ntakes; i++) {
      obs_takes[i] = TR_NONE;
      tr_present(w->st, takes[i].occ, &obs_takes[i]);
    }
    for (size_t i = 0; i < r->nreads; i++) {
      obs_reads[i] = TR_NONE;
      tr_present(w->st, reads[i].occ, &obs_reads[i]);
    }
  }

  tr_result res = {0};
  res.made = made_ids;

  tr_verdict v = tr_fire_ext(w->st, &f, &ext, &res);
  if (res.decision_route == TR_DECISION_VERICORE_DECLINED) {
    w->stats.vericore_declined++;
    *declined_out = true;
    return false;
  }
  if (v != TR_ADMITTED) return false;

  w->stats.steps++;
  if (res.decision_route == TR_DECISION_VERICORE || res.decision_route == TR_DECISION_X86)
    w->stats.vericore_admitted++;
  else if (res.decision_route == TR_DECISION_CHECKED)
    w->stats.checked_admitted++;
  else
    w->stats.host_admitted++;

  for (size_t i = 0; i < r->ntakes; i++) wam_index_del_occ(w, takes[i].occ);
  for (size_t i = 0; i < r->nmakes; i++) wam_index_add_occ(w, made_ids[i]);
  w->last_rev = tr_state_revision(w->st);

  if (__builtin_expect(obs_fire, 0)) {
    for (size_t i = 0; i < r->nmakes; i++) {
      obs_makes[i] = TR_NONE;
      tr_present(w->st, made_ids[i], &obs_makes[i]);
    }
    w->obs(w->obs_ud, ri, obs_takes, r->ntakes, obs_reads, r->nreads, obs_makes, make_spaces, r->nmakes);
  }
  return true;
}

static bool search_legs(tcalc_wam *w, size_t ri, size_t leg, tr_occ *chosen,
                        const tr_term *env, bool *declined_out) {
  const tc_rule *r = &w->prog->rules[ri];
  size_t total_legs = r->ntakes + r->nreads;
  if (leg == total_legs) {
    if (!fast_guards_plausible(w, ri, env)) return false;
    return try_commit_rule(w, ri, chosen, declined_out);
  }

  const tc_pat lp = (leg < r->ntakes) ? r->takes[leg] : r->reads[leg - r->ntakes];
  uint32_t sp = lp.space;
  if (sp >= WAM_MAX_SPACES) return false;
  const tr_ctx *ctx = tr_state_ctx(w->st);

  const u32_vec *cands = NULL;
  if (tr_term_kind(ctx, lp.pattern) == TR_APP) {
    uint32_t hsym = tr_term_symbol(ctx, lp.pattern);
    tr_term key = TR_NONE;
    if (tr_term_arity(ctx, lp.pattern) >= 1u)
      key = fast_ground_inst(ctx, tr_term_arg(ctx, lp.pattern, 0), env);
    occ_bucket *ob = occ_map_find(&w->omap, sp, hsym, key);
    if (!ob || ob->occ_slots.n == 0) return false;
    cands = &ob->occ_slots;
  } else {
    cands = &w->space_occs[sp];
    if (cands->n == 0) return false;
  }

  for (size_t i = 0; i < cands->n; i++) {
    uint32_t sidx = cands->items[i];
    if (!w->alive[sidx]) continue;
    const occ_info *o = &w->slots[sidx];
    size_t distinct_limit = (leg < r->ntakes) ? leg : r->ntakes;
    if (occ_used_before(chosen, distinct_limit, o->id)) continue;
    tr_term next_env[WAM_MAX_LOCALS];
    memcpy(next_env, env, sizeof next_env);
    if (!fast_match(ctx, lp.pattern, o->label, next_env)) continue;
    chosen[leg] = o->id;
    if (search_legs(w, ri, leg + 1u, chosen, next_env, declined_out)) return true;
    if (*declined_out) return false;
  }
  return false;
}

static bool try_rule_on_occ0(tcalc_wam *w, size_t ri, const occ_info *o0, bool *declined_out) {
  const tc_rule *r = &w->prog->rules[ri];
  if (r->locals > WAM_MAX_LOCALS) return false;
  const tr_ctx *ctx = tr_state_ctx(w->st);
  tr_term env[WAM_MAX_LOCALS];
  memset(env, 0, r->locals * sizeof *env);
  if (!fast_match(ctx, r->takes[0].pattern, o0->label, env)) return false;
  tr_occ chosen[WAM_MAX_LEGS];
  chosen[0] = o0->id;
  return search_legs(w, ri, 1u, chosen, env, declined_out);
}

static bool try_bucket(tcalc_wam *w, uint32_t sp, uint32_t hsym, uint32_t a0sym,
                       const occ_info *o0, bool *declined_out) {
  rule_bucket *b = rule_map_find_or_add(&w->rmap, sp, hsym, a0sym, false);
  if (!b) return false;
  for (size_t i = 0; i < b->rules.n; i++) {
    if (try_rule_on_occ0(w, b->rules.items[i], o0, declined_out)) return true;
    if (*declined_out) return false;
  }
  return false;
}

static bool wam_step_one(tcalc_wam *w, bool *declined_out) {
  const tr_ctx *ctx = tr_state_ctx(w->st);
  /* Scan spaces that have indexed rules, starting with SP_WORK (space 0) */
  for (uint32_t sp = 0; sp < WAM_MAX_SPACES; sp++) {
    if (!w->has_rules_in_space[sp]) continue;
    const u32_vec *sv = &w->space_occs[sp];
    for (size_t i = 0; i < sv->n; i++) {
      uint32_t sidx = sv->items[i];
      if (!w->alive[sidx]) continue;
      occ_info o0 = w->slots[sidx]; /* copy by value before mutation */
      if (o0.has_head) {
        if (o0.has_arg0 && tr_term_kind(ctx, o0.arg0) == TR_APP) {
          uint32_t a0sym = tr_term_symbol(ctx, o0.arg0);
          if (try_bucket(w, sp, o0.head_sym, a0sym, &o0, declined_out)) return true;
          if (*declined_out) return false;
        }
        if (try_bucket(w, sp, o0.head_sym, WAM_WILD_SYM, &o0, declined_out)) return true;
        if (*declined_out) return false;
      }
      if (try_bucket(w, sp, WAM_WILD_SYM, WAM_WILD_SYM, &o0, declined_out)) return true;
      if (*declined_out) return false;
    }
  }
  for (size_t i = 0; i < w->zero_take_rules.n; i++) {
    tr_term env[WAM_MAX_LOCALS];
    memset(env, 0, sizeof env);
    tr_occ chosen[WAM_MAX_LEGS];
    if (search_legs(w, w->zero_take_rules.items[i], 0u, chosen, env, declined_out)) return true;
    if (*declined_out) return false;
  }
  return false;
}

size_t tcalc_wam_run(tcalc_wam *w, size_t max_steps) {
  if (tr_state_revision(w->st) != w->last_rev) tcalc_wam_sync(w);
  size_t done = 0;
  bool declined = false;
  while (done < max_steps) {
    if (!wam_step_one(w, &declined)) break;
    done++;
  }
  return done;
}

void tcalc_wam_get_stats(const tcalc_wam *w, tcalc_wam_stats *out) {
  if (out) *out = w->stats;
}

void tcalc_wam_set_observer(tcalc_wam *w, tcalc_fire_obs_fn fn, void *ud,
                            const uint8_t *watch_rules) {
  if (!w) return;
  w->obs = fn;
  w->obs_ud = ud;
  w->obs_watch = watch_rules;
}
