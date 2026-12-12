/* tcalc_engine.c: Complete multi-step Transform Calculus engine over tcalc_ref.
 * C11, zero external dependencies. Works identically across TR_BACKEND_C,
 * TR_BACKEND_X86, and TR_BACKEND_CHECKED.
 */
#include "tcalc_engine.h"
#include "tcalc_ref_internal.h"

#include <ctype.h>
#include <stdlib.h>
#include <string.h>

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) {
    fputs("tcalc_engine: out of memory\n", stderr);
    abort();
  }
  return q;
}

#define EGROW(arr, len, cap)                                  \
  do {                                                        \
    if ((len) >= (cap)) {                                     \
      (cap) = (cap) ? 2 * (cap) : 16;                         \
      (arr) = xrealloc((arr), (size_t)(cap) * sizeof *(arr)); \
    }                                                         \
  } while (0)

#define EDUP(src, n) ((n) ? memcpy(xrealloc(NULL, (size_t)(n) * sizeof *(src)), (src), (size_t)(n) * sizeof *(src)) : NULL)

/* ============================================================================================
 * S-expression parser & printer.
 * ========================================================================================== */

typedef struct {
  const char *p;
  bool bad;
  tr_ctx *c;
} sexpr_r;

static void s_skip(sexpr_r *r) {
  while (isspace((unsigned char)*r->p)) r->p++;
}

static bool s_atom_char(char ch) {
  return ch != '\0' && !isspace((unsigned char)ch) && ch != '(' && ch != ')';
}

static char *s_read_atom(sexpr_r *r, size_t *len_out) {
  s_skip(r);
  const char *start = r->p;
  while (s_atom_char(*r->p)) r->p++;
  size_t len = (size_t)(r->p - start);
  if (!len) {
    r->bad = true;
    return NULL;
  }
  char *buf = xrealloc(NULL, len + 1);
  memcpy(buf, start, len);
  buf[len] = '\0';
  if (len_out) *len_out = len;
  return buf;
}

static bool parse_u32_str(const char *s, uint32_t *out) {
  if (!*s || !isdigit((unsigned char)*s)) return false;
  char *end = NULL;
  unsigned long long v = strtoull(s, &end, 10);
  if (*end != '\0' || v > UINT32_MAX) return false;
  *out = (uint32_t)v;
  return true;
}

static bool parse_i64_str(const char *s, int64_t *out) {
  const char *p = s;
  if (*p == '-') p++;
  if (!*p || !isdigit((unsigned char)*p)) return false;
  char *end = NULL;
  long long v = strtoll(s, &end, 10);
  if (*end != '\0') return false;
  *out = (int64_t)v;
  return true;
}

static tr_term s_parse(sexpr_r *r) {
  s_skip(r);
  if (*r->p == '\0') {
    r->bad = true;
    return TR_NONE;
  }
  if (*r->p == '"') {
    r->p++;
    char *buf = NULL;
    size_t len = 0, cap = 0;
    while (*r->p && *r->p != '"') {
      char ch = *r->p++;
      if (ch == '\\' && *r->p) ch = *r->p++;
      EGROW(buf, len, cap);
      buf[len++] = ch;
    }
    if (*r->p == '"') r->p++;
    else r->bad = true;
    tr_term t = r->bad ? TR_NONE : tr_string(r->c, buf ? buf : "", len);
    free(buf);
    return t;
  }
  if (*r->p == '(') {
    r->p++;
    char *head = s_read_atom(r, NULL);
    if (!head) return TR_NONE;
    tr_term *args = NULL;
    uint32_t n = 0, cap = 0;
    for (;;) {
      s_skip(r);
      if (*r->p == ')') {
        r->p++;
        break;
      }
      if (*r->p == '\0') {
        r->bad = true;
        break;
      }
      tr_term a = s_parse(r);
      if (r->bad) break;
      EGROW(args, n, cap);
      args[n++] = a;
    }
    tr_term t = TR_NONE;
    if (!r->bad) {
      if (strcmp(head, "lam") == 0 && n == 1) t = tr_lam(r->c, args[0]);
      else t = tr_app(r->c, tr_symbol(r->c, head, n), args);
    }
    free(args);
    free(head);
    return t;
  }
  size_t len = 0;
  char *tok = s_read_atom(r, &len);
  if (!tok) return TR_NONE;
  tr_term out = TR_NONE;
  uint32_t idx = 0;
  int64_t num = 0;
  if (len >= 2 && tok[0] == '?' && parse_u32_str(tok + 1, &idx)) out = tr_var(r->c, idx);
  else if (len >= 2 && tok[0] == '$' && parse_u32_str(tok + 1, &idx)) out = tr_local(r->c, idx);
  else if (len >= 2 && tok[0] == '@' && parse_u32_str(tok + 1, &idx)) out = tr_name(r->c, idx);
  else if (len >= 2 && tok[0] == '#' && parse_u32_str(tok + 1, &idx)) out = tr_fresh(r->c, idx);
  else if (len >= 2 && tok[0] == '^' && strspn(tok + 1, "0123456789") == len - 1) {
    out = tr_read(r->c, NULL, tok);
    if (out == TR_NONE) r->bad = true;
  }
  else if (parse_i64_str(tok, &num)) out = tr_code(r->c, num);
  else out = tr_const(r->c, tok);
  free(tok);
  return out;
}

tr_term tc_parse_sexpr(tr_ctx *ctx, const char *text) {
  sexpr_r r = {text, false, ctx};
  tr_term t = s_parse(&r);
  s_skip(&r);
  return (r.bad || *r.p) ? TR_NONE : t;
}

void tc_print_sexpr(FILE *out, const tr_ctx *c, tr_term t) {
  switch (tr_term_kind(c, t)) {
  case TR_CODE: fprintf(out, "%lld", (long long)tr_term_code(c, t)); return;
  case TR_NAME: fprintf(out, "@%u", tr_term_index(c, t)); return;
  case TR_VAR: fprintf(out, "?%u", tr_term_index(c, t)); return;
  case TR_LOCAL: fprintf(out, "$%u", tr_term_index(c, t)); return;
  case TR_FRESH: fprintf(out, "#%u", tr_term_index(c, t)); return;
  case TR_BVAR: fprintf(out, "^%llu", (unsigned long long)tr_bvar_index(c, t)); return;
  case TR_STRING: {
    size_t len = 0;
    const char *s = tr_term_string(c, t, &len);
    fputc('"', out);
    for (size_t i = 0; i < len; i++) {
      if (s[i] == '"' || s[i] == '\\') fputc('\\', out);
      fputc(s[i], out);
    }
    fputc('"', out);
    return;
  }
  case TR_LAM:
    fputs("(lam ", out);
    tc_print_sexpr(out, c, tr_term_arg(c, t, 0));
    fputc(')', out);
    return;
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
    if (n == 0) {
      fputs(nm, out);
      return;
    }
    fprintf(out, "(%s", nm);
    for (uint32_t i = 0; i < n; i++) {
      fputc(' ', out);
      tc_print_sexpr(out, c, tr_term_arg(c, t, i));
    }
    fputc(')', out);
    return;
  }
  }
}

/* ============================================================================================
 * Multi-argument occurrence index, planned sideways-binding WAM trail-only matching,
 * all 7 step disciplines, and incremental occurrence-driven sessions.
 * ========================================================================================== */

#define TC_IDX_MAX_ARGS 4u
#define TC_IDX_MAX_MEM  (2u + TC_IDX_MAX_ARGS)
#define TC_BID_NONE     UINT32_MAX

enum {
  TC_TAG_SPACE_ALL = 1u,
  TC_TAG_OPEN_TOP  = 2u,
  TC_TAG_HEAD      = 3u,
  TC_TAG_ARG_EXACT = 4u,
  TC_TAG_ARG_OPEN  = 5u
};

typedef struct {
  uint64_t a, b;
} tc_ikey;

typedef struct {
  tc_ikey  *keys;
  uint32_t *vals;
  size_t    n, cap;
} tc_imap;

typedef struct {
  uint64_t *keys;
  uint32_t *vals;
  size_t    n, tombs, cap;
} tc_occ_map;

typedef struct {
  uint32_t *entries;
  size_t    n, cap;
} tc_bvec;

typedef struct {
  uint32_t bid;
  uint32_t pos;
} tc_bmem;

typedef struct {
  tr_occ   id;
  uint32_t space;
  tr_term  label;
  uint32_t schema_locals;
  bool     alive;
  uint32_t next_free;
  uint8_t  nmem;
  tc_bmem  mem[TC_IDX_MAX_MEM];
} tc_occ_entry;

typedef struct {
  const tr_ctx *ctx;
  tc_imap       bmap;
  tc_bvec      *pool;
  size_t        npool, cappool;
  tc_occ_entry *entries;
  size_t        nentries, capentries;
  uint32_t      free_head;
  tc_occ_map    occ_map;
  uint32_t     *spaces;
  size_t        nspaces, capspaces;
} tc_index;

static uint64_t tc_hash128(uint64_t a, uint64_t b) {
  uint64_t h = a ^ (b * 0x9e3779b97f4a7c15ULL);
  h ^= h >> 30;
  h *= 0xbf58476d1ce4e5b9ULL;
  h ^= h >> 27;
  h *= 0x94d049bb133111ebULL;
  return h ^ (h >> 31);
}

static uint64_t tc_hash64(uint64_t x) {
  x ^= x >> 30;
  x *= 0xbf58476d1ce4e5b9ULL;
  x ^= x >> 27;
  x *= 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}

static void imap_free(tc_imap *m) {
  free(m->keys);
  free(m->vals);
  memset(m, 0, sizeof *m);
}

static void imap_rehash(tc_imap *m, size_t ncap) {
  tc_ikey *nk = xrealloc(NULL, ncap * sizeof *nk);
  uint32_t *nv = xrealloc(NULL, ncap * sizeof *nv);
  memset(nk, 0, ncap * sizeof *nk);
  size_t mask = ncap - 1;
  for (size_t i = 0; i < m->cap; i++) {
    if (m->keys[i].a == 0) continue;
    size_t j = (size_t)tc_hash128(m->keys[i].a, m->keys[i].b) & mask;
    while (nk[j].a != 0) j = (j + 1) & mask;
    nk[j] = m->keys[i];
    nv[j] = m->vals[i];
  }
  free(m->keys);
  free(m->vals);
  m->keys = nk;
  m->vals = nv;
  m->cap = ncap;
}

static uint32_t imap_find(const tc_imap *m, tc_ikey k) {
  if (!m->cap) return TC_BID_NONE;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash128(k.a, k.b) & mask;
  for (;;) {
    if (m->keys[j].a == 0) return TC_BID_NONE;
    if (m->keys[j].a == k.a && m->keys[j].b == k.b) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static uint32_t imap_put(tc_imap *m, tc_ikey k, uint32_t v) {
  if (!m->cap || (m->n + 1) * 2 >= m->cap) imap_rehash(m, m->cap ? m->cap * 2 : 64);
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash128(k.a, k.b) & mask;
  for (;;) {
    if (m->keys[j].a == 0) {
      m->keys[j] = k;
      m->vals[j] = v;
      m->n++;
      return v;
    }
    if (m->keys[j].a == k.a && m->keys[j].b == k.b) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static void occ_map_free(tc_occ_map *m) {
  free(m->keys);
  free(m->vals);
  memset(m, 0, sizeof *m);
}

static void occ_map_rehash(tc_occ_map *m, size_t ncap) {
  uint64_t *nk = xrealloc(NULL, ncap * sizeof *nk);
  uint32_t *nv = xrealloc(NULL, ncap * sizeof *nv);
  memset(nk, 0, ncap * sizeof *nk);
  size_t mask = ncap - 1;
  for (size_t i = 0; i < m->cap; i++) {
    uint64_t k = m->keys[i];
    if (k == 0 || k == UINT64_MAX) continue;
    size_t j = (size_t)tc_hash64(k) & mask;
    while (nk[j] != 0) j = (j + 1) & mask;
    nk[j] = k;
    nv[j] = m->vals[i];
  }
  free(m->keys);
  free(m->vals);
  m->keys = nk;
  m->vals = nv;
  m->cap = ncap;
  m->tombs = 0;
}

static uint32_t occ_map_find(const tc_occ_map *m, tr_occ id) {
  if (!m->cap || id == 0) return TC_BID_NONE;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) return TC_BID_NONE;
    if (k == id) return m->vals[j];
    j = (j + 1) & mask;
  }
}

static void occ_map_put(tc_occ_map *m, tr_occ id, uint32_t entry_idx) {
  if (!m->cap || (m->n + m->tombs + 1) * 2 >= m->cap) {
    size_t ncap = m->cap ? m->cap : 64;
    if (m->n * 2 >= ncap) ncap *= 2;
    occ_map_rehash(m, ncap);
  }
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  size_t first_tomb = SIZE_MAX;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) {
      size_t slot = first_tomb != SIZE_MAX ? first_tomb : j;
      if (first_tomb != SIZE_MAX) m->tombs--;
      m->keys[slot] = id;
      m->vals[slot] = entry_idx;
      m->n++;
      return;
    }
    if (k == UINT64_MAX && first_tomb == SIZE_MAX) first_tomb = j;
    else if (k == id) {
      m->vals[j] = entry_idx;
      return;
    }
    j = (j + 1) & mask;
  }
}

static void occ_map_del(tc_occ_map *m, tr_occ id) {
  if (!m->cap || id == 0) return;
  size_t mask = m->cap - 1;
  size_t j = (size_t)tc_hash64(id) & mask;
  for (;;) {
    uint64_t k = m->keys[j];
    if (k == 0) return;
    if (k == id) {
      m->keys[j] = UINT64_MAX;
      m->n--;
      m->tombs++;
      return;
    }
    j = (j + 1) & mask;
  }
}

static bool is_apply_sym(const tr_ctx *c, uint32_t sym) {
  const char *nm = tr_symbol_name(c, sym);
  return nm && nm[0] == '@' && strcmp(nm, "@apply") == 0;
}

static bool term_top_is_open(const tr_ctx *c, tr_term t) {
  if (t == TR_NONE) return true;
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_VAR || k == TR_LOCAL || k == TR_FRESH) return true;
  if (k == TR_APP && is_apply_sym(c, tr_term_symbol(c, t))) return true;
  return false;
}

static tc_ikey make_ikey(uint8_t tag, uint8_t pos, uint32_t space, uint32_t hi, uint32_t lo) {
  return (tc_ikey){
      ((uint64_t)tag << 40) | ((uint64_t)pos << 32) | (uint64_t)space,
      ((uint64_t)hi << 32) | (uint64_t)lo};
}

static tc_ikey make_head_key(const tr_ctx *c, uint32_t space, tr_term t) {
  tr_kind k = tr_term_kind(c, t);
  if (k == TR_APP) return make_ikey(TC_TAG_HEAD, 0, space, 0u, tr_term_symbol(c, t));
  if (k == TR_LAM) return make_ikey(TC_TAG_HEAD, 0, space, 1u, 0u);
  return make_ikey(TC_TAG_HEAD, 0, space, 2u, t);
}

static uint32_t idx_get_or_create_bucket(tc_index *idx, tc_ikey k) {
  uint32_t bid = imap_find(&idx->bmap, k);
  if (bid != TC_BID_NONE) return bid;
  EGROW(idx->pool, idx->npool, idx->cappool);
  bid = (uint32_t)idx->npool++;
  idx->pool[bid] = (tc_bvec){NULL, 0, 0};
  imap_put(&idx->bmap, k, bid);
  return bid;
}

static void idx_register_space(tc_index *idx, uint32_t sp) {
  for (size_t i = 0; i < idx->nspaces; i++)
    if (idx->spaces[i] == sp) return;
  EGROW(idx->spaces, idx->nspaces, idx->capspaces);
  idx->spaces[idx->nspaces++] = sp;
}

static void idx_attach(tc_index *idx, uint32_t eidx, tc_ikey k) {
  uint32_t bid = idx_get_or_create_bucket(idx, k);
  tc_bvec *bv = &idx->pool[bid];
  EGROW(bv->entries, bv->n, bv->cap);
  uint32_t pos = (uint32_t)bv->n;
  bv->entries[bv->n++] = eidx;
  tc_occ_entry *e = &idx->entries[eidx];
  e->mem[e->nmem++] = (tc_bmem){bid, pos};
}

static void tc_index_init(tc_index *idx, const tr_ctx *ctx) {
  memset(idx, 0, sizeof *idx);
  idx->ctx = ctx;
  idx->free_head = TC_BID_NONE;
}

static void tc_index_free(tc_index *idx) {
  for (size_t i = 0; i < idx->npool; i++) free(idx->pool[i].entries);
  free(idx->pool);
  free(idx->entries);
  free(idx->spaces);
  imap_free(&idx->bmap);
  occ_map_free(&idx->occ_map);
  memset(idx, 0, sizeof *idx);
}

static uint32_t tc_index_add_occurrence(tc_index *idx, tr_index_occurrence occurrence) {
  tr_occ id = occurrence.id;
  tr_term lbl = occurrence.label;
  uint32_t sp = occurrence.space;
  uint32_t sl = occurrence.schema;
  uint32_t existing = occ_map_find(&idx->occ_map, id);
  if (existing != TC_BID_NONE) return existing;
  idx_register_space(idx, sp);

  uint32_t eidx;
  if (idx->free_head != TC_BID_NONE) {
    eidx = idx->free_head;
    idx->free_head = idx->entries[eidx].next_free;
  } else {
    EGROW(idx->entries, idx->nentries, idx->capentries);
    eidx = (uint32_t)idx->nentries++;
  }
  idx->entries[eidx] = (tc_occ_entry){id, sp, lbl, sl, true, TC_BID_NONE, 0, {{0, 0}}};
  occ_map_put(&idx->occ_map, id, eidx);

  idx_attach(idx, eidx, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0));
  if (term_top_is_open(idx->ctx, lbl)) {
    idx_attach(idx, eidx, make_ikey(TC_TAG_OPEN_TOP, 0, sp, 0, 0));
  } else {
    idx_attach(idx, eidx, make_head_key(idx->ctx, sp, lbl));
    if (tr_term_kind(idx->ctx, lbl) == TR_APP) {
      uint32_t sym = tr_term_symbol(idx->ctx, lbl);
      uint32_t nargs = tr_term_arity(idx->ctx, lbl);
      uint32_t lim = nargs < TC_IDX_MAX_ARGS ? nargs : TC_IDX_MAX_ARGS;
      for (uint32_t pos = 0; pos < lim; pos++) {
        tr_term a = tr_term_arg(idx->ctx, lbl, pos);
        if (tr_term_is_rigid(idx->ctx, a))
          idx_attach(idx, eidx, make_ikey(TC_TAG_ARG_EXACT, (uint8_t)pos, sp, sym, a));
        else
          idx_attach(idx, eidx, make_ikey(TC_TAG_ARG_OPEN, (uint8_t)pos, sp, sym, 0));
      }
    }
  }
  return eidx;
}

static void tc_index_add_visited(void *env, tr_index_occurrence occurrence) {
  tc_index_add_occurrence(env, occurrence);
}

static void tc_index_remove(tc_index *idx, tr_occ id) {
  uint32_t eidx = occ_map_find(&idx->occ_map, id);
  if (eidx == TC_BID_NONE) return;
  tc_occ_entry *e = &idx->entries[eidx];
  if (!e->alive) return;
  for (uint8_t m = 0; m < e->nmem; m++) {
    uint32_t bid = e->mem[m].bid;
    uint32_t pos = e->mem[m].pos;
    tc_bvec *bv = &idx->pool[bid];
    uint32_t last = (uint32_t)(--bv->n);
    if (pos != last) {
      uint32_t moved = bv->entries[last];
      bv->entries[pos] = moved;
      tc_occ_entry *me = &idx->entries[moved];
      for (uint8_t k = 0; k < me->nmem; k++) {
        if (me->mem[k].bid == bid) {
          me->mem[k].pos = pos;
          break;
        }
      }
    }
  }
  e->alive = false;
  e->nmem = 0;
  e->next_free = idx->free_head;
  idx->free_head = eidx;
  occ_map_del(&idx->occ_map, id);
}

static void tc_index_build(tc_index *idx, const tr_state *s) {
  tc_index_init(idx, tr_state_ctx(s));
  tr_visit_index_occurrences(s, tc_index_add_visited, idx);
}

/* Instantiate a pattern node through current bound locals + state frame bindings. */
static tr_term inst_for_index(const tr_state *s, tr_term t, const tr_term *loc_bind, uint32_t nlocals,
                              int depth) {
  if (depth > 16 || t == TR_NONE) return t;
  const tr_ctx *c = tr_state_ctx(s);
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL: {
    uint32_t i = tr_term_index(c, t);
    if (i < nlocals && loc_bind[i] != TR_NONE)
      return inst_for_index(s, loc_bind[i], loc_bind, nlocals, depth + 1);
    return t;
  }
  case TR_VAR: {
    tr_term r = tr_resolve(s, t);
    return r;
  }
  default:
    return t;
  }
}

typedef struct {
  uint32_t  bids_stk[16];
  uint32_t *bids;
  size_t    nbids, capbids;
  size_t    total;
} tc_cand_plan;

static void plan_init(tc_cand_plan *pl) {
  pl->bids = pl->bids_stk;
  pl->nbids = 0;
  pl->capbids = 16;
  pl->total = 0;
}

static void plan_free(tc_cand_plan *pl) {
  if (pl->bids != pl->bids_stk) free(pl->bids);
  pl->bids = pl->bids_stk;
  pl->nbids = 0;
  pl->capbids = 16;
  pl->total = 0;
}

static void plan_move(tc_cand_plan *dst, tc_cand_plan *src) {
  plan_free(dst);
  dst->nbids = src->nbids;
  dst->capbids = src->capbids;
  dst->total = src->total;
  if (src->bids == src->bids_stk) {
    if (src->nbids) memcpy(dst->bids_stk, src->bids_stk, src->nbids * sizeof *dst->bids_stk);
    dst->bids = dst->bids_stk;
  } else {
    dst->bids = src->bids;
    src->bids = src->bids_stk;
    src->nbids = 0;
    src->capbids = 16;
  }
}

static void plan_push(const tc_index *idx, tc_cand_plan *pl, uint32_t bid) {
  if (bid == TC_BID_NONE || idx->pool[bid].n == 0) return;
  if (pl->nbids >= pl->capbids) {
    size_t ncap = pl->capbids * 2;
    uint32_t *nb = xrealloc(pl->bids == pl->bids_stk ? NULL : pl->bids, ncap * sizeof *nb);
    if (pl->bids == pl->bids_stk) memcpy(nb, pl->bids_stk, pl->nbids * sizeof *nb);
    pl->bids = nb;
    pl->capbids = ncap;
  }
  pl->bids[pl->nbids++] = bid;
  pl->total += idx->pool[bid].n;
}

static void plan_space_query(const tc_index *idx, const tr_state *s, uint32_t sp,
                             tr_term pat, const tr_term *loc_bind, uint32_t nlocals,
                             tc_cand_plan *pl) {
  const tr_ctx *c = idx->ctx;
  if (tr_state_has_theory(s)) {
    plan_push(idx, pl, imap_find(&idx->bmap, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0)));
    return;
  }
  tr_term top = inst_for_index(s, pat, loc_bind, nlocals, 0);
  if (term_top_is_open(c, top)) {
    plan_push(idx, pl, imap_find(&idx->bmap, make_ikey(TC_TAG_SPACE_ALL, 0, sp, 0, 0)));
    return;
  }
  uint32_t b_open_top = imap_find(&idx->bmap, make_ikey(TC_TAG_OPEN_TOP, 0, sp, 0, 0));
  uint32_t b_head = imap_find(&idx->bmap, make_head_key(c, sp, top));
  if (tr_term_kind(c, top) != TR_APP) {
    plan_push(idx, pl, b_head);
    plan_push(idx, pl, b_open_top);
    return;
  }
  uint32_t sym = tr_term_symbol(c, top);
  uint32_t nargs = tr_term_arity(c, top);
  uint32_t lim = nargs < TC_IDX_MAX_ARGS ? nargs : TC_IDX_MAX_ARGS;
  uint32_t best_main = b_head;
  uint32_t best_spill = TC_BID_NONE;
  size_t best_cost = b_head == TC_BID_NONE ? 0 : idx->pool[b_head].n;
  for (uint32_t pos = 0; pos < lim && best_cost > 0; pos++) {
    tr_term pa = inst_for_index(s, tr_term_arg(c, top, pos), loc_bind, nlocals, 0);
    if (tr_term_is_rigid(c, pa)) {
      uint32_t b_ex = imap_find(&idx->bmap, make_ikey(TC_TAG_ARG_EXACT, (uint8_t)pos, sp, sym, pa));
      uint32_t b_op = imap_find(&idx->bmap, make_ikey(TC_TAG_ARG_OPEN, (uint8_t)pos, sp, sym, 0));
      size_t cost = (b_ex == TC_BID_NONE ? 0 : idx->pool[b_ex].n) +
                    (b_op == TC_BID_NONE ? 0 : idx->pool[b_op].n);
      if (cost < best_cost) {
        best_cost = cost;
        best_main = b_ex;
        best_spill = b_op;
      }
    }
  }
  plan_push(idx, pl, best_main);
  plan_push(idx, pl, best_spill);
  plan_push(idx, pl, b_open_top);
}

static void tc_index_plan(const tc_index *idx, const tr_state *s, uint32_t sp,
                          tr_term pat, const tr_term *loc_bind, uint32_t nlocals,
                          tc_cand_plan *pl) {
  plan_init(pl);
  if (sp == TR_SPACE_ANY) {
    for (size_t i = 0; i < idx->nspaces; i++)
      plan_space_query(idx, s, idx->spaces[i], pat, loc_bind, nlocals, pl);
  } else {
    plan_space_query(idx, s, sp, pat, loc_bind, nlocals, pl);
  }
}

/* Sound structural pre-match between a rule leg pattern and a candidate occurrence label.
 * Binds unbound locals ONLY to completely ground subterms so backtracking is O(bindings)
 * and no valid match (including open frame vars, stored schemas, or Miller patterns) can
 * ever be pruned. */
static bool leg_prematch(const tr_state *s, tr_term pat, tr_term lbl, uint32_t schema_locals,
                         tr_term *loc_bind, uint32_t nlocals,
                         uint32_t *loc_trail, size_t *loc_ntrail, int depth) {
  if (depth > 16 || pat == TR_NONE || lbl == TR_NONE) return true;
  const tr_ctx *c = tr_state_ctx(s);
  tr_kind pk = tr_term_kind(c, pat);
  if (pk == TR_LOCAL) {
    uint32_t i = tr_term_index(c, pat);
    if (i < nlocals) {
      if (loc_bind[i] != TR_NONE) {
        pat = loc_bind[i];
        pk = tr_term_kind(c, pat);
      } else {
        if (schema_locals == 0 && tr_term_is_rigid(c, lbl)) {
          loc_bind[i] = lbl;
          loc_trail[(*loc_ntrail)++] = i;
        }
        return true;
      }
    } else {
      return true;
    }
  }
  if (pk == TR_VAR) {
    pat = tr_resolve(s, pat);
    pk = tr_term_kind(c, pat);
    if (pk == TR_VAR) return true;
  }
  if (pk == TR_FRESH) return true;
  if (pk == TR_APP && is_apply_sym(c, tr_term_symbol(c, pat))) return true;

  tr_kind lk = tr_term_kind(c, lbl);
  if (lk == TR_VAR || lk == TR_LOCAL || lk == TR_FRESH) return true;
  if (lk == TR_APP && is_apply_sym(c, tr_term_symbol(c, lbl))) return true;

  if (pk != lk) return false;
  switch (pk) {
  case TR_CODE:
  case TR_STRING:
  case TR_NAME:
  case TR_BVAR:
    return pat == lbl;
  case TR_LAM:
    return leg_prematch(s, tr_term_arg(c, pat, 0), tr_term_arg(c, lbl, 0), schema_locals,
                        loc_bind, nlocals, loc_trail, loc_ntrail, depth + 1);
  case TR_APP: {
    uint32_t sym = tr_term_symbol(c, pat);
    uint32_t n = tr_term_arity(c, pat);
    if (sym != tr_term_symbol(c, lbl) || n != tr_term_arity(c, lbl)) return false;
    for (uint32_t i = 0; i < n; i++) {
      if (!leg_prematch(s, tr_term_arg(c, pat, i), tr_term_arg(c, lbl, i), schema_locals,
                        loc_bind, nlocals, loc_trail, loc_ntrail, depth + 1))
        return false;
    }
    return true;
  }
  default:
    return true;
  }
}

void tc_match_list_free(tc_match_list *list) {
  if (!list) return;
  for (size_t i = 0; i < list->count; i++) {
    free(list->items[i].take_ids);
    free(list->items[i].read_ids);
    free(list->items[i].made_ids);
    tr_state_free(list->items[i].next);
  }
  free(list->items);
  list->items = NULL;
  list->count = list->cap = 0;
}

typedef struct {
  tr_state       *work; /* mutable state for zero-clone WAM trail-only tr_admits_ext */
  const tc_index *idx;
  const tc_rule  *r;
  size_t          rule_idx;
  size_t          nlegs;
  tr_occ         *take_ids;
  tr_occ         *read_ids;
  bool           *leg_done;
  tr_term        *loc_bind;
  uint32_t       *loc_trail;
  size_t          loc_ntrail;
  bool            ignore_guards;
  bool            materialize_next;
  bool            structural_prefilter;
  size_t          pin_leg;   /* SIZE_MAX if none */
  uint32_t        pin_eidx;
  tc_match_list  *out;
} match_ctx;

static bool id_in_arr(const tr_occ *arr, size_t n, tr_occ id) {
  for (size_t i = 0; i < n; i++)
    if (arr[i] == id) return true;
  return false;
}

static bool engine_space_matches(uint32_t g_space, uint32_t occ_space) {
  return g_space == TR_SPACE_ANY || g_space == occ_space;
}

static int cmp_match_key(const void *pa, const void *pb) {
  const tc_match *a = (const tc_match *)pa;
  const tc_match *b = (const tc_match *)pb;
  if (a->rule_idx != b->rule_idx) return a->rule_idx < b->rule_idx ? -1 : 1;
  if (a->ntakes != b->ntakes) return a->ntakes < b->ntakes ? -1 : 1;
  for (size_t i = 0; i < a->ntakes; i++)
    if (a->take_ids[i] != b->take_ids[i]) return a->take_ids[i] < b->take_ids[i] ? -1 : 1;
  if (a->nreads != b->nreads) return a->nreads < b->nreads ? -1 : 1;
  for (size_t i = 0; i < a->nreads; i++)
    if (a->read_ids[i] != b->read_ids[i]) return a->read_ids[i] < b->read_ids[i] ? -1 : 1;
  return 0;
}

static void sort_and_dedup_matches(tc_match_list *list) {
  if (!list || list->count <= 1) return;
  qsort(list->items, list->count, sizeof *list->items, cmp_match_key);
  size_t w = 1;
  for (size_t i = 1; i < list->count; i++) {
    if (cmp_match_key(&list->items[w - 1], &list->items[i]) == 0) {
      free(list->items[i].take_ids);
      free(list->items[i].read_ids);
      free(list->items[i].made_ids);
      tr_state_free(list->items[i].next);
    } else {
      if (w != i) list->items[w] = list->items[i];
      w++;
    }
  }
  list->count = w;
}

static void try_rule_instance(match_ctx *mc) {
  const tc_rule *r = mc->r;
  tr_use takes_stk[16], reads_stk[16];
  tr_make makes_stk[16];
  uint32_t msp_stk[16];
  tr_use *takes = r->ntakes <= 16 ? takes_stk : xrealloc(NULL, r->ntakes * sizeof *takes);
  tr_use *reads = r->nreads <= 16 ? reads_stk : xrealloc(NULL, r->nreads * sizeof *reads);
  tr_make *makes = r->nmakes <= 16 ? makes_stk : xrealloc(NULL, r->nmakes * sizeof *makes);
  uint32_t *make_spaces = r->nmakes <= 16 ? msp_stk : xrealloc(NULL, r->nmakes * sizeof *make_spaces);
  for (size_t i = 0; i < r->ntakes; i++) takes[i] = (tr_use){r->takes[i].pattern, mc->take_ids[i]};
  for (size_t i = 0; i < r->nreads; i++) reads[i] = (tr_use){r->reads[i].pattern, mc->read_ids[i]};
  for (size_t i = 0; i < r->nmakes; i++) {
    makes[i] = (tr_make){r->makes[i].label, 0, r->makes[i].schema_locals};
    make_spaces[i] = r->makes[i].space;
  }
  tr_firing f = {
      r->locals, r->fresh, takes, r->ntakes, reads, r->nreads,
      makes, r->nmakes, r->tells, r->ntells, r->apart, r->napart,
      mc->ignore_guards ? NULL : r->guards, mc->ignore_guards ? 0 : r->nguards};
  tr_firing_ext ext = {
      make_spaces, mc->ignore_guards ? NULL : r->guard_exts, r->ask_cut, NULL, NULL, false, 0,
      r->grade == 0.0 ? 1.0 : r->grade, false, NULL, NULL};

  /* WAM trail-only admission check: ZERO state cloning on candidates! */
  if (tr_admits_ext(mc->work, &f, &ext, NULL) == TR_ADMITTED) {
    tr_state *next = NULL;
    tr_occ *made_ids = NULL;
    if (mc->materialize_next) {
      next = tr_state_clone(mc->work);
      made_ids = r->nmakes ? xrealloc(NULL, r->nmakes * sizeof *made_ids) : NULL;
      tr_result res = {0};
      res.made = made_ids;
      if (tr_fire_ext(next, &f, &ext, &res) != TR_ADMITTED) {
        tr_state_free(next);
        free(made_ids);
        next = NULL;
        made_ids = NULL;
        goto cleanup;
      }
    }
    EGROW(mc->out->items, mc->out->count, mc->out->cap);
    mc->out->items[mc->out->count++] = (tc_match){
        mc->rule_idx,
        EDUP(mc->take_ids, r->ntakes), r->ntakes,
        EDUP(mc->read_ids, r->nreads), r->nreads,
        next, made_ids, r->nmakes,
        r->rate > 0.0 ? r->rate : 1.0, 0.0};
  }
cleanup:
  if (takes != takes_stk) free(takes);
  if (reads != reads_stk) free(reads);
  if (makes != makes_stk) free(makes);
  if (make_spaces != msp_stk) free(make_spaces);
}

static bool leg_occ_allowed(const match_ctx *mc, size_t leg, tr_occ id) {
  const tc_rule *r = mc->r;
  if (leg < r->ntakes) {
    for (size_t i = 0; i < r->ntakes; i++)
      if (mc->leg_done[i] && mc->take_ids[i] == id) return false;
    for (size_t i = 0; i < r->nreads; i++)
      if (mc->leg_done[r->ntakes + i] && mc->read_ids[i] == id) return false;
    return true;
  }
  for (size_t i = 0; i < r->ntakes; i++)
    if (mc->leg_done[i] && mc->take_ids[i] == id) return false;
  return true;
}

static tc_pat leg_pat(const tc_rule *r, size_t leg) {
  return leg < r->ntakes ? r->takes[leg] : r->reads[leg - r->ntakes];
}

static void enum_legs(match_ctx *mc, size_t depth) {
  const tc_rule *r = mc->r;
  if (depth == mc->nlegs) {
    try_rule_instance(mc);
    return;
  }

  /* Pinned leg at depth 0 for incremental semi-naive delta wakeup. */
  if (depth == 0 && mc->pin_leg != SIZE_MAX) {
    size_t leg = mc->pin_leg;
    const tc_occ_entry *e = &mc->idx->entries[mc->pin_eidx];
    tc_pat lp = leg_pat(r, leg);
    if (!e->alive || (lp.space != TR_SPACE_ANY && e->space != lp.space)) return;
    size_t mark = mc->loc_ntrail;
    if (!mc->structural_prefilter ||
        leg_prematch(mc->work, lp.pattern, e->label, e->schema_locals,
                     mc->loc_bind, r->locals, mc->loc_trail, &mc->loc_ntrail, 0)) {
      mc->leg_done[leg] = true;
      if (leg < r->ntakes) mc->take_ids[leg] = e->id;
      else mc->read_ids[leg - r->ntakes] = e->id;
      enum_legs(mc, 1);
      mc->leg_done[leg] = false;
    }
    while (mc->loc_ntrail > mark) mc->loc_bind[mc->loc_trail[--mc->loc_ntrail]] = TR_NONE;
    return;
  }

  /* Dynamic join planner: pick the unvisited leg with the smallest multi-argument bucket
   * given all locals bound sideways by earlier legs. */
  size_t best_leg = SIZE_MAX;
  size_t best_est = SIZE_MAX;
  tc_cand_plan best_plan;
  plan_init(&best_plan);

  for (size_t i = 0; i < mc->nlegs; i++) {
    if (mc->leg_done[i]) continue;
    tc_pat lp = leg_pat(r, i);
    tc_cand_plan pl;
    tc_index_plan(mc->idx, mc->work, lp.space, lp.pattern, mc->loc_bind, r->locals, &pl);
    if (pl.total < best_est) {
      plan_move(&best_plan, &pl);
      best_est = best_plan.total;
      best_leg = i;
      if (best_est == 0) break;
    } else {
      plan_free(&pl);
    }
  }

  if (best_leg == SIZE_MAX || best_est == 0) {
    plan_free(&best_plan);
    return;
  }

  tc_pat lp = leg_pat(r, best_leg);
  for (size_t bi = 0; bi < best_plan.nbids; bi++) {
    const tc_bvec *bv = &mc->idx->pool[best_plan.bids[bi]];
    for (size_t k = 0; k < bv->n; k++) {
      const tc_occ_entry *e = &mc->idx->entries[bv->entries[k]];
      if (!e->alive) continue;
      if (!leg_occ_allowed(mc, best_leg, e->id)) continue;
      size_t mark = mc->loc_ntrail;
      if (!mc->structural_prefilter ||
          leg_prematch(mc->work, lp.pattern, e->label, e->schema_locals,
                       mc->loc_bind, r->locals, mc->loc_trail, &mc->loc_ntrail, 0)) {
        if (best_leg < r->ntakes) mc->take_ids[best_leg] = e->id;
        else mc->read_ids[best_leg - r->ntakes] = e->id;
        mc->leg_done[best_leg] = true;
        enum_legs(mc, depth + 1);
        mc->leg_done[best_leg] = false;
      }
      while (mc->loc_ntrail > mark) mc->loc_bind[mc->loc_trail[--mc->loc_ntrail]] = TR_NONE;
    }
  }
  plan_free(&best_plan);
}

static void find_rule_matches_indexed(tr_state *work, const tc_index *idx, const tc_rule *r,
                                      size_t rule_idx, bool ignore_guards, bool materialize_next,
                                      size_t pin_leg, uint32_t pin_eidx, tc_match_list *out) {
  size_t nlegs = r->ntakes + r->nreads;
  tr_occ take_stk[16], read_stk[16];
  bool done_stk[32];
  tr_term loc_stk[32];
  uint32_t trail_stk[32];

  tr_occ *take_ids = r->ntakes <= 16 ? take_stk : xrealloc(NULL, r->ntakes * sizeof *take_ids);
  tr_occ *read_ids = r->nreads <= 16 ? read_stk : xrealloc(NULL, r->nreads * sizeof *read_ids);
  bool *leg_done = nlegs <= 32 ? done_stk : xrealloc(NULL, nlegs * sizeof *leg_done);
  tr_term *loc_bind = r->locals <= 32 ? loc_stk : xrealloc(NULL, r->locals * sizeof *loc_bind);
  uint32_t *loc_trail = r->locals <= 32 ? trail_stk : xrealloc(NULL, r->locals * sizeof *loc_trail);
  if (nlegs) memset(leg_done, 0, nlegs * sizeof *leg_done);
  for (uint32_t i = 0; i < r->locals; i++) loc_bind[i] = TR_NONE;

  match_ctx mc = {
      work, idx, r, rule_idx, nlegs,
      take_ids, read_ids, leg_done,
      loc_bind, loc_trail, 0,
      ignore_guards, materialize_next, !tr_state_has_theory(work),
      pin_leg, pin_eidx, out};
  enum_legs(&mc, 0);

  if (take_ids != take_stk) free(take_ids);
  if (read_ids != read_stk) free(read_ids);
  if (leg_done != done_stk) free(leg_done);
  if (loc_bind != loc_stk) free(loc_bind);
  if (loc_trail != trail_stk) free(loc_trail);
}

void tc_find_rule_matches(const tr_state *s, const tc_rule *r, size_t rule_idx,
                          tc_match_list *out) {
  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  find_rule_matches_indexed(work, &idx, r, rule_idx, false, true, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
  tc_index_free(&idx);
  tr_state_free(work);
}

void tc_find_matches(const tr_state *s, const tc_program *prog, tc_match_list *out) {
  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  for (size_t i = 0; i < prog->nrules; i++)
    find_rule_matches_indexed(work, &idx, &prog->rules[i], i, false, true, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
  tc_index_free(&idx);
  tr_state_free(work);
}

static void find_matches_mutable(tr_state *s, const tc_index *idx, const tc_program *prog,
                                 bool ignore_guards, tc_match_list *out) {
  for (size_t i = 0; i < prog->nrules; i++)
    find_rule_matches_indexed(s, idx, &prog->rules[i], i, ignore_guards, false, SIZE_MAX, 0, out);
  sort_and_dedup_matches(out);
}

static tr_term shift_term(tr_ctx *c, tr_term t, uint32_t loc_off, uint32_t fresh_off, bool keep_locals) {
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL:
    return keep_locals ? t : tr_local(c, tr_term_index(c, t) + loc_off);
  case TR_FRESH:
    return tr_fresh(c, tr_term_index(c, t) + fresh_off);
  case TR_LAM:
    return tr_lam(c, shift_term(c, tr_term_arg(c, t, 0), loc_off, fresh_off, keep_locals));
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    tr_term stk[16];
    tr_term *args = n <= 16 ? stk : xrealloc(NULL, n * sizeof *args);
    for (uint32_t i = 0; i < n; i++)
      args[i] = shift_term(c, tr_term_arg(c, t, i), loc_off, fresh_off, keep_locals);
    tr_term out = tr_app(c, tr_term_symbol(c, t), args);
    if (args != stk) free(args);
    return out;
  }
  default:
    return t;
  }
}

static tr_term inst_settled_term(tr_ctx *c, tr_term t, const tr_term *locals, uint32_t base_name,
                                 bool keep_locals) {
  switch (tr_term_kind(c, t)) {
  case TR_LOCAL:
    return keep_locals ? t : locals[tr_term_index(c, t)];
  case TR_FRESH:
    return tr_name(c, base_name + tr_term_index(c, t));
  case TR_LAM:
    return tr_lam(c, inst_settled_term(c, tr_term_arg(c, t, 0), locals, base_name, keep_locals));
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    tr_term stk[16];
    tr_term *args = n <= 16 ? stk : xrealloc(NULL, n * sizeof *args);
    for (uint32_t i = 0; i < n; i++)
      args[i] = inst_settled_term(c, tr_term_arg(c, t, i), locals, base_name, keep_locals);
    tr_term out = tr_app(c, tr_term_symbol(c, t), args);
    if (args != stk) free(args);
    return out;
  }
  default:
    return t;
  }
}

typedef struct {
  tr_occ   *removed_ids;
  uint32_t *removed_spaces;
  size_t    nremoved, capremoved;
  tr_occ   *added_ids;
  uint32_t *added_spaces;
  size_t    nadded, capadded;
  bool      wave_had_apart;
} tc_step_delta;

static void delta_free(tc_step_delta *d) {
  free(d->removed_ids);
  free(d->removed_spaces);
  free(d->added_ids);
  free(d->added_spaces);
  memset(d, 0, sizeof *d);
}

static void delta_push_removed(tc_step_delta *d, tr_occ id, uint32_t sp) {
  if (!d) return;
  if (d->nremoved >= d->capremoved) {
    d->capremoved = d->capremoved ? d->capremoved * 2 : 16;
    d->removed_ids = xrealloc(d->removed_ids, d->capremoved * sizeof *d->removed_ids);
    d->removed_spaces = xrealloc(d->removed_spaces, d->capremoved * sizeof *d->removed_spaces);
  }
  d->removed_ids[d->nremoved] = id;
  d->removed_spaces[d->nremoved] = sp;
  d->nremoved++;
}

static void delta_push_added(tc_step_delta *d, tr_occ id, uint32_t sp) {
  if (!d) return;
  if (d->nadded >= d->capadded) {
    d->capadded = d->capadded ? d->capadded * 2 : 16;
    d->added_ids = xrealloc(d->added_ids, d->capadded * sizeof *d->added_ids);
    d->added_spaces = xrealloc(d->added_spaces, d->capadded * sizeof *d->added_spaces);
  }
  d->added_ids[d->nadded] = id;
  d->added_spaces[d->nadded] = sp;
  d->nadded++;
}

/* Composite joint firing on entry snapshot s (Lean JointFirings.Bag.Admits / AdmitsSnapshot).
 * Combines chosen[0..nchosen-1] with disjoint shifted local/fresh scopes into one atomic tr_firing.
 * When allow_read_of_taken is true (SYNCHRONOUS / Bag.AdmitsSnapshot), a member's read of an
 * occurrence taken by another member stays in reads so its matching equation runs in Phase A
 * before either ask cut, never inside authored tells. */
static tr_verdict try_bag_firing_verdict(tr_state *s, const tc_program *prog,
                                         const tc_match *const *chosen, size_t nchosen,
                                         bool allow_read_of_taken, bool commit,
                                         bool has_budget, uint64_t budget,
                                         tc_step_delta *delta) {
  if (nchosen == 0) return TR_REFUSED;
  tr_ctx *c = tr_state_ctx(s);
  size_t tot_takes = 0, tot_reads = 0, tot_makes = 0, tot_tells = 0, tot_apart = 0, tot_guards = 0;
  uint32_t tot_locals = 0, tot_fresh = 0;
  bool all_before_tells = true;
  double grade = 1.0;

  for (size_t k = 0; k < nchosen; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    tot_takes += r->ntakes;
    tot_reads += r->nreads;
    tot_makes += r->nmakes;
    tot_tells += r->ntells;
    tot_apart += r->napart;
    tot_guards += r->nguards;
    tot_locals += r->locals;
    tot_fresh += r->fresh;
    if (r->ask_cut != TR_ASK_BEFORE_TELLS) all_before_tells = false;
    if (r->grade != 0.0) grade *= r->grade;
  }

  tr_use *takes = tot_takes ? xrealloc(NULL, tot_takes * sizeof *takes) : NULL;
  uint32_t *take_spaces = (commit && delta && tot_takes) ? xrealloc(NULL, tot_takes * sizeof *take_spaces) : NULL;
  tr_use *reads = tot_reads ? xrealloc(NULL, tot_reads * sizeof *reads) : NULL;
  tr_make *makes = tot_makes ? xrealloc(NULL, tot_makes * sizeof *makes) : NULL;
  uint32_t *make_spaces = tot_makes ? xrealloc(NULL, tot_makes * sizeof *make_spaces) : NULL;
  tr_occ *made_ids = (commit && delta && tot_makes) ? xrealloc(NULL, tot_makes * sizeof *made_ids) : NULL;
  tr_eq *tells = tot_tells ? xrealloc(NULL, tot_tells * sizeof *tells) : NULL;
  tr_eq *apart = tot_apart ? xrealloc(NULL, tot_apart * sizeof *apart) : NULL;
  tr_guard *guards = tot_guards ? xrealloc(NULL, tot_guards * sizeof *guards) : NULL;
  tr_guard_ext *guard_exts = tot_guards ? xrealloc(NULL, tot_guards * sizeof *guard_exts) : NULL;

  bool fit_ok = true;
  size_t ti = 0, ri = 0, mi = 0, tli = 0, api = 0, gi = 0;
  uint32_t loc_off = 0, fresh_off = 0;

  /* Pass 1: collect all takes and verify taken.Nodup. */
  for (size_t k = 0; k < nchosen && fit_ok; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    for (size_t i = 0; i < r->ntakes; i++) {
      tr_occ id = m->take_ids[i];
      for (size_t p = 0; p < ti; p++)
        if (takes[p].occ == id) {
          fit_ok = false;
          break;
        }
      if (!fit_ok) break;
      if (take_spaces) {
        uint32_t osp = TR_SPACE_DEFAULT;
        tr_occ_space(s, id, &osp);
        take_spaces[ti] = osp;
      }
      takes[ti++] = (tr_use){shift_term(c, r->takes[i].pattern, loc_off, fresh_off, false), id};
    }
    loc_off += r->locals;
    fresh_off += r->fresh;
  }

  /* Pass 2: collect reads (preserving snapshot reads in reads when allow_read_of_taken),
     makes, tells, aparts, and guards. */
  loc_off = 0;
  fresh_off = 0;
  for (size_t k = 0; k < nchosen && fit_ok; k++) {
    const tc_match *m = chosen[k];
    const tc_rule *r = &prog->rules[m->rule_idx];
    for (size_t i = 0; i < r->nreads; i++) {
      tr_occ id = m->read_ids[i];
      tr_term pat = shift_term(c, r->reads[i].pattern, loc_off, fresh_off, false);
      bool is_taken = false;
      for (size_t p = 0; p < ti; p++)
        if (takes[p].occ == id) {
          is_taken = true;
          break;
        }
      if (is_taken && !allow_read_of_taken) {
        fit_ok = false;
        break;
      }
      reads[ri++] = (tr_use){pat, id};
    }
    if (!fit_ok) break;
    for (size_t i = 0; i < r->nmakes; i++) {
      bool keep_loc = r->makes[i].schema_locals > 0;
      makes[mi] = (tr_make){
          shift_term(c, r->makes[i].label, loc_off, fresh_off, keep_loc),
          0, r->makes[i].schema_locals};
      make_spaces[mi] = r->makes[i].space;
      mi++;
    }
    for (size_t i = 0; i < r->ntells; i++) {
      tells[tli++] = (tr_eq){
          shift_term(c, r->tells[i].left, loc_off, fresh_off, false),
          shift_term(c, r->tells[i].right, loc_off, fresh_off, false)};
    }
    for (size_t i = 0; i < r->napart; i++) {
      apart[api++] = (tr_eq){
          shift_term(c, r->apart[i].left, loc_off, fresh_off, false),
          shift_term(c, r->apart[i].right, loc_off, fresh_off, false)};
    }
    for (size_t i = 0; i < r->nguards; i++) {
      tr_guard g = r->guards[i];
      if (g.a != TR_NONE) g.a = shift_term(c, g.a, loc_off, fresh_off, false);
      if (g.b != TR_NONE) g.b = shift_term(c, g.b, loc_off, fresh_off, false);
      guards[gi] = g;
      if (r->guard_exts) guard_exts[gi] = r->guard_exts[i];
      else memset(&guard_exts[gi], 0, sizeof guard_exts[gi]);
      gi++;
    }
    loc_off += r->locals;
    fresh_off += r->fresh;
  }

  tr_verdict v = TR_REFUSED;
  if (fit_ok) {
    tr_firing f = {
        tot_locals, tot_fresh, takes, ti, reads, ri,
        makes, mi, tells, tli, apart, api, guards, gi};
    tr_firing_ext ext = {
        make_spaces, gi ? guard_exts : NULL,
        all_before_tells ? TR_ASK_BEFORE_TELLS : TR_ASK_AFTER_TELLS,
        NULL, NULL, has_budget, budget, grade, allow_read_of_taken, NULL, NULL};
    tr_result res = {0};
    res.made = made_ids;
    v = commit ? tr_fire_ext(s, &f, &ext, &res) : tr_admits_ext(s, &f, &ext, NULL);
    if (v == TR_ADMITTED && commit && delta) {
      if (api > 0) delta->wave_had_apart = true;
      for (size_t i = 0; i < ti; i++) delta_push_removed(delta, takes[i].occ, take_spaces[i]);
      for (size_t i = 0; i < mi; i++) delta_push_added(delta, made_ids[i], make_spaces[i]);
    }
  }

  free(takes);
  free(take_spaces);
  free(reads);
  free(makes);
  free(make_spaces);
  free(made_ids);
  free(tells);
  free(apart);
  free(guards);
  free(guard_exts);
  return v;
}

static bool try_bag_firing_delta(tr_state *s, const tc_program *prog, const tc_match *const *chosen,
                                 size_t nchosen, bool allow_read_of_taken, bool commit,
                                 tc_step_delta *delta) {
  return try_bag_firing_verdict(s, prog, chosen, nchosen, allow_read_of_taken, commit,
                                false, 0, delta) == TR_ADMITTED;
}

static bool try_bag_firing(tr_state *s, const tc_program *prog, const tc_match *const *chosen,
                           size_t nchosen, bool allow_read_of_taken, bool commit) {
  return try_bag_firing_delta(s, prog, chosen, nchosen, allow_read_of_taken, commit, NULL);
}

static bool guard_ignores_term(tr_state *pair_st, tr_term g_pat, tr_term write_lbl, uint32_t write_sl) {
  tr_guard g = {TR_G_DIFFERENT, g_pat, write_lbl, 0, NULL, NULL, 0, NULL, NULL};
  tr_firing f = {write_sl, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &g, 1};
  return tr_admits(pair_st, &f, NULL) == TR_ADMITTED;
}

static bool member_guards_ignore_writes(const tr_state *orig, tr_state *pair_st,
                                        const tc_rule *ra, const tr_term *loc_a, uint32_t name_a,
                                        const tc_rule *rb, const tc_match *mb,
                                        const tr_term *loc_b, uint32_t name_b,
                                        bool *need_callback_check) {
  tr_ctx *c = tr_state_ctx(pair_st);
  for (size_t gi = 0; gi < ra->nguards; gi++) {
    const tr_guard *g = &ra->guards[gi];
    uint32_t gsp = ra->guard_exts ? ra->guard_exts[gi].space : TR_SPACE_DEFAULT;
    if (g->kind == TR_G_NONE || g->kind == TR_G_COUNT || g->kind == TR_G_ANY || g->kind == TR_G_COLLECT) {
      tr_term pat = inst_settled_term(c, g->a, loc_a, name_a, false);
      for (size_t ti = 0; ti < mb->ntakes; ti++) {
        uint32_t osp = 0;
        tr_term lbl = TR_NONE;
        if (!tr_occ_space(orig, mb->take_ids[ti], &osp) || !tr_present(orig, mb->take_ids[ti], &lbl))
          return false;
        if (!engine_space_matches(gsp, osp)) continue;
        uint32_t sl = tr_occ_schema(orig, mb->take_ids[ti]);
        if (!guard_ignores_term(pair_st, pat, lbl, sl)) return false;
      }
      for (size_t mi = 0; mi < rb->nmakes; mi++) {
        if (!engine_space_matches(gsp, rb->makes[mi].space)) continue;
        bool keep_loc = rb->makes[mi].schema_locals > 0;
        tr_term lbl = inst_settled_term(c, rb->makes[mi].label, loc_b, name_b, keep_loc);
        if (!guard_ignores_term(pair_st, pat, lbl, rb->makes[mi].schema_locals)) return false;
      }
    } else if (g->kind == TR_G_QUERY || g->kind == TR_G_AGGREGATE ||
               g->kind == TR_G_BEST || g->kind == TR_G_HOST) {
      *need_callback_check = true;
    }
  }
  return true;
}

static bool fire_match_on(tr_state *s, const tc_program *prog, const tc_match *m);

static bool joint_ports_fit(const tc_match *ma, const tc_match *mb,
                            bool allow_read_of_taken) {
  for (size_t i = 0; i < ma->ntakes; i++) {
    if (id_in_arr(mb->take_ids, mb->ntakes, ma->take_ids[i])) return false;
    if (!allow_read_of_taken && id_in_arr(mb->read_ids, mb->nreads, ma->take_ids[i])) return false;
  }
  if (!allow_read_of_taken)
    for (size_t i = 0; i < mb->ntakes; i++)
      if (id_in_arr(ma->read_ids, ma->nreads, mb->take_ids[i])) return false;
  return true;
}

/* Exact paper/Lean pairwise compatibility (AnnotatedRuns.Compatible):
 *   1. Independent footprints: taken_a cap (taken_b cup read_b) = empty, read_a cap taken_b = empty.
 *   2. Pairwise equation/disequation consistency at pairCut(s, a, b).
 *   3. Bidirectional Check.IgnoresWrites at pairCut(s, a, b) for every query/absence/count/collect guard. */
static bool compatible_pair(const tr_state *s, const tc_program *prog,
                            const tc_match *ma, const tc_match *mb) {
  if (!joint_ports_fit(ma, mb, false)) return false;

  const tc_rule *ra = &prog->rules[ma->rule_idx];
  const tc_rule *rb = &prog->rules[mb->rule_idx];
  tr_ctx *c = tr_state_ctx(s);
  uint32_t loc_off = ra->locals, fresh_off = ra->fresh;
  uint32_t tot_locals = ra->locals + rb->locals;
  uint32_t tot_fresh = ra->fresh + rb->fresh;
  size_t nreads = ra->ntakes + ra->nreads + rb->ntakes + rb->nreads;
  size_t ntells = ra->ntells + rb->ntells;
  size_t napart = ra->napart + rb->napart;

  tr_use *reads = nreads ? xrealloc(NULL, nreads * sizeof *reads) : NULL;
  tr_eq *tells = ntells ? xrealloc(NULL, ntells * sizeof *tells) : NULL;
  tr_eq *apart = napart ? xrealloc(NULL, napart * sizeof *apart) : NULL;
  size_t ri = 0, tli = 0, api = 0;

  for (size_t i = 0; i < ra->ntakes; i++) reads[ri++] = (tr_use){ra->takes[i].pattern, ma->take_ids[i]};
  for (size_t i = 0; i < ra->nreads; i++) reads[ri++] = (tr_use){ra->reads[i].pattern, ma->read_ids[i]};
  for (size_t i = 0; i < rb->ntakes; i++)
    reads[ri++] = (tr_use){shift_term(c, rb->takes[i].pattern, loc_off, fresh_off, false), mb->take_ids[i]};
  for (size_t i = 0; i < rb->nreads; i++)
    reads[ri++] = (tr_use){shift_term(c, rb->reads[i].pattern, loc_off, fresh_off, false), mb->read_ids[i]};
  for (size_t i = 0; i < ra->ntells; i++) tells[tli++] = ra->tells[i];
  for (size_t i = 0; i < rb->ntells; i++)
    tells[tli++] = (tr_eq){
        shift_term(c, rb->tells[i].left, loc_off, fresh_off, false),
        shift_term(c, rb->tells[i].right, loc_off, fresh_off, false)};
  for (size_t i = 0; i < ra->napart; i++) apart[api++] = ra->apart[i];
  for (size_t i = 0; i < rb->napart; i++)
    apart[api++] = (tr_eq){
        shift_term(c, rb->apart[i].left, loc_off, fresh_off, false),
        shift_term(c, rb->apart[i].right, loc_off, fresh_off, false)};

  tr_state *pair_st = tr_state_clone(s);
  tr_term *settled_locals = tot_locals ? xrealloc(NULL, tot_locals * sizeof *settled_locals) : NULL;
  tr_firing f_cut = {tot_locals, tot_fresh, NULL, 0, reads, ri, NULL, 0, tells, tli, apart, api, NULL, 0};
  tr_result r_cut = {0};
  r_cut.locals = settled_locals;

  bool compat = false;
  bool need_cb = false;
  if (tr_fire(pair_st, &f_cut, &r_cut) == TR_ADMITTED) {
    uint32_t name_a = r_cut.first_name;
    uint32_t name_b = r_cut.first_name + ra->fresh;
    const tr_term *loc_a = settled_locals;
    const tr_term *loc_b = settled_locals ? settled_locals + ra->locals : NULL;
    compat = member_guards_ignore_writes(s, pair_st, ra, loc_a, name_a, rb, mb, loc_b, name_b, &need_cb) &&
             member_guards_ignore_writes(s, pair_st, rb, loc_b, name_b, ra, ma, loc_a, name_a, &need_cb);
  }

  tr_state_free(pair_st);
  free(settled_locals);
  free(reads);
  free(tells);
  free(apart);

  if (compat && need_cb) {
    tr_state *ab = tr_state_clone(s);
    tr_state *ba = tr_state_clone(s);
    compat = fire_match_on(ab, prog, ma) && fire_match_on(ab, prog, mb) &&
             fire_match_on(ba, prog, mb) && fire_match_on(ba, prog, ma);
    tr_state_free(ab);
    tr_state_free(ba);
  }
  return compat;
}

static bool fire_match_on(tr_state *s, const tc_program *prog, const tc_match *m) {
  return try_bag_firing(s, prog, &m, 1, false, true);
}

static void dedup_set_store(tr_state *s, tc_step_delta *delta) {
  /* Collect present occurrences, removing later duplicates of identical (space, schema, resolved_label). */
  size_t n = tr_present_count(s);
  if (n <= 1) return;
  tr_occ *ids = xrealloc(NULL, n * sizeof *ids);
  tr_term *lbls = xrealloc(NULL, n * sizeof *lbls);
  uint32_t *sps = xrealloc(NULL, n * sizeof *sps);
  uint32_t *sch = xrealloc(NULL, n * sizeof *sch);
  size_t k = 0;
  for (tr_occ o = tr_next_present(s, 0, NULL); o && k < n; o = tr_next_present(s, o, NULL)) {
    tr_term l = TR_NONE;
    uint32_t sp = 0;
    tr_present(s, o, &l);
    tr_occ_space(s, o, &sp);
    ids[k] = o;
    lbls[k] = l;
    sps[k] = sp;
    sch[k] = tr_occ_schema(s, o);
    k++;
  }
  for (size_t i = 0; i < k; i++) {
    bool dup = false;
    for (size_t j = 0; j < i; j++) {
      if (sps[j] == sps[i] && sch[j] == sch[i] && lbls[j] == lbls[i]) {
        dup = true;
        break;
      }
    }
    if (dup) {
      tr_use tk = {lbls[i], ids[i]};
      tr_firing f = {0, 0, &tk, 1, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0};
      if (tr_fire(s, &f, NULL) == TR_ADMITTED && delta) delta_push_removed(delta, ids[i], sps[i]);
    }
  }
  free(ids);
  free(lbls);
  free(sps);
  free(sch);
}

/* Visit extensions in include-first order. A strict superset precedes
 * its subsets. A port conflict persists in every extension of that prefix. */
static size_t maximal_extension(tr_state *s, const tc_program *prog,
                                const tc_match_list *candidates, const bool *in_seed,
                                bool allow_read_of_taken, const tc_match **wave, size_t seed_size) {
  size_t *chosen_at = xrealloc(NULL, candidates->count * sizeof *chosen_at);
  size_t size = seed_size;
  size_t start = 0;
  for (;;) {
    for (size_t i = start; i < candidates->count; i++) {
      if (in_seed[i]) continue;
      const tc_match *candidate = &candidates->items[i];
      size_t j = 0;
      while (j < size && joint_ports_fit(wave[j], candidate, allow_read_of_taken)) j++;
      if (j < size) continue;
      chosen_at[size] = i;
      wave[size++] = candidate;
    }
    if (size == seed_size || try_bag_firing(s, prog, wave, size, allow_read_of_taken, false))
      break;
    /* Exclude the last added match and reconsider its suffix. */
    start = chosen_at[--size] + 1;
  }
  free(chosen_at);
  return size;
}

static bool commit_maximal_or_sync(tr_state *s, const tc_program *prog,
                                   const tc_match_list *all_struct,
                                   bool allow_read_of_taken, tc_step_delta *delta) {
  if (all_struct->count == 0) return false;
  size_t n = all_struct->count;
  bool *indiv = xrealloc(NULL, n * sizeof *indiv);
  bool *in_wave = xrealloc(NULL, n * sizeof *in_wave);
  const tc_match **wave = xrealloc(NULL, n * sizeof *wave);
  size_t nwave = 0;
  for (size_t i = 0; i < n; i++) {
    const tc_match *mi = &all_struct->items[i];
    indiv[i] = try_bag_firing(s, prog, &mi, 1, false, false);
    in_wave[i] = false;
  }

  /* Phase 1: greedily collect individually admitted matches into a jointly admitted wave. */
  for (size_t i = 0; i < n; i++) {
    if (!indiv[i]) continue;
    wave[nwave] = &all_struct->items[i];
    if (try_bag_firing(s, prog, wave, nwave + 1, allow_read_of_taken, false)) {
      in_wave[i] = true;
      nwave++;
    }
  }

  /* Cheap single-member extensions can establish the seed for the search. */
  if (nwave > 0) {
    bool changed = true;
    while (changed) {
      changed = false;
      for (size_t i = 0; i < n; i++) {
        if (in_wave[i]) continue;
        wave[nwave] = &all_struct->items[i];
        if (try_bag_firing(s, prog, wave, nwave + 1, allow_read_of_taken, false)) {
          in_wave[i] = true;
          nwave++;
          changed = true;
        }
      }
    }
  }

  if (nwave < n)
    nwave = maximal_extension(s, prog, all_struct, in_wave, allow_read_of_taken, wave, nwave);
  bool progressed = nwave > 0 && try_bag_firing_delta(s, prog, wave, nwave, allow_read_of_taken, true, delta);
  free(indiv);
  free(in_wave);
  free(wave);
  return progressed;
}

static bool commit_admitted_step(tr_state *s, const tc_program *prog,
                                 const tc_match_list *matches, tc_step_discipline disc,
                                 tc_step_delta *delta) {
  if (matches->count == 0) return false;
  bool progressed = false;
  switch (disc) {
  case TC_STEP_ONE: {
    const tc_match *m0 = &matches->items[0];
    progressed = try_bag_firing_delta(s, prog, &m0, 1, false, true, delta);
    break;
  }
  case TC_STEP_UNIQUE:
    if (matches->count == 1) {
      const tc_match *m0 = &matches->items[0];
      progressed = try_bag_firing_delta(s, prog, &m0, 1, false, true, delta);
    }
    break;
  case TC_STEP_ROUND: {
    /* Paper/Lean AnnotatedRuns.Round: pairwise Compatible + jointly consistent (Round.joint). */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    size_t nwave = 0;
    for (size_t i = 0; i < matches->count; i++) {
      const tc_match *cand = &matches->items[i];
      bool ok = true;
      for (size_t j = 0; j < nwave; j++) {
        if (!compatible_pair(s, prog, wave[j], cand)) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      wave[nwave] = cand;
      if (try_bag_firing(s, prog, wave, nwave + 1, false, false)) nwave++;
    }
    if (nwave > 0) progressed = try_bag_firing_delta(s, prog, wave, nwave, false, true, delta);
    free(wave);
    break;
  }
  case TC_STEP_BAG: {
    /* Lean JointFirings.Bag.AdmitsOwn: jointly admitted bag of individually admitted matches
     * at entry snapshot s (disjoint takes/reads, entry-snapshot queries, joint solvability). */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    size_t nwave = 0;
    for (size_t i = 0; i < matches->count; i++) {
      wave[nwave] = &matches->items[i];
      if (try_bag_firing(s, prog, wave, nwave + 1, false, false)) nwave++;
    }
    if (nwave > 0) progressed = try_bag_firing_delta(s, prog, wave, nwave, false, true, delta);
    free(wave);
    break;
  }
  case TC_STEP_EVERY: {
    /* Lean JointFirings.Bag.AdmitsEvery: every admitted match of the chosen rule committed at once;
     * never commits a partial clashing subset of a rule's matches. */
    const tc_match **wave = xrealloc(NULL, matches->count * sizeof *wave);
    for (size_t i = 0; i < matches->count && !progressed; ) {
      size_t ridx = matches->items[i].rule_idx;
      size_t nwave = 0;
      while (i < matches->count && matches->items[i].rule_idx == ridx)
        wave[nwave++] = &matches->items[i++];
      if (try_bag_firing_delta(s, prog, wave, nwave, false, true, delta)) progressed = true;
    }
    free(wave);
    break;
  }
  case TC_STEP_SYNCHRONOUS:
  case TC_STEP_MAXIMAL:
    break;
  }
  return progressed;
}

bool tc_step_program(tr_state *s, const tc_program *prog, tc_step_discipline disc,
                     tc_store_mode store_mode) {
  tc_index idx;
  tc_index_build(&idx, s);
  bool progressed = false;
  if (disc == TC_STEP_MAXIMAL || disc == TC_STEP_SYNCHRONOUS) {
    tc_match_list all_struct = {0};
    find_matches_mutable(s, &idx, prog, true, &all_struct);
    progressed = commit_maximal_or_sync(s, prog, &all_struct, disc == TC_STEP_SYNCHRONOUS, NULL);
    tc_match_list_free(&all_struct);
  } else {
    tc_match_list matches = {0};
    find_matches_mutable(s, &idx, prog, false, &matches);
    progressed = commit_admitted_step(s, prog, &matches, disc, NULL);
    tc_match_list_free(&matches);
  }
  tc_index_free(&idx);
  if (progressed && store_mode == TC_STORE_SET) dedup_set_store(s, NULL);
  return progressed;
}

/* ============================================================================================
 * All-incomparable-maximal-groups enumeration (include-first + reachable-set subsumption).
 * Mirrors Lean JointSearch.allMaximalBudgeted 1-to-1.
 * ========================================================================================== */

void tc_outcome_list_free(tc_outcome_list *out) {
  if (!out) return;
  for (size_t i = 0; i < out->count; i++) tr_state_free(out->states[i]);
  free(out->states);
  out->states = NULL;
  out->count = out->cap = 0;
  out->finished = false;
}

typedef struct {
  size_t *idx;
  size_t  len;
} tc_group_rec;

typedef struct {
  tr_state             *work;
  const tc_program     *prog;
  const tc_match_list  *cands;
  bool                  allow_read_of_taken;
  bool                  has_budget;
  uint64_t              budget;
  bool                  has_max_evals;
  uint64_t              max_evals;
  uint64_t              evals;
  bool                  finished;
  size_t               *chosen_idx;
  const tc_match      **chosen_ptr;
  size_t               *reach_buf;
  tc_group_rec         *found;
  size_t                nfound, capfound;
} max_enum_ctx;

static bool group_contains_idx(const tc_group_rec *g, size_t x) {
  for (size_t i = 0; i < g->len; i++)
    if (g->idx[i] == x) return true;
  return false;
}

static bool subsumed_by_found(const max_enum_ctx *mx, const size_t *reach, size_t nreach) {
  for (size_t f = 0; f < mx->nfound; f++) {
    const tc_group_rec *g = &mx->found[f];
    if (g->len < nreach) continue;
    bool sub = true;
    for (size_t i = 0; i < nreach; i++) {
      if (!group_contains_idx(g, reach[i])) {
        sub = false;
        break;
      }
    }
    if (sub) return true;
  }
  return false;
}

static void max_enum_dfs(max_enum_ctx *mx, size_t pos, size_t nchosen) {
  if (!mx->finished) return;
  size_t n = mx->cands->count;
  size_t nreach = 0;
  for (size_t i = 0; i < nchosen; i++) mx->reach_buf[nreach++] = mx->chosen_idx[i];
  for (size_t i = pos; i < n; i++) {
    const tc_match *cand = &mx->cands->items[i];
    bool ok = true;
    for (size_t j = 0; j < nchosen; j++) {
      if (!joint_ports_fit(mx->chosen_ptr[j], cand, mx->allow_read_of_taken)) {
        ok = false;
        break;
      }
    }
    if (ok) mx->reach_buf[nreach++] = i;
  }
  if (subsumed_by_found(mx, mx->reach_buf, nreach)) return;

  if (pos == n) {
    if (nchosen == 0) return;
    if (mx->has_max_evals && mx->evals >= mx->max_evals) {
      mx->finished = false;
      return;
    }
    mx->evals++;
    tr_verdict v = try_bag_firing_verdict(mx->work, mx->prog, mx->chosen_ptr, nchosen,
                                          mx->allow_read_of_taken, false,
                                          mx->has_budget, mx->budget, NULL);
    if (v == TR_BUDGET_EXHAUSTED) {
      mx->finished = false;
      return;
    }
    if (v == TR_ADMITTED) {
      EGROW(mx->found, mx->nfound, mx->capfound);
      mx->found[mx->nfound++] = (tc_group_rec){EDUP(mx->chosen_idx, nchosen), nchosen};
    }
    return;
  }

  const tc_match *cand = &mx->cands->items[pos];
  bool fits = true;
  for (size_t j = 0; j < nchosen; j++) {
    if (!joint_ports_fit(mx->chosen_ptr[j], cand, mx->allow_read_of_taken)) {
      fits = false;
      break;
    }
  }
  if (fits) {
    mx->chosen_idx[nchosen] = pos;
    mx->chosen_ptr[nchosen] = cand;
    max_enum_dfs(mx, pos + 1, nchosen + 1);
    if (!mx->finished) return;
  }
  max_enum_dfs(mx, pos + 1, nchosen);
}

void tc_enumerate_maximal(const tr_state *s, const tc_program *prog,
                          bool allow_read_of_taken, tc_store_mode store_mode,
                          const tc_search_budget *budget, tc_outcome_list *out) {
  out->states = NULL;
  out->count = out->cap = 0;
  out->finished = true;

  tr_state *work = tr_state_clone(s);
  tc_index idx;
  tc_index_build(&idx, work);
  tc_match_list all_struct = {0};
  find_matches_mutable(work, &idx, prog, true, &all_struct);
  tc_index_free(&idx);

  size_t n = all_struct.count;
  if (n > 0) {
    max_enum_ctx mx = {0};
    mx.work = work;
    mx.prog = prog;
    mx.cands = &all_struct;
    mx.allow_read_of_taken = allow_read_of_taken;
    mx.has_budget = budget ? budget->has_budget : false;
    mx.budget = budget ? budget->budget : 0;
    mx.has_max_evals = budget ? budget->has_max_evals : false;
    mx.max_evals = budget ? budget->max_evals : 0;
    mx.finished = true;
    mx.chosen_idx = xrealloc(NULL, n * sizeof *mx.chosen_idx);
    mx.chosen_ptr = xrealloc(NULL, n * sizeof *mx.chosen_ptr);
    mx.reach_buf = xrealloc(NULL, n * sizeof *mx.reach_buf);

    max_enum_dfs(&mx, 0, 0);
    out->finished = mx.finished;

    for (size_t f = 0; f < mx.nfound; f++) {
      const tc_group_rec *g = &mx.found[f];
      for (size_t i = 0; i < g->len; i++) mx.chosen_ptr[i] = &all_struct.items[g->idx[i]];
      tr_state *nxt = tr_state_clone(s);
      tr_verdict v = try_bag_firing_verdict(nxt, prog, mx.chosen_ptr, g->len,
                                            allow_read_of_taken, true,
                                            mx.has_budget, mx.budget, NULL);
      if (v == TR_ADMITTED) {
        if (store_mode == TC_STORE_SET) dedup_set_store(nxt, NULL);
        EGROW(out->states, out->count, out->cap);
        out->states[out->count++] = nxt;
      } else {
        if (v == TR_BUDGET_EXHAUSTED) out->finished = false;
        tr_state_free(nxt);
      }
      free(g->idx);
    }
    free(mx.found);
    free(mx.chosen_idx);
    free(mx.chosen_ptr);
    free(mx.reach_buf);
  }

  tc_match_list_free(&all_struct);
  tr_state_free(work);
}

/* ============================================================================================
 * Incremental occurrence-driven multi-step session (CHR / semi-naive wakeup over tc_index).
 * ========================================================================================== */

typedef struct {
  bool      has_space_guard;
  bool      observes_any_space;
  uint32_t *guard_spaces;
  size_t    nguard_spaces;
  bool      has_frame_dep;
} tc_rule_meta;

struct tc_session {
  tr_state         *s;
  const tc_program *prog;
  tc_index          idx;
  tc_rule_meta     *rmeta;
  tc_match_list     admitted;
  bool              admitted_valid;
  tc_match_list     structural;
  bool              struct_valid;
  uint64_t          last_rev;
  uint32_t          last_nvars;
  uint32_t          last_nnames;
  uint32_t          last_bound;
  size_t            last_apart;
};

static uint32_t count_bound_vars(const tr_state *s) {
  uint32_t n = tr_vars(s), cnt = 0;
  for (uint32_t v = 0; v < n; v++)
    if (tr_bound(s, v)) cnt++;
  return cnt;
}

static bool term_has_var_rec(const tr_ctx *c, tr_term t, int depth) {
  if (depth > 32 || t == TR_NONE) return false;
  switch (tr_term_kind(c, t)) {
  case TR_VAR:
    return true;
  case TR_LAM:
    return term_has_var_rec(c, tr_term_arg(c, t, 0), depth + 1);
  case TR_APP: {
    uint32_t n = tr_term_arity(c, t);
    for (uint32_t i = 0; i < n; i++)
      if (term_has_var_rec(c, tr_term_arg(c, t, i), depth + 1)) return true;
    return false;
  }
  default:
    return false;
  }
}

static void init_rule_meta(tc_session *sess) {
  const tr_ctx *c = tr_state_ctx(sess->s);
  size_t nr = sess->prog->nrules;
  sess->rmeta = nr ? xrealloc(NULL, nr * sizeof *sess->rmeta) : NULL;
  for (size_t i = 0; i < nr; i++) {
    const tc_rule *r = &sess->prog->rules[i];
    tc_rule_meta *rm = &sess->rmeta[i];
    memset(rm, 0, sizeof *rm);
    size_t gcap = 0;
    for (size_t j = 0; j < r->ntakes; j++)
      if (term_has_var_rec(c, r->takes[j].pattern, 0)) rm->has_frame_dep = true;
    for (size_t j = 0; j < r->nreads; j++)
      if (term_has_var_rec(c, r->reads[j].pattern, 0)) rm->has_frame_dep = true;
    for (size_t j = 0; j < r->ntells; j++)
      if (term_has_var_rec(c, r->tells[j].left, 0) || term_has_var_rec(c, r->tells[j].right, 0))
        rm->has_frame_dep = true;
    for (size_t j = 0; j < r->napart; j++)
      if (term_has_var_rec(c, r->apart[j].left, 0) || term_has_var_rec(c, r->apart[j].right, 0))
        rm->has_frame_dep = true;
    for (size_t gi = 0; gi < r->nguards; gi++) {
      const tr_guard *g = &r->guards[gi];
      if (term_has_var_rec(c, g->a, 0) || term_has_var_rec(c, g->b, 0)) rm->has_frame_dep = true;
      switch (g->kind) {
      case TR_G_NONE:
      case TR_G_ANY:
      case TR_G_COUNT:
      case TR_G_COLLECT:
      case TR_G_QUERY:
      case TR_G_AGGREGATE:
      case TR_G_BEST:
      case TR_G_HOST: {
        rm->has_space_guard = true;
        uint32_t gsp = r->guard_exts ? r->guard_exts[gi].space : TR_SPACE_DEFAULT;
        if (g->kind == TR_G_HOST || gsp == TR_SPACE_ANY) {
          rm->observes_any_space = true;
        } else {
          bool dup = false;
          for (size_t k = 0; k < rm->nguard_spaces; k++)
            if (rm->guard_spaces[k] == gsp) dup = true;
          if (!dup) {
            EGROW(rm->guard_spaces, rm->nguard_spaces, gcap);
            rm->guard_spaces[rm->nguard_spaces++] = gsp;
          }
        }
        break;
      }
      case TR_G_EQUAL:
      case TR_G_DIFFERENT:
      case TR_G_LESS:
      case TR_G_LE:
        rm->has_frame_dep = true;
        break;
      }
    }
  }
}

static void session_snapshot_frame_meta(tc_session *sess) {
  sess->last_rev = tr_state_revision(sess->s);
  sess->last_nvars = tr_vars(sess->s);
  sess->last_nnames = tr_names(sess->s);
  sess->last_bound = count_bound_vars(sess->s);
  sess->last_apart = tr_apart_count(sess->s);
}

static void session_full_rebuild(tc_session *sess) {
  tc_index_free(&sess->idx);
  tc_index_build(&sess->idx, sess->s);
  tc_match_list_free(&sess->admitted);
  tc_match_list_free(&sess->structural);
  sess->admitted_valid = false;
  sess->struct_valid = false;
  session_snapshot_frame_meta(sess);
}

tc_session *tc_session_new(tr_state *s, const tc_program *prog) {
  tc_session *sess = xrealloc(NULL, sizeof *sess);
  memset(sess, 0, sizeof *sess);
  sess->s = s;
  sess->prog = prog;
  tc_index_build(&sess->idx, s);
  init_rule_meta(sess);
  session_snapshot_frame_meta(sess);
  return sess;
}

void tc_session_free(tc_session *sess) {
  if (!sess) return;
  if (sess->rmeta) {
    for (size_t i = 0; i < sess->prog->nrules; i++) free(sess->rmeta[i].guard_spaces);
    free(sess->rmeta);
  }
  tc_index_free(&sess->idx);
  tc_match_list_free(&sess->admitted);
  tc_match_list_free(&sess->structural);
  free(sess);
}

static bool delta_touches_space(const tc_step_delta *d, uint32_t gsp) {
  if (gsp == TR_SPACE_ANY) return d->nremoved > 0 || d->nadded > 0;
  for (size_t i = 0; i < d->nremoved; i++)
    if (d->removed_spaces[i] == gsp) return true;
  for (size_t i = 0; i < d->nadded; i++)
    if (d->added_spaces[i] == gsp) return true;
  return false;
}

static bool leg_could_match_occ(const tr_state *s, tc_pat lp, const tc_occ_entry *e) {
  if (!e->alive) return false;
  if (lp.space != TR_SPACE_ANY && lp.space != e->space) return false;
  if (tr_state_has_theory(s)) return true;
  const tr_ctx *c = tr_state_ctx(s);
  tr_term pat = lp.pattern;
  if (tr_term_kind(c, pat) == TR_VAR) pat = tr_resolve(s, pat);
  if (term_top_is_open(c, pat) || term_top_is_open(c, e->label)) return true;
  tr_kind pk = tr_term_kind(c, pat), lk = tr_term_kind(c, e->label);
  if (pk != lk) return false;
  if (pk == TR_APP)
    return tr_term_symbol(c, pat) == tr_term_symbol(c, e->label) &&
           tr_term_arity(c, pat) == tr_term_arity(c, e->label);
  if (pk == TR_LAM) return true;
  return pat == e->label;
}

static bool match_uses_any(const tc_match *m, const tr_occ *ids, size_t nids) {
  for (size_t i = 0; i < m->ntakes; i++)
    if (id_in_arr(ids, nids, m->take_ids[i])) return true;
  for (size_t i = 0; i < m->nreads; i++)
    if (id_in_arr(ids, nids, m->read_ids[i])) return true;
  return false;
}

static void session_update_cache(tc_session *sess, tc_match_list *cache, bool ignore_guards,
                                 const tc_step_delta *d, const bool *rescan_rule,
                                 const uint32_t *live_added_eidx, size_t nlive_added) {
  /* 1. Evict matches referencing removed occurrences or rules scheduled for full rescan. */
  size_t w = 0;
  for (size_t i = 0; i < cache->count; i++) {
    tc_match *m = &cache->items[i];
    if (rescan_rule[m->rule_idx] || match_uses_any(m, d->removed_ids, d->nremoved)) {
      free(m->take_ids);
      free(m->read_ids);
      free(m->made_ids);
      tr_state_free(m->next);
    } else {
      if (w != i) cache->items[w] = *m;
      w++;
    }
  }
  cache->count = w;

  /* 2. Full rescan ONLY for rules whose guards/frame dependencies were affected. */
  for (size_t ri = 0; ri < sess->prog->nrules; ri++) {
    if (!rescan_rule[ri]) continue;
    find_rule_matches_indexed(sess->s, &sess->idx, &sess->prog->rules[ri], ri,
                              ignore_guards, false, SIZE_MAX, 0, cache);
  }

  /* 3. Incremental CHR / semi-naive wakeup ONLY for legs matching newly added occurrences! */
  for (size_t ai = 0; ai < nlive_added; ai++) {
    uint32_t eidx = live_added_eidx[ai];
    const tc_occ_entry *e = &sess->idx.entries[eidx];
    for (size_t ri = 0; ri < sess->prog->nrules; ri++) {
      if (rescan_rule[ri]) continue;
      const tc_rule *r = &sess->prog->rules[ri];
      size_t nlegs = r->ntakes + r->nreads;
      for (size_t leg = 0; leg < nlegs; leg++) {
        if (leg_could_match_occ(sess->s, leg_pat(r, leg), e)) {
          find_rule_matches_indexed(sess->s, &sess->idx, r, ri,
                                    ignore_guards, false, leg, eidx, cache);
        }
      }
    }
  }
  sort_and_dedup_matches(cache);
}

static void session_apply_delta(tc_session *sess, const tc_step_delta *d) {
  uint32_t new_nvars = tr_vars(sess->s);
  uint32_t new_nnames = tr_names(sess->s);
  uint32_t new_bound = count_bound_vars(sess->s);
  size_t new_apart = tr_apart_count(sess->s);
  bool frame_changed = d->wave_had_apart ||
                       new_nvars != sess->last_nvars ||
                       new_bound != sess->last_bound ||
                       new_apart != sess->last_apart;
  if (frame_changed) {
    /* Frame bindings or disequations changed: refresh index (open occurrence labels may have
     * resolved further) and invalidate cached matches cleanly. */
    session_full_rebuild(sess);
    return;
  }
  sess->last_nnames = new_nnames;

  /* Pure multiset delta (-removed_ids, +added_ids): update index in O(|removed| + |added|). */
  for (size_t i = 0; i < d->nremoved; i++) tc_index_remove(&sess->idx, d->removed_ids[i]);
  uint32_t *live_added_eidx = d->nadded ? xrealloc(NULL, d->nadded * sizeof *live_added_eidx) : NULL;
  size_t nlive_added = 0;
  for (size_t i = 0; i < d->nadded; i++) {
    tr_index_occurrence occurrence;
    if (tr_read_index_occurrence(sess->s, d->added_ids[i], &occurrence))
      live_added_eidx[nlive_added++] = tc_index_add_occurrence(&sess->idx, occurrence);
  }

  size_t nr = sess->prog->nrules;
  bool *rescan_adm = nr ? xrealloc(NULL, nr * sizeof *rescan_adm) : NULL;
  bool *rescan_str = nr ? xrealloc(NULL, nr * sizeof *rescan_str) : NULL;
  for (size_t ri = 0; ri < nr; ri++) {
    const tc_rule_meta *rm = &sess->rmeta[ri];
    bool sg_hit = false;
    if (rm->has_space_guard) {
      if (rm->observes_any_space) sg_hit = (d->nremoved > 0 || d->nadded > 0);
      else {
        for (size_t k = 0; k < rm->nguard_spaces; k++)
          if (delta_touches_space(d, rm->guard_spaces[k])) {
            sg_hit = true;
            break;
          }
      }
    }
    rescan_adm[ri] = sg_hit;
    rescan_str[ri] = false;
  }

  if (sess->admitted_valid)
    session_update_cache(sess, &sess->admitted, false, d, rescan_adm, live_added_eidx, nlive_added);
  if (sess->struct_valid)
    session_update_cache(sess, &sess->structural, true, d, rescan_str, live_added_eidx, nlive_added);

  free(live_added_eidx);
  free(rescan_adm);
  free(rescan_str);
  session_snapshot_frame_meta(sess);
}

bool tc_session_step(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode) {
  if (tr_state_revision(sess->s) != sess->last_rev) session_full_rebuild(sess);

  tc_step_delta delta = {0};
  bool progressed = false;
  if (disc == TC_STEP_MAXIMAL || disc == TC_STEP_SYNCHRONOUS) {
    if (!sess->struct_valid) {
      tc_match_list_free(&sess->structural);
      find_matches_mutable(sess->s, &sess->idx, sess->prog, true, &sess->structural);
      sess->struct_valid = true;
    }
    progressed = commit_maximal_or_sync(sess->s, sess->prog, &sess->structural,
                                        disc == TC_STEP_SYNCHRONOUS, &delta);
  } else {
    if (!sess->admitted_valid) {
      tc_match_list_free(&sess->admitted);
      find_matches_mutable(sess->s, &sess->idx, sess->prog, false, &sess->admitted);
      sess->admitted_valid = true;
    }
    progressed = commit_admitted_step(sess->s, sess->prog, &sess->admitted, disc, &delta);
  }
  if (progressed) {
    if (store_mode == TC_STORE_SET) dedup_set_store(sess->s, &delta);
    session_apply_delta(sess, &delta);
  }
  delta_free(&delta);
  return progressed;
}

size_t tc_session_run(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode,
                      size_t max_steps) {
  size_t steps = 0;
  while (steps < max_steps && tc_session_step(sess, disc, store_mode)) steps++;
  return steps;
}

/* ============================================================================================
 * Round serializability & hollow-cube verification.
 * ========================================================================================== */

bool tc_run_seq_cloned(const tr_state *s, const tr_firing *fs, size_t n) {
  tr_state *c = tr_state_clone(s);
  bool ok = (tr_run(c, fs, n) == n);
  tr_state_free(c);
  return ok;
}

bool tc_pairwise_consistent(const tr_state *s, const tr_firing *f1, const tr_firing *f2) {
  tr_firing ab[2] = {*f1, *f2};
  tr_firing ba[2] = {*f2, *f1};
  return tc_run_seq_cloned(s, ab, 2) && tc_run_seq_cloned(s, ba, 2);
}

static bool perm_rec(const tr_state *s, const tr_firing *fs, size_t n,
                     size_t depth, bool *used, tr_firing *cur) {
  if (depth == n) return tc_run_seq_cloned(s, cur, n);
  for (size_t i = 0; i < n; i++) {
    if (used[i]) continue;
    used[i] = true;
    cur[depth] = fs[i];
    if (!perm_rec(s, fs, n, depth + 1, used, cur)) {
      used[i] = false;
      return false;
    }
    used[i] = false;
  }
  return true;
}

bool tc_all_permutations_run(const tr_state *s, const tr_firing *fs, size_t n) {
  if (n == 0) return true;
  bool *used = xrealloc(NULL, n * sizeof *used);
  tr_firing *cur = xrealloc(NULL, n * sizeof *cur);
  memset(used, 0, n * sizeof *used);
  bool ok = perm_rec(s, fs, n, 0, used, cur);
  free(used);
  free(cur);
  return ok;
}

/* ============================================================================================
 * Snapshots & Commit Validation (§2: Advice, Eligibility, Maximality, Exact Ranking).
 * ========================================================================================== */

typedef struct {
  tr_member (*region)(tr_view *view, tr_term label, void *env);
  void *env;
  uint32_t space;
  tr_occ *ids;
  size_t n, cap;
} snap_collect_ctx;

static int snap_collect_host(tr_view *v, void *raw) {
  snap_collect_ctx *sc = (snap_collect_ctx *)raw;
  tr_term lbl = TR_NONE;
  for (tr_occ id = tr_view_next_present(v, 0, &lbl); id; id = tr_view_next_present(v, id, &lbl)) {
    if (sc->region(v, lbl, sc->env) == TR_IN) {
      EGROW(sc->ids, sc->n, sc->cap);
      sc->ids[sc->n++] = id;
    }
  }
  return 1;
}

tc_snapshot *tc_snapshot_take(const tr_state *live, uint32_t space,
                              tr_member (*region)(tr_view *view, tr_term label, void *env),
                              void *env) {
  tc_snapshot *snap = xrealloc(NULL, sizeof *snap);
  memset(snap, 0, sizeof *snap);
  snap->frozen = tr_state_clone(live);
  snap->snapshot_rev = tr_state_revision(live);
  if (region) {
    snap_collect_ctx sc = {region, env, space, NULL, 0, 0};
    tr_guard g = {TR_G_HOST, 0, 0, 0, NULL, NULL, 0, snap_collect_host, &sc};
    tr_firing f = {0, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &g, 1};
    tr_admits(snap->frozen, &f, NULL);
    /* Filter by space if needed */
    tr_occ *filtered = NULL;
    size_t nf = 0, capf = 0;
    for (size_t i = 0; i < sc.n; i++) {
      uint32_t osp = 0;
      if (tr_occ_space(snap->frozen, sc.ids[i], &osp) && (space == TR_SPACE_ANY || osp == space)) {
        EGROW(filtered, nf, capf);
        filtered[nf++] = sc.ids[i];
      }
    }
    free(sc.ids);
    snap->seen_region = filtered;
    snap->nseen_region = nf;
  }
  return snap;
}

void tc_snapshot_free(tc_snapshot *snap) {
  if (!snap) return;
  tr_state_free(snap->frozen);
  free(snap->seen_region);
  free(snap);
}

tr_verdict tc_commit_proposal(tr_state *live, const tc_snapshot *snap,
                              const tc_proposal *prop, tc_commit_contract contract,
                              bool commit) {
  bool add_contract_guard =
      (contract == TC_CONTRACT_MAXIMAL || contract == TC_CONTRACT_EXACT_RANKING);
  size_t nguards = prop->nguards + (add_contract_guard ? 1 : 0);
  tr_guard *gs = nguards ? xrealloc(NULL, nguards * sizeof *gs) : NULL;
  tr_guard_ext *gxs = nguards ? xrealloc(NULL, nguards * sizeof *gxs) : NULL;
  for (size_t i = 0; i < prop->nguards; i++) {
    gs[i] = prop->guards[i];
    if (prop->guard_exts) gxs[i] = prop->guard_exts[i];
    else {
      memset(&gxs[i], 0, sizeof gxs[i]);
      gxs[i].space = prop->space;
    }
  }
  if (contract == TC_CONTRACT_MAXIMAL) {
    tr_guard *g = &gs[prop->nguards];
    tr_guard_ext *gx = &gxs[prop->nguards];
    memset(g, 0, sizeof *g);
    memset(gx, 0, sizeof *gx);
    g->kind = TR_G_BEST;
    g->region = prop->region;
    g->env = prop->env;
    gx->space = prop->space;
    gx->score = prop->score;
    gx->candidate_occ = prop->candidate_occ;
    gx->strict_unique = prop->strict_unique;
  } else if (contract == TC_CONTRACT_EXACT_RANKING) {
    tr_guard *g = &gs[prop->nguards];
    tr_guard_ext *gx = &gxs[prop->nguards];
    memset(g, 0, sizeof *g);
    memset(gx, 0, sizeof *gx);
    g->kind = TR_G_QUERY;
    g->region = prop->region;
    g->seen = snap ? snap->seen_region : NULL;
    g->nseen = snap ? snap->nseen_region : 0;
    g->env = prop->env;
    gx->space = prop->space;
  }
  uint32_t *make_spaces = prop->nmakes ? xrealloc(NULL, prop->nmakes * sizeof *make_spaces) : NULL;
  for (size_t i = 0; i < prop->nmakes; i++) make_spaces[i] = prop->space;
  tr_firing f = {
      prop->locals, prop->fresh, prop->takes, prop->ntakes, prop->reads, prop->nreads,
      prop->makes, prop->nmakes, prop->tells, prop->ntells, prop->apart, prop->napart,
      gs, nguards};
  tr_firing_ext ext = {
      make_spaces, gxs, prop->ask_cut, NULL, NULL, false, 0, 1.0, false, NULL, NULL};
  tr_verdict v = commit ? tr_fire_ext(live, &f, &ext, NULL) : tr_admits_ext(live, &f, &ext, NULL);
  free(gs);
  free(gxs);
  free(make_spaces);
  return v;
}

/* ============================================================================================
 * Stochastic Races, Explicit Random-Source Draws, and Metered Runs (§3).
 * ========================================================================================== */

double tc_compute_race(const tr_state *s, const tc_program *prog, tc_match_list *out) {
  tc_find_matches(s, prog, out);
  double total = 0.0;
  for (size_t i = 0; i < out->count; i++) total += out->items[i].rate;
  if (total > 0.0)
    for (size_t i = 0; i < out->count; i++) out->items[i].prob = out->items[i].rate / total;
  return total;
}

void tc_draw_ledger_free(tc_draw_ledger *l) {
  if (!l) return;
  free(l->source_ids);
  free(l->values);
  l->source_ids = NULL;
  l->values = NULL;
  l->count = l->cap = 0;
}

int64_t tc_draw_source(tc_draw_ledger *l, uint32_t source_id, int64_t sample_value) {
  for (size_t i = 0; i < l->count; i++)
    if (l->source_ids[i] == source_id) return l->values[i];
  EGROW(l->source_ids, l->count, l->cap);
  l->values = xrealloc(l->values, l->cap * sizeof *l->values);
  l->source_ids[l->count] = source_id;
  l->values[l->count] = sample_value;
  l->count++;
  return sample_value;
}

bool tc_metered_run(tr_state *s, const tr_firing *fs, const uint64_t *costs,
                    size_t n, uint64_t purse, uint64_t *spent_out) {
  tr_state *work = tr_state_clone(s);
  uint64_t spent = 0;
  for (size_t i = 0; i < n; i++) {
    uint64_t c = costs ? costs[i] : 1;
    if (spent + c > purse || tr_fire(work, &fs[i], NULL) != TR_ADMITTED) {
      tr_state_free(work);
      return false;
    }
    spent += c;
  }
  /* Commit whole metered run */
  for (size_t i = 0; i < n; i++) tr_fire(s, &fs[i], NULL);
  tr_state_free(work);
  if (spent_out) *spent_out = spent;
  return true;
}

/* ============================================================================================
 * Multi-World Constrained Answer Bags & Caller Reflection (§4 / E8 / E10).
 * ========================================================================================== */

void tc_answer_bag_free(tc_answer_bag *bag) {
  if (!bag) return;
  for (size_t i = 0; i < bag->count; i++) tr_state_free(bag->items[i].world);
  free(bag->items);
  bag->items = NULL;
  bag->count = bag->cap = 0;
}

void tc_collect_answers(const tr_state *s, const tc_rule *r, tr_term answer_template,
                        tc_answer_bag *out) {
  tc_match_list ms = {0};
  tc_find_rule_matches(s, r, 0, &ms);
  for (size_t i = 0; i < ms.count; i++) {
    tr_term ans = TR_NONE;
    if (ms.items[i].nmakes > 0) tr_present(ms.items[i].next, ms.items[i].made_ids[0], &ans);
    else ans = tr_resolve(ms.items[i].next, answer_template);
    EGROW(out->items, out->count, out->cap);
    out->items[out->count++] = (tc_answer){ans, tr_state_clone(ms.items[i].next)};
  }
  tc_match_list_free(&ms);
}

size_t tc_reflect_bag(const tr_state *caller, uint32_t caller_var,
                      const tc_answer_bag *bag, tc_answer_bag *surviving_out) {
  tr_ctx *ctx = tr_state_ctx(caller);
  size_t surviving = 0;
  for (size_t i = 0; i < bag->count; i++) {
    /* Conjoin caller's knowledge with answer world's bindings & disequations. */
    tr_state *merged = tr_state_clone(caller);
    const tr_state *aw = bag->items[i].world;
    uint32_t c_nvars = tr_vars(caller);
    uint32_t a_nvars = tr_vars(aw);
    /* Collect equations from answer world's bindings on shared caller vars + caller_var */
    tr_eq *tells = NULL;
    size_t nt = 0, capt = 0;
    for (uint32_t v = 0; v < c_nvars && v < a_nvars; v++) {
      if (tr_bound(aw, v)) {
        tr_term rhs = tr_resolve(aw, tr_var(ctx, v));
        if (tr_term_kind(ctx, rhs) != TR_VAR || tr_term_index(ctx, rhs) < c_nvars) {
          EGROW(tells, nt, capt);
          tells[nt++] = (tr_eq){tr_var(ctx, v), rhs};
        }
      }
    }
    if (caller_var < c_nvars && caller_var < a_nvars) {
      tr_term rhs = tr_resolve(aw, tr_var(ctx, caller_var));
      EGROW(tells, nt, capt);
      tells[nt++] = (tr_eq){tr_var(ctx, caller_var), rhs};
    }
    /* Collect live disequations from answer world referencing caller vars */
    tr_eq *apart = NULL;
    size_t na = 0, capa = 0;
    size_t nd = tr_diseq_raw_count(aw);
    for (size_t d = 0; d < nd; d++) {
      tr_term dl = TR_NONE, dr = TR_NONE;
      if (tr_diseq_at(aw, d, &dl, &dr)) {
        EGROW(apart, na, capa);
        apart[na++] = (tr_eq){dl, dr};
      }
    }
    tr_firing f = {0, 0, NULL, 0, NULL, 0, NULL, 0, tells, nt, apart, na, NULL, 0};
    if (tr_fire(merged, &f, NULL) == TR_ADMITTED) {
      surviving++;
      if (surviving_out) {
        EGROW(surviving_out->items, surviving_out->count, surviving_out->cap);
        surviving_out->items[surviving_out->count++] =
            (tc_answer){tr_resolve(merged, bag->items[i].term), merged};
        merged = NULL;
      }
    }
    tr_state_free(merged);
    free(tells);
    free(apart);
  }
  return surviving;
}
