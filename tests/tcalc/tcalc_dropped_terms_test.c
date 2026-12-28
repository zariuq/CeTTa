/* Collections among the terms that are newer than a mark, against terms that are written out beside the table. Each term
 * that has to stay is afterwards the term that it was, with the same parts, and whoever makes it again gets it. All others
 * are gone, and can be made again. Full collections between them leave free numbers everywhere. */
#include "tcalc_binder.h"
#include "tcalc_digits.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MOST = 40000, PARTS = 4, ROUNDS = 260 };

typedef struct {
  TcKind kind;
  int64_t value; /* of an integer, an index or an operation */
  char text[24];
  uint32_t count, part[PARTS]; /* their places in the list, before its own */
  TcTerm term;                 /* zero if it is gone */
  bool newer, stays;
} written;

typedef struct {
  TcTermReader reader; /* first */
  uint64_t told;
} listener;

static written list[MOST];
static size_t written_terms;
static uint32_t place[4 * MOST]; /* of an entry in the list, counted from one, by what it says */
static TcTerms *terms;
static bool with_numbers;
static uint32_t digit[3]; /* zero, even, odd in the list */
static uint32_t number[MOST]; /* the entries that the table keeps as numbers */
static size_t numbers;
static uint64_t seed = 20261225;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_dropped_terms_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

/* The term of an entry whose parts are all there. */
static TcTerm build(const written *w) {
  TcTerm parts[PARTS];
  size_t length = strlen(w->text);
  switch (w->kind) {
  case TC_SYMBOL: return tc_symbol(terms, w->text, length);
  case TC_STRING: return tc_string(terms, w->text, length);
  case TC_BIG_INTEGER: return tc_number(terms, w->text, length);
  case TC_INTEGER: return tc_integer(terms, w->value);
  case TC_LOCAL: return tc_local(terms, (uint32_t)w->value);
  case TC_UNKNOWN: return tc_unknown(terms, (uint32_t)w->value);
  case TC_BINDING: return tc_binding(terms, w->value);
  default:
    for (uint32_t i = 0; i < w->count; ++i) parts[i] = list[w->part[i]].term;
    return tc_expression(terms, parts, w->count);
  }
}

static TcTerm make(uint32_t at, bool newer) {
  written *w = &list[at];
  if (w->term) return w->term;
  for (uint32_t i = 0; i < w->count; ++i) make(w->part[i], newer);
  w->term = build(w);
  REQUIRE(w->term);
  w->newer = newer;
  return w->term;
}

static bool same(const written *a, const written *b) {
  return a->kind == b->kind && a->value == b->value && a->count == b->count && !strcmp(a->text, b->text) &&
         !memcmp(a->part, b->part, a->count * sizeof *a->part);
}

/* What is drawn twice is in the list once. */
static uint32_t write(written w, bool newer) {
  uint64_t hash = (uint64_t)w.kind * 31 + (uint64_t)w.value;
  for (const char *c = w.text; *c; ++c) hash = hash * 131 + (uint8_t)*c;
  for (uint32_t i = 0; i < w.count; ++i) hash = (hash + w.part[i]) * UINT64_C(0x9e3779b97f4a7c15);
  size_t slot = (size_t)((hash ^ hash >> 31) % (4 * MOST));
  while (place[slot] && !same(&list[place[slot] - 1], &w)) slot = (slot + 1) % (4 * MOST);
  if (!place[slot]) {
    REQUIRE(written_terms < MOST);
    list[written_terms++] = w;
    place[slot] = (uint32_t)written_terms;
    if (tc_is_number(terms, make(place[slot] - 1, newer))) number[numbers++] = place[slot] - 1;
  }
  make(place[slot] - 1, newer);
  return place[slot] - 1;
}

static uint32_t some_term(void) {
  uint32_t near = written_terms < 200 ? (uint32_t)written_terms : 200;
  return draw(3) ? (uint32_t)written_terms - 1 - draw(near) : draw((uint32_t)written_terms);
}

static written draw_term(void) {
  static const int64_t operations[] = {TC_BINDER_LAMBDA, TC_BINDER_INDEX, TC_BINDER_APPLY, TC_BINDER_NAME};
  written w = {0};
  switch (draw(24)) {
  case 0: w.kind = TC_SYMBOL; break;
  case 1: w.kind = TC_STRING; break;
  case 2: w.kind = TC_BIG_INTEGER; break;
  case 3: w = (written){.kind = TC_INTEGER, .value = draw(5000)}; break;
  case 4: w = (written){.kind = draw(2) ? TC_LOCAL : TC_UNKNOWN, .value = draw(300)}; break;
  case 5: w = (written){.kind = TC_BINDING, .value = operations[draw(4)]}; break;
  default:
    w.kind = TC_EXPRESSION;
    w.count = draw(40) ? 1 + draw(PARTS) : 0;
    for (uint32_t i = 0; i < w.count; ++i) w.part[i] = some_term();
    if (with_numbers && !draw(3)) {
      w.count = 2;
      w.part[0] = digit[1 + draw(2)];
      if (draw(4)) w.part[1] = numbers && draw(8) ? number[numbers - 1 - draw(numbers < 50 ? (uint32_t)numbers : 50)] : digit[0];
    }
    return w;
  }
  if (w.kind == TC_SYMBOL || w.kind == TC_STRING) snprintf(w.text, sizeof w.text, "%.*s", (int)draw(9), "abcdefgh");
  if (w.kind == TC_SYMBOL || (w.kind == TC_STRING && w.text[0])) snprintf(w.text, sizeof w.text, "s%u", draw(4000));
  if (w.kind == TC_BIG_INTEGER) snprintf(w.text, sizeof w.text, "9%09u%09u%03u", draw(1000000000), draw(1000000000), draw(1000));
  return w;
}

static bool is_leaf_without_parts(const written *w) {
  return !w->count && !w->text[0];
}

/* Whether the term is kept as a number, and then without its half. */
static bool is_number(const written *w) { return tc_is_number(terms, w->term); }

/* All that these need, each with its parts. */
static void reach(uint32_t at) {
  written *w = &list[at];
  if (w->stays || !w->term) return;
  w->stays = true;
  for (uint32_t i = 0; i < w->count; ++i) if (!i || !is_number(w)) reach(w->part[i]);
}

typedef struct { const TcTerm *roots; size_t count; bool complete; } wanted;
static size_t retained; /* the table will take so many bytes, by what the last enumeration was told at its end */

static bool keep(TcRetainer *r, const void *data) {
  const wanted *of = data;
  for (size_t i = 0; i < of->count; ++i) if (!tc_retain_term(r, of->roots[i])) return false;
  retained = tc_retained_size(r);
  return of->complete;
}

/* Every term of the list that is there is what is written, and no two of them are one term. */
static void check_all(void) {
  static uint8_t seen[(MOST * 4) / 8];
  size_t there = 0, size = 0;
  memset(seen, 0, sizeof seen);
  for (uint32_t at = 0; at < written_terms; ++at) {
    const written *w = &list[at];
    REQUIRE(!w->term || (w->term < terms->nodes && terms->node[w->term].kind == w->kind));
  }
  for (uint32_t at = 0; at < written_terms; ++at) {
    written *w = &list[at];
    if (!w->term) continue;
    size_t length, before = tc_terms_live(terms);
    TcTerm term = w->term;
    REQUIRE(tc_kind(terms, term) == w->kind);
    if (tc_kind_has_bytes(w->kind)) {
      const char *bytes = tc_bytes(terms, term, &length);
      REQUIRE(length == strlen(w->text) && !memcmp(bytes, w->text, length));
      size += length;
    } else if (w->kind == TC_EXPRESSION) {
      REQUIRE(tc_length(terms, term) == w->count);
      for (uint32_t i = 0; i < w->count; ++i) {
        TcTerm part = tc_item(terms, term, i);
        if (!list[w->part[i]].term && is_number(w)) list[w->part[i]].term = part, list[w->part[i]].newer = true;
        REQUIRE(part == list[w->part[i]].term);
      }
      size += w->count * sizeof(TcTerm);
    }
    REQUIRE(build(w) == term);
    if (!with_numbers) REQUIRE(tc_terms_live(terms) == before);
    REQUIRE(term / 8 < sizeof seen && !(seen[term / 8] >> term % 8 & 1));
    seen[term / 8] |= (uint8_t)(1u << term % 8);
    ++there;
  }
  if (with_numbers) return;
  REQUIRE(tc_terms_live(terms) == there);
  REQUIRE(tc_terms_size(terms) == there * sizeof(TcNode) + size);
}

/* The roots that are drawn one in so many, or none for zero, and what has to stay for them. */
static size_t draw_roots(TcTerm *roots, uint32_t one_in, bool all_of_them) {
  size_t count = 0;
  for (uint32_t at = 0; at < written_terms; ++at) list[at].stays = false;
  for (uint32_t at = 0; at < written_terms; ++at) {
    if (!list[at].term) continue;
    bool older = !all_of_them && !list[at].newer;
    if (older) reach(at);
    else if (one_in && !draw(one_in)) {
      roots[count++] = list[at].term;
      reach(at);
    }
  }
  return count;
}

static void heard(TcTermReader *reader) { ++((listener *)reader)->told; }

static void collections(bool compact) {
  static TcTerm roots[MOST];
  static const uint32_t rates[] = {0, 1, 2, 30, 900};
  static const uint32_t sizes[] = {1, 3, 40, 600, 2500};
  listener ear = {0};
  uint64_t done = 0;
  written_terms = numbers = 0;
  memset(place, 0, sizeof place);
  terms = tc_terms_new_compact(compact);
  REQUIRE(terms);
  tc_add_reader(terms, &ear.reader, heard);
  write((written){.kind = TC_SYMBOL, .text = "first"}, false);
  if (with_numbers) {
    /* the constructors stay also where nobody else needs them */
    TcTermsMark before = tc_terms_mark(terms);
    digit[0] = write((written){.kind = TC_SYMBOL, .text = "zero"}, false);
    digit[1] = write((written){.kind = TC_SYMBOL, .text = "even"}, false);
    digit[2] = write((written){.kind = TC_SYMBOL, .text = "odd"}, false);
    REQUIRE(tc_digits_declare(terms, list[digit[0]].term, list[digit[1]].term, list[digit[2]].term));
    REQUIRE(tc_terms_collect_new(terms, &before, keep, &(wanted){.complete = true}) && ear.told == ++done);
    REQUIRE(tc_terms_size(terms) == retained);
    check_all();
  }
  for (unsigned round = 0; round < ROUNDS && written_terms + 6000 < MOST; ++round) {
    for (uint32_t more = draw(sizes[draw(5)]); more; --more) write(draw_term(), false);
    for (uint32_t at = 0; at < written_terms; ++at) list[at].newer = false;
    TcTermsMark mark = tc_terms_mark(terms);
    wanted of = {.roots = roots};
    for (uint32_t again = 1 + draw(3); again && written_terms + 3000 < MOST; --again) {
      for (uint32_t more = draw(sizes[draw(5)]); more; --more) {
        if (draw(4)) write(draw_term(), true);
        else make(draw((uint32_t)written_terms), true);
      }
      of = (wanted){.roots = roots, .count = draw_roots(roots, rates[draw(5)], false)};
      if (!draw(3)) {
        REQUIRE(!tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == done);
        check_all();
      }
      of.complete = true;
      /* looking at the half of a number has made terms */
      if (with_numbers) of.count = draw_roots(roots, rates[draw(5)], false);
      REQUIRE(tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == ++done && tc_terms_size(terms) == retained);
      for (uint32_t at = 0; at < written_terms; ++at) {
        written *w = &list[at];
        if (w->stays || !w->term) continue;
        w->term = 0;
        if (is_leaf_without_parts(w)) make(at, true); /* the table can still have it */
      }
      check_all();
    }
    if (draw(4)) continue;
    of.count = draw_roots(roots, 1 + draw(6), true);
    for (int i = 0; with_numbers && i < 3; ++i) reach(digit[i]);
    REQUIRE(tc_terms_collect_from(terms, 1, keep, &of) && ear.told == ++done && tc_terms_size(terms) == retained);
    REQUIRE(!tc_terms_collect_new(terms, &mark, keep, &of) && ear.told == done); /* a mark is not good any more after this */
    for (uint32_t at = 0; at < written_terms; ++at) if (!list[at].stays) list[at].term = 0;
    check_all();
  }
  tc_remove_reader(terms, &ear.reader);
  tc_terms_free(terms);
}

/* Reusing discarded binder IDs for ordinary data must not cancel an
 * application. Recreating the real binders must still cancel it. */
static void reused_heads(void) {
  TcTerms *table = tc_terms_new();
  REQUIRE(table);
  TcTerm x = tc_symbol(table, "x", 1);
  TcTermsMark before = tc_terms_mark(table);
  TcTerm quote = tc_binding(table, TC_BINDER_QUOTE), drop = tc_binding(table, TC_BINDER_DROP);
  const wanted none = {.complete = true};
  REQUIRE(tc_terms_collect_new(table, &before, keep, &none));
  TcTerm f = tc_symbol(table, "f", 1), g = tc_symbol(table, "g", 1);
  REQUIRE(f == quote && g == drop);
  TcTerm inner = tc_expression(table, (TcTerm[]){g, x}, 2);
  TcTerm outer = tc_expression(table, (TcTerm[]){f, inner}, 2);
  REQUIRE(outer && outer != x && tc_length(table, outer) == 2);
  REQUIRE(tc_item(table, outer, 0) == f && tc_item(table, outer, 1) == inner);
  TcTerm frozen = tc_binding_form(table, TC_BINDER_QUOTE, &x, 1);
  REQUIRE(frozen && tc_binding_form(table, TC_BINDER_DROP, &frozen, 1) == x);
  tc_terms_free(table);
}

/* A destination can already have issued the source's first serial.
 * The copy keeps sharing and separates both worlds. */
static void transferred_names(void) {
  TcTerms *src = tc_terms_new(), *dst = tc_terms_new();
  REQUIRE(src && dst);
  TcTerm local = tc_issue_name(dst, &dst->issued);
  TcTerm a = tc_issue_name(src, &src->issued);
  TcTerm b = tc_issue_name(src, &src->issued);
  TcTerm pair = tc_expression(src, (TcTerm[]){a, a, b}, 3);
  TcTransfer *copy = tc_transfer_open(src, dst);
  REQUIRE(local && a && b && pair && copy);
  TcTerm image = tc_transfer_term(copy, pair);
  REQUIRE(image && tc_length(dst, image) == 3);
  TcTerm x = tc_item(dst, image, 0), y = tc_item(dst, image, 2);
  REQUIRE(x == tc_item(dst, image, 1) && x == tc_transfer_term(copy, a));
  REQUIRE(tc_kind(dst, x) == TC_ISSUED && tc_kind(dst, y) == TC_ISSUED);
  REQUIRE(x != y && x != local && y != local);
  tc_transfer_close(copy);
  tc_terms_free(src);
  tc_terms_free(dst);
}

/* Structural invariants across nodes, open-addressed slots, freelist and weak parents. */
static void check_pool_invariants(const TcTerms *t) {
  size_t live_seen = 0, recycled_seen = 0;
  for (size_t i = 1; i < t->nodes; ++i) {
    const TcNode *n = t->node + i;
    if (n->kind == TC_RECYCLED_NODE) {
      ++recycled_seen;
      continue;
    }
    ++live_seen;
    if (n->kind == TC_EXPRESSION && (TcTerm)n->value) {
      TcTerm p = tc_expression_parent(n->value);
      REQUIRE(p > 0 && p < t->nodes);
      REQUIRE(p == (TcTerm)i || t->node[p].kind == TC_EXPRESSION);
    }
  }
  REQUIRE(live_seen == t->live);

  /* Verify freelist is acyclic, within bounds, matches recycled_min/max and covers every recycled node. */
  uint8_t *seen_rec = calloc((t->nodes >> 3) + 1, 1);
  REQUIRE(seen_rec);
  size_t chain_len = 0;
  for (TcTerm cur = t->recycled; cur; cur = t->node[cur].start) {
    REQUIRE(cur < t->nodes);
    REQUIRE(t->node[cur].kind == TC_RECYCLED_NODE);
    REQUIRE(!(seen_rec[cur >> 3] & (1u << (cur & 7))));
    seen_rec[cur >> 3] |= (uint8_t)(1u << (cur & 7));
    REQUIRE(!t->recycled_min || cur >= t->recycled_min);
    REQUIRE(cur <= t->recycled_max);
    ++chain_len;
  }
  REQUIRE(chain_len == recycled_seen);
  if (!t->recycled) REQUIRE(t->recycled_min == 0 && t->recycled_max == 0);
  free(seen_rec);

  if (t->compact_index) {
    /* Verify compact 10-way SWAR bucket invariants, sticky-overflow count, and cyclic visibility. */
    REQUIRE(t->buckets && t->bucket_count >= CETTA_MAM_B10_INIT_BUCKETS);
    REQUIRE((t->bucket_count & (t->bucket_count - 1u)) == 0);
    size_t mask = t->bucket_count - 1u, slot_count = 0, sticky_count = 0;
    for (size_t bi = 0; bi < t->bucket_count; ++bi) {
      const CettaMamBucket10 *b = t->buckets + bi;
      REQUIRE(b->count <= CETTA_MAM_B10_SLOTS);
      if (b->pad[0]) ++sticky_count;
      for (uint8_t s = 0; s < b->count; ++s) {
        TcTerm id = b->slot[s];
        REQUIRE(b->tag[s] != 0u);
        REQUIRE(id && id < t->nodes && t->node[id].kind != TC_RECYCLED_NODE);
        ++slot_count;
      }
      for (uint8_t s = b->count; s < CETTA_MAM_B10_SLOTS; ++s)
        REQUIRE(b->tag[s] == 0u && b->slot[s] == 0u);
    }
    REQUIRE(slot_count == t->indexed);
    REQUIRE(sticky_count == t->bucket_overflows);
    /* Every side key must be live and visible along its cyclic sticky-overflow chain. */
    for (size_t k = 0; k < t->extra_keys_len; ++k) {
      TcExtraKey e = t->extra_keys[k];
      REQUIRE(e.id && e.id < t->nodes && t->node[e.id].kind != TC_RECYCLED_NODE);
      uint16_t want = cetta_mam_b10_filter_tag(e.hash);
      size_t bi = cetta_mam_b10_home(e.hash, t->bucket_count);
      bool found = false;
      for (size_t step = 0; step < t->bucket_count; ++step, bi = (bi + 1u) & mask) {
        const CettaMamBucket10 *b = t->buckets + bi;
        uint8_t cnt = 0;
        for (uint32_t m = cetta_mam_b10_match_mask10(b, want, &cnt); m; m &= m - 1u)
          if (b->slot[cetta_mam_b10_ctz10(m)] == e.id) { found = true; break; }
        if (found || !cetta_mam_b10_overflow(b)) break;
      }
      REQUIRE(found);
    }
    /* Every live leaf must be visible along its cyclic sticky-overflow chain. */
    for (size_t id = 1; id < t->nodes; ++id) {
      const TcNode *n = t->node + id;
      if (n->kind == TC_RECYCLED_NODE || n->kind == TC_EXPRESSION) continue;
      uint16_t want = cetta_mam_b10_filter_tag(n->hash);
      size_t bi = cetta_mam_b10_home(n->hash, t->bucket_count);
      bool found = false;
      for (size_t step = 0; step < t->bucket_count; ++step, bi = (bi + 1u) & mask) {
        const CettaMamBucket10 *b = t->buckets + bi;
        uint8_t cnt = 0;
        for (uint32_t m = cetta_mam_b10_match_mask10(b, want, &cnt); m; m &= m - 1u)
          if (b->slot[cetta_mam_b10_ctz10(m)] == (TcTerm)id) { found = true; break; }
        if (found || !cetta_mam_b10_overflow(b)) break;
      }
      REQUIRE(found);
    }
    return;
  }

  /* Verify every slot entry is live, uniquely reachable from its home without crossing an empty slot. */
  size_t mask = t->slots - 1, slot_count = 0;
  for (size_t s = 0; s < t->slots; ++s) {
    uint64_t entry = t->slot[s];
    if (!entry) continue;
    ++slot_count;
    TcTerm id = (TcTerm)entry;
    uint32_t h = (uint32_t)(entry >> 32);
    REQUIRE(id && id < t->nodes && t->node[id].kind != TC_RECYCLED_NODE);
    size_t probe = h & mask;
    bool found = false;
    for (size_t step = 0; step < t->slots; ++step) {
      REQUIRE(t->slot[probe] != 0);
      if (t->slot[probe] == entry) { found = true; break; }
      probe = (probe + 1) & mask;
    }
    REQUIRE(found);
  }
  REQUIRE(slot_count == t->indexed);
}

static bool keep_list(TcRetainer *r, const void *ctx) {
  const wanted *of = ctx;
  for (size_t i = 0; i < of->count; ++i) if (!tc_retain_term(r, of->roots[i])) return false;
  return of->complete;
}

static void find_wrapped_integers(int64_t vals[6], size_t slots) {
  static const size_t targets[6] = {2, 2, 1, 0, 2, 3}; /* slots-2, slots-2, slots-1, 0, slots-2, 1 */
  TcTerms *probe = tc_terms_new_compact(false);
  REQUIRE(probe && probe->slots == slots);
  size_t want_home[6] = {slots - 2, slots - 2, slots - 1, 0, slots - 2, 1};
  bool have[6] = {0};
  int64_t v = 1000;
  size_t got = 0;
  while (got < 6) {
    TcTerm id = tc_integer(probe, v);
    REQUIRE(id);
    size_t home = probe->node[id].hash & (slots - 1);
    for (size_t k = 0; k < 6; ++k) {
      if (!have[k] && home == want_home[k]) {
        have[k] = true;
        vals[k] = v;
        ++got;
        break;
      }
    }
    ++v;
  }
  (void)targets;
  tc_terms_free(probe);
}

static void test_wrapped_hash_clusters(void) {
  int64_t vals[6];
  find_wrapped_integers(vals, 1024);

  /* Case 1: tc_terms_collect_new across wrapped boundary slots-2 -> slots-1 -> 0 -> 1 -> 2 -> 3. */
  TcTerms *t = tc_terms_new_compact(false);
  REQUIRE(t && t->slots == 1024);
  TcTerm base = tc_symbol(t, "base", 4);
  REQUIRE(base);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm ids[6];
  for (int i = 0; i < 6; ++i) { ids[i] = tc_integer(t, vals[i]); REQUIRE(ids[i]); }
  REQUIRE(t->slots == 1024);
  /* Confirm the 6 entries actually wrap across 1023 -> 0. */
  REQUIRE(t->slot[1022] && t->slot[1023] && t->slot[0] && t->slot[1] && t->slot[2] && t->slot[3]);
  TcTerm survivors[3] = {ids[2], ids[3], ids[5]};
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){survivors, 3, true}));
  check_pool_invariants(t);
  REQUIRE(tc_integer(t, vals[2]) == ids[2]);
  REQUIRE(tc_integer(t, vals[3]) == ids[3]);
  REQUIRE(tc_integer(t, vals[5]) == ids[5]);
  for (int i = 0; i < 6; ++i) {
    if (i == 2 || i == 3 || i == 5) continue;
    TcTerm recreated = tc_integer(t, vals[i]);
    REQUIRE(recreated && recreated != ids[2] && recreated != ids[3] && recreated != ids[5]);
  }
  check_pool_invariants(t);
  tc_terms_free(t);

  /* Case 2: tc_terms_collect_append (in-place backward-shift fast path) across wrapped boundary. */
  t = tc_terms_new_compact(false);
  REQUIRE(t && t->slots == 1024);
  base = tc_symbol(t, "base", 4);
  REQUIRE(base);
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&base, 1, true}, &prefix));
  for (int i = 0; i < 6; ++i) { ids[i] = tc_integer(t, vals[i]); REQUIRE(ids[i]); }
  REQUIRE(t->slot[1022] && t->slot[1023] && t->slot[0] && t->slot[1] && t->slot[2] && t->slot[3]);
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){survivors, 3, true}, &prefix));
  check_pool_invariants(t);
  REQUIRE(tc_integer(t, vals[2]) == ids[2]);
  REQUIRE(tc_integer(t, vals[3]) == ids[3]);
  REQUIRE(tc_integer(t, vals[5]) == ids[5]);
  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

static void test_dirty_anchor_self_sentinel_and_reused_mark(void) {
  /* Case 1: tc_terms_collect_new with reused mark and surviving sibling parent in t->slot[]. */
  TcTerms *t = tc_terms_new();
  REQUIRE(t);
  TcTerm s0 = tc_symbol(t, "s0", 2), s1 = tc_symbol(t, "s1", 2);
  TcTerm anchor_items[2] = {s0, s1};
  TcTerm anchor = tc_expression(t, anchor_items, 2);
  REQUIRE(anchor && (TcTerm)t->node[anchor].value == 0);
  /* Activate incremental tracking on this pool via a no-op minor collection. */
  TcTermsMark warm = tc_terms_mark(t);
  REQUIRE(tc_terms_collect_new(t, &warm, keep_list, &(wanted){NULL, 0, true}));
  REQUIRE(t->track_new && !t->dirty_anchor_overflow && !t->reused_overflow);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm p1_items[2] = {anchor, s0}, p2_items[2] = {anchor, s1};
  TcTerm p1 = tc_expression(t, p1_items, 2);
  TcTerm p2 = tc_expression(t, p2_items, 2);
  REQUIRE(p1 && p2 && tc_expression_parent(t->node[anchor].value) == p1 &&
          tc_expression_has_slot(t->node[anchor].value));
  /* First collect keeps both p1 and p2: anchor must remain tracked for reused mark! */
  TcTerm both[2] = {p1, p2};
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){both, 2, true}));
  check_pool_invariants(t);
  REQUIRE(tc_expression_parent(t->node[anchor].value) == p1 &&
          tc_expression_has_slot(t->node[anchor].value));
  /* Second collect with SAME mark drops p1 and keeps p2: anchor must get tombstone+slot bit, p2 must not duplicate! */
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){&p2, 1, true}));
  check_pool_invariants(t);
  REQUIRE((TcTerm)t->node[anchor].value == (anchor | TC_PARENT_HAS_SLOT));
  REQUIRE(tc_expression(t, p2_items, 2) == p2);
  TcTerm p1_again = tc_expression(t, p1_items, 2);
  REQUIRE(p1_again && p1_again != p2);
  check_pool_invariants(t);
  tc_terms_free(t);

  /* Case 2: tc_terms_collect_append in-place path with dead weak parent and surviving sibling parent. */
  t = tc_terms_new();
  REQUIRE(t);
  s0 = tc_symbol(t, "s0", 2); s1 = tc_symbol(t, "s1", 2);
  anchor = tc_expression(t, (TcTerm[2]){s0, s1}, 2);
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&anchor, 1, true}, &prefix));
  p1 = tc_expression(t, (TcTerm[2]){anchor, s0}, 2);
  p2 = tc_expression(t, (TcTerm[2]){anchor, s1}, 2);
  REQUIRE(p1 && p2 && tc_expression_parent(t->node[anchor].value) == p1 &&
          tc_expression_has_slot(t->node[anchor].value));
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&p2, 1, true}, &prefix));
  check_pool_invariants(t);
  REQUIRE((TcTerm)t->node[anchor].value == (anchor | TC_PARENT_HAS_SLOT));
  REQUIRE(tc_expression(t, (TcTerm[2]){anchor, s1}, 2) == p2);
  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

static void test_extra_indexed_fallback(void) {
  TcTerms *t = tc_terms_new_compact(false);
  REQUIRE(t);
  TcTerm keep_sym = tc_symbol(t, "keep", 4);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm drop_sym = tc_symbol(t, "drop", 4);
  REQUIRE(tc_index_term(t, drop_sym, 0xdeadbeefu));
  REQUIRE(t->extra_indexed);
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){NULL, 0, true}));
  check_pool_invariants(t);
  for (size_t s = 0; s < t->slots; ++s)
    REQUIRE((TcTerm)t->slot[s] != drop_sym);

  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&keep_sym, 1, true}, &prefix));
  TcTerm drop2 = tc_symbol(t, "drop2", 5);
  REQUIRE(tc_index_term(t, drop2, 0xcafebabeu));
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){NULL, 0, true}, &prefix));
  check_pool_invariants(t);
  for (size_t s = 0; s < t->slots; ++s)
    REQUIRE((TcTerm)t->slot[s] != drop2);
  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

static void test_low_recycled_and_grow_index(void) {
  TcTerms *t = tc_terms_new_compact(false);
  REQUIRE(t);
  TcTerm kept[2000];
  size_t nkept = 0;
  TcTerm hole1 = 0, hole2 = 0;
  for (int i = 0; i < 2000; ++i) {
    char buf[32];
    int len = snprintf(buf, sizeof buf, "old_%d", i);
    TcTerm s = tc_symbol(t, buf, (size_t)len);
    REQUIRE(s);
    if (i == 5) hole1 = s;
    else if (i == 6) hole2 = s;
    else kept[nkept++] = s;
  }
  REQUIRE(hole1 && hole2);
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){kept, nkept, true}));
  check_pool_invariants(t);
  REQUIRE(t->recycled == hole1 && t->recycled_min == hole1 && t->recycled_max == hole2);

  /* Repeated minor collections popping the pinned low holes + growing t->slots mid-mark. */
  size_t initial_slots = t->slots;
  for (int round = 0; round < 16; ++round) {
    TcTermsMark m = tc_terms_mark(t);
    size_t burst = (round == 5) ? initial_slots : 12;
    TcTerm survivor = 0;
    for (size_t k = 0; k < burst; ++k) {
      char buf[48];
      int len = snprintf(buf, sizeof buf, "tmp_%d_%zu", round, k);
      TcTerm s = tc_symbol(t, buf, (size_t)len);
      TcTerm e = tc_expression(t, (TcTerm[2]){kept[k % nkept], s}, 2);
      REQUIRE(e);
      if (k == burst - 1) survivor = e;
    }
    if (round == 5) REQUIRE(t->slots > initial_slots);
    REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){&survivor, 1, true}));
    check_pool_invariants(t);
  }
  tc_terms_free(t);
}

static void test_overflow_fallback_and_recovery(void) {
  TcTerms *t = tc_terms_new();
  REQUIRE(t);
  TcTerm tag = tc_symbol(t, "tag", 3);
  TcTerm anchors[300];
  for (int i = 0; i < 300; ++i) {
    TcTerm iv = tc_integer(t, i);
    anchors[i] = tc_expression(t, (TcTerm[2]){tag, iv}, 2);
    REQUIRE(anchors[i]);
  }
  /* Also create 200 holes via full collect so popping them triggers reused_overflow. */
  TcTerm drop_seeds[200];
  for (int i = 0; i < 200; ++i) {
    char buf[32];
    int len = snprintf(buf, sizeof buf, "hole_%d", i);
    drop_seeds[i] = tc_symbol(t, buf, (size_t)len);
    REQUIRE(drop_seeds[i]);
  }
  (void)drop_seeds;
  TcTerm keep_base[301];
  keep_base[0] = tag;
  for (int i = 0; i < 300; ++i) keep_base[i + 1] = anchors[i];
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep_base, 301, true}));
  /* Create a high survivor so the 200 holes stay below t->nodes on t->recycled. */
  TcTerm high_sym = tc_symbol(t, "high", 4);
  for (int i = 0; i < 200; ++i) {
    char buf[32];
    int len = snprintf(buf, sizeof buf, "pad_%d", i);
    REQUIRE(tc_symbol(t, buf, (size_t)len));
  }
  TcTerm cap_sym = tc_symbol(t, "cap", 3);
  TcTerm keep2[302];
  for (int i = 0; i < 301; ++i) keep2[i] = keep_base[i];
  keep2[301] = cap_sym;
  (void)high_sym;
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep2, 302, true}));
  check_pool_invariants(t);
  /* Activate incremental tracking on this pool before exercising overflow limits. */
  TcTermsMark warm = tc_terms_mark(t);
  REQUIRE(tc_terms_collect_new(t, &warm, keep_list, &(wanted){NULL, 0, true}));
  REQUIRE(t->track_new && !t->dirty_anchor_overflow && !t->reused_overflow);

  TcTermsMark m = tc_terms_mark(t);
  /* Pop >= 200 recycled slots and write >= 250 dirty anchors to force BOTH overflow flags! */
  TcTerm parents[300];
  for (int i = 0; i < 300; ++i) {
    parents[i] = tc_expression(t, (TcTerm[2]){anchors[i], tag}, 2);
    REQUIRE(parents[i]);
  }
  REQUIRE(t->dirty_anchor_overflow);
  REQUIRE(t->reused_overflow);
  /* Collect 1 (reused mark): keep only parents[0..1], drop the rest -> must recover cleanly! */
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){parents, 2, true}));
  check_pool_invariants(t);
  REQUIRE(!t->dirty_anchor_overflow);
  REQUIRE(!t->reused_overflow);
  /* Collect 2 (SAME mark): now drop parents[0..1] too! With no slot siblings, anchors vacate to 0. */
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){NULL, 0, true}));
  check_pool_invariants(t);
  REQUIRE((TcTerm)t->node[anchors[0]].value == 0u);
  REQUIRE((TcTerm)t->node[anchors[1]].value == 0u);
  tc_terms_free(t);
}

static void test_append_table_shrink_fallback(void) {
  TcTerms *t = tc_terms_new_compact(false);
  REQUIRE(t);
  TcTerm root = tc_symbol(t, "root", 4);
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&root, 1, true}, &prefix));
  for (int i = 0; i < 3000; ++i) {
    char buf[32];
    int len = snprintf(buf, sizeof buf, "bulk_%d", i);
    REQUIRE(tc_symbol(t, buf, (size_t)len));
  }
  REQUIRE(t->slots >= 4096);
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){NULL, 0, true}, &prefix));
  check_pool_invariants(t);
  REQUIRE(t->slots == 1024);
  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

/* Characterize the documented tcalc_pool.h contract for length-0 nodes (scalars and
 * empty expressions) allocated into low recycled IDs (< mark->nodes): tc_terms_collect_new
 * conservatively retains them, tc_terms_collect_from reclaims them cleanly, and a live
 * TcBinder never returns a stale cached answer for those reused low IDs across either. */
static void test_low_recycled_scalar_and_empty_retention_no_stale_binder(void) {
  TcTerms *t = tc_terms_new();
  REQUIRE(t);
  TcBinder *binder = tc_binder_new(t);
  REQUIRE(binder);

  TcTerm f = tc_symbol(t, "f", 1);
  TcTerm arg = tc_symbol(t, "arg", 3);
  TcTerm zero = tc_integer(t, 0);
  TcTerm idx0 = tc_binding_form(t, TC_BINDER_INDEX, &zero, 1);
  REQUIRE(f && arg && idx0);

  /* Allocate two low open expressions, then a higher survivor so their IDs stay below t->nodes. */
  TcTerm open1 = tc_expression(t, (TcTerm[2]){f, idx0}, 2);
  TcTerm open2 = tc_expression(t, (TcTerm[3]){f, idx0, arg}, 3);
  TcTerm high = tc_symbol(t, "high_survivor", 13);
  REQUIRE(open1 && open2 && high && open1 < high && open2 < high);

  /* Populate TcBinder caches on open1 and open2 (warm tuple_requests >= 16 first). */
  for (int i = 0; i < 20; ++i) {
    TcTerm v = tc_integer(t, 100 + i);
    REQUIRE(tc_binder_substitute(binder, open1, v) == tc_expression(t, (TcTerm[2]){f, v}, 2));
  }
  REQUIRE(tc_binder_substitute(binder, open1, arg) == tc_expression(t, (TcTerm[2]){f, arg}, 2));
  REQUIRE(tc_binder_shift(binder, open1, 1));
  uint32_t arity = 0;
  REQUIRE(tc_binder_spine(binder, f, open1, &arity) == idx0 && arity == 1);
  TcTerm pair_args[2] = {arg, f};
  REQUIRE(tc_binder_instantiate(binder, open2, pair_args, 2) == tc_expression(t, (TcTerm[3]){f, f, arg}, 3));

  /* Drop open1 and open2 while retaining high so open1 and open2 sit on t->recycled < t->nodes. */
  TcTerm base_keep[5] = {f, arg, zero, idx0, high};
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){base_keep, 5, true}));
  check_pool_invariants(t);
  REQUIRE(t->node[open1].kind == TC_RECYCLED_NODE && t->node[open2].kind == TC_RECYCLED_NODE);

  /* Activate incremental tracking via a warm minor collection. */
  TcTermsMark warm = tc_terms_mark(t);
  REQUIRE(tc_terms_collect_new(t, &warm, keep_list, &(wanted){NULL, 0, true}));
  REQUIRE(t->track_new);

  /* Take mark, then allocate a fresh scalar and a fresh empty expression into the two low holes. */
  TcTermsMark mark = tc_terms_mark(t);
  REQUIRE(open1 < mark.nodes && open2 < mark.nodes);
  TcTerm fresh_scalar = tc_integer(t, 987654321);
  TcTerm fresh_empty = tc_expression(t, NULL, 0);
  REQUIRE((fresh_scalar == open1 && fresh_empty == open2) ||
          (fresh_scalar == open2 && fresh_empty == open1));

  /* Drop everything new via tc_terms_collect_new: length-0 low recycled nodes are conservatively
   * retained per tcalc_pool.h, pool invariants hold, and TcBinder must NEVER return stale hits! */
  REQUIRE(tc_terms_collect_new(t, &mark, keep_list, &(wanted){NULL, 0, true}));
  check_pool_invariants(t);
  REQUIRE(t->node[fresh_scalar].kind == TC_INTEGER && tc_integer(t, 987654321) == fresh_scalar);
  REQUIRE(t->node[fresh_empty].kind == TC_EXPRESSION && tc_length(t, fresh_empty) == 0 &&
          tc_expression(t, NULL, 0) == fresh_empty);
  REQUIRE(tc_binder_substitute(binder, fresh_scalar, arg) == fresh_scalar);
  REQUIRE(tc_binder_shift(binder, fresh_scalar, 1) == fresh_scalar);
  REQUIRE(tc_binder_spine(binder, f, fresh_scalar, &arity) == fresh_scalar && arity == 0);
  REQUIRE(tc_binder_instantiate(binder, fresh_empty, pair_args, 2) == fresh_empty);

  /* Full tc_terms_collect_from reclaims both length-0 low nodes cleanly, and reallocating
   * different open expressions at the same low IDs produces fresh binder answers. */
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){base_keep, 5, true}));
  check_pool_invariants(t);
  REQUIRE(t->node[fresh_scalar].kind == TC_RECYCLED_NODE && t->node[fresh_empty].kind == TC_RECYCLED_NODE);
  TcTerm reopened1 = tc_expression(t, (TcTerm[3]){f, arg, idx0}, 3);
  TcTerm reopened2 = tc_expression(t, (TcTerm[2]){arg, idx0}, 2);
  REQUIRE((reopened1 == fresh_scalar && reopened2 == fresh_empty) ||
          (reopened1 == fresh_empty && reopened2 == fresh_scalar));
  REQUIRE(tc_binder_substitute(binder, reopened1, arg) == tc_expression(t, (TcTerm[3]){f, arg, arg}, 3));
  REQUIRE(tc_binder_substitute(binder, reopened2, f) == tc_expression(t, (TcTerm[2]){arg, f}, 2));

  tc_binder_free(binder);
  tc_terms_free(t);
}

static uint32_t test_hash_mix(uint32_t h, uint64_t v) {
  v ^= v >> 33;
  v *= UINT64_C(0xff51afd7ed558ccd);
  v ^= v >> 33;
  return (h ^ (uint32_t)v ^ (uint32_t)(v >> 32)) * 16777619u;
}

static uint32_t test_int_hash(int64_t v) {
  return test_hash_mix(test_hash_mix((uint32_t)TC_INTEGER, (uint64_t)v), 0u);
}

/* Find N distinct integers hashing to a given compact bucket home (for bucket_count). */
static void find_compact_bucket_ints(size_t bucket_count, size_t want_home, int64_t *out, size_t n) {
  size_t got = 0;
  for (int64_t v = 10000; got < n; ++v) {
    if (cetta_mam_b10_home(test_int_hash(v), bucket_count) == want_home)
      out[got++] = v;
  }
}

/* 1. Early hole in a sticky bucket with a live later overflowed hit, plus hole refill
 *    without duplication (covering vacancy-is-not-absence for both leaf interning and
 *    compound expression interning, and confirming lookup vs fresh insertion). */
static void test_compact_early_hole_live_later_hit(void) {
  int64_t vals[13];
  find_compact_bucket_ints(CETTA_MAM_B10_INIT_BUCKETS, 5, vals, 13);
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t && t->compact_index && t->bucket_count == CETTA_MAM_B10_INIT_BUCKETS);
  TcTerm base = tc_symbol(t, "base", 4);
  REQUIRE(base);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm ids[12];
  for (size_t i = 0; i < 12; ++i) { ids[i] = tc_integer(t, vals[i]); REQUIRE(ids[i]); }
  REQUIRE(t->buckets[5].count == CETTA_MAM_B10_SLOTS && t->buckets[5].pad[0] == 1u);
  REQUIRE(t->buckets[6].count >= 2u);
  check_pool_invariants(t);

  /* Drop vals[3] (inside bucket 5) while keeping all others, including vals[10..11] in bucket 6. */
  TcTerm keep_ids[11];
  size_t nk = 0;
  for (size_t i = 0; i < 12; ++i) if (i != 3) keep_ids[nk++] = ids[i];
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){keep_ids, nk, true}));
  check_pool_invariants(t);
  REQUIRE(t->buckets[5].count == CETTA_MAM_B10_SLOTS - 1u && t->buckets[5].pad[0] == 1u);
  size_t indexed_before = t->indexed, live_before = t->live;

  /* Lookup / re-intern of overflowed entries in bucket 6 MUST scan past bucket 5's vacancy,
   * return the existing IDs, and NOT insert duplicates into bucket 5's hole. */
  REQUIRE(tc_integer(t, vals[10]) == ids[10]);
  REQUIRE(tc_integer(t, vals[11]) == ids[11]);
  REQUIRE(t->buckets[5].count == CETTA_MAM_B10_SLOTS - 1u);
  REQUIRE(t->indexed == indexed_before && t->live == live_before);

  /* Inserting fresh vals[12] with the same home completes the full search, confirms absence,
   * and refills bucket 5's hole without duplicating bucket 6 entries. */
  TcTerm id12 = tc_integer(t, vals[12]);
  REQUIRE(id12 && id12 != ids[10] && id12 != ids[11]);
  REQUIRE(t->buckets[5].count == CETTA_MAM_B10_SLOTS);
  REQUIRE(t->indexed == indexed_before + 1u && t->live == live_before + 1u);
  REQUIRE(tc_integer(t, vals[10]) == ids[10] && tc_integer(t, vals[11]) == ids[11] && tc_integer(t, vals[12]) == id12);
  check_pool_invariants(t);
  tc_terms_free(t);

  /* Compound expression path (indexed_items): same early-hole vacancy-is-not-absence check. */
  t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm leaves[80];
  for (int i = 0; i < 80; ++i) { leaves[i] = tc_integer(t, 1000 + i); REQUIRE(leaves[i]); }
  REQUIRE(t->bucket_count == CETTA_MAM_B10_INIT_BUCKETS);
  size_t target_b = CETTA_MAM_B10_INIT_BUCKETS;
  for (size_t bi = 0; bi < CETTA_MAM_B10_INIT_BUCKETS; ++bi) {
    if (t->buckets[bi].count == 0) { target_b = bi; break; }
  }
  REQUIRE(target_b < CETTA_MAM_B10_INIT_BUCKETS);
  /* Pick 13 distinct leaf pairs (leaves[i], leaves[j]) hashing to empty bucket target_b. */
  TcTerm pairs[13][2];
  size_t got = 0;
  for (int i = 0; i < 80 && got < 13; ++i) {
    for (int j = 0; j < 80 && got < 13; ++j) {
      TcTerm pair[2] = {leaves[i], leaves[j]};
      if (cetta_mam_b10_home(tc_items_hash(pair, 2), CETTA_MAM_B10_INIT_BUCKETS) == target_b) {
        pairs[got][0] = pair[0];
        pairs[got][1] = pair[1];
        ++got;
      }
    }
  }
  REQUIRE(got == 13);
  TcTermsMark me = tc_terms_mark(t);
  TcTerm exprs[12];
  for (size_t i = 0; i < 12; ++i) {
    exprs[i] = tc_expression(t, pairs[i], 2);
    REQUIRE(exprs[i]);
  }
  REQUIRE(t->buckets[target_b].count == CETTA_MAM_B10_SLOTS && t->buckets[target_b].pad[0] == 1u);
  check_pool_invariants(t);
  TcTerm keep_e[11];
  size_t nke = 0;
  for (size_t i = 0; i < 12; ++i) if (i != 2) keep_e[nke++] = exprs[i];
  REQUIRE(tc_terms_collect_new(t, &me, keep_list, &(wanted){keep_e, nke, true}));
  check_pool_invariants(t);
  REQUIRE(t->buckets[target_b].count == CETTA_MAM_B10_SLOTS - 1u && t->buckets[target_b].pad[0] == 1u);
  size_t e_idx_before = t->indexed, e_live_before = t->live;
  /* Existing overflowed expressions must be found past target_b's vacancy without filling the hole. */
  REQUIRE(tc_expression(t, pairs[10], 2) == exprs[10]);
  REQUIRE(tc_expression(t, pairs[11], 2) == exprs[11]);
  REQUIRE(t->buckets[target_b].count == CETTA_MAM_B10_SLOTS - 1u);
  REQUIRE(t->indexed == e_idx_before && t->live == e_live_before);
  /* Fresh expression refills target_b's hole without duplicating overflowed expressions. */
  TcTerm e12 = tc_expression(t, pairs[12], 2);
  REQUIRE(e12 && e12 != exprs[10] && e12 != exprs[11]);
  REQUIRE(t->buckets[target_b].count == CETTA_MAM_B10_SLOTS);
  REQUIRE(tc_expression(t, pairs[10], 2) == exprs[10]);
  REQUIRE(tc_expression(t, pairs[11], 2) == exprs[11]);
  check_pool_invariants(t);
  tc_terms_free(t);
}

/* 2. Wraparound cluster spanning buckets[B - 1] -> buckets[0] -> buckets[1]. */
static void test_compact_wraparound_cluster(void) {
  int64_t vals[23];
  find_compact_bucket_ints(CETTA_MAM_B10_INIT_BUCKETS, CETTA_MAM_B10_INIT_BUCKETS - 1u, vals, 23);
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm base = tc_symbol(t, "base", 4);
  REQUIRE(base);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm ids[23];
  for (size_t i = 0; i < 23; ++i) { ids[i] = tc_integer(t, vals[i]); REQUIRE(ids[i]); }
  REQUIRE(t->buckets[CETTA_MAM_B10_INIT_BUCKETS - 1u].pad[0] == 1u && t->buckets[0].pad[0] == 1u);
  check_pool_invariants(t);

  /* Keep a sparse subset spanning buckets B-1, 0, and 1 under tc_terms_collect_new. */
  TcTerm keep_sub[6] = {ids[0], ids[9], ids[10], ids[19], ids[20], ids[22]};
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){keep_sub, 6, true}));
  check_pool_invariants(t);
  for (size_t k = 0; k < 6; ++k) {
    size_t idx = (size_t[]){0, 9, 10, 19, 20, 22}[k];
    REQUIRE(tc_integer(t, vals[idx]) == ids[idx]);
  }
  tc_terms_free(t);

  /* Also verify wraparound cluster under tc_terms_collect_append. */
  t = tc_terms_new_compact(true);
  base = tc_symbol(t, "base", 4);
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&base, 1, true}, &prefix));
  for (size_t i = 0; i < 23; ++i) { ids[i] = tc_integer(t, vals[i]); REQUIRE(ids[i]); }
  REQUIRE(t->buckets[CETTA_MAM_B10_INIT_BUCKETS - 1u].pad[0] == 1u && t->buckets[0].pad[0] == 1u);
  TcTerm keep_app[4] = {ids[1], ids[11], ids[21], ids[22]};
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){keep_app, 4, true}, &prefix));
  check_pool_invariants(t);
  REQUIRE(tc_integer(t, vals[1]) == ids[1] && tc_integer(t, vals[22]) == ids[22]);
  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

/* 3. All-sticky flags after churn: finite probe bound on 100%-sticky table + automatic repack. */
static void test_compact_all_sticky_churn_bound_and_repack(void) {
  /* Part A: direct CettaMamCompactIndex termination when ALL B buckets have pad[0] == 1. */
  CettaMamBucket10 raw[16];
  memset(raw, 0, sizeof raw);
  size_t ov = 0;
  for (size_t bi = 0; bi < 16; ++bi) cetta_mam_b10_mark_overflow(&raw[bi], &ov);
  REQUIRE(ov == 16);
  REQUIRE(cetta_mam_b10_insert_raw(raw, 16, &ov, 7u, 42u));
  /* Absent key must terminate cleanly in <= 16 steps without looping. */
  REQUIRE(!cetta_mam_b10_remove(raw, 16, 7u, 99u));
  REQUIRE(!cetta_mam_b10_remove(raw, 16, 0u, 99u));
  /* Present key is found and removed cleanly. */
  REQUIRE(cetta_mam_b10_remove(raw, 16, 7u, 42u));
  REQUIRE(!cetta_mam_b10_remove(raw, 16, 7u, 42u));

  /* Part B: churn TcTerms compact index until sticky overflows trigger automatic repack. */
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t && t->bucket_count == CETTA_MAM_B10_INIT_BUCKETS);
  TcTerm keep_anchor = tc_symbol(t, "keep_anchor", 11);
  REQUIRE(keep_anchor);
  /* Mark 64 buckets sticky by inserting bursts and dropping them; repack resets overflows. */
  for (size_t b = 0; b < 68; ++b) {
    int64_t burst[11];
    find_compact_bucket_ints(CETTA_MAM_B10_INIT_BUCKETS, b, burst, 11);
    TcTermsMark m = tc_terms_mark(t);
    for (size_t k = 0; k < 11; ++k) REQUIRE(tc_integer(t, burst[k]));
    /* Drop all 11 (keeping keep_anchor older than mark) so bucket b stays sticky while empty. */
    REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){NULL, 0, true}));
    check_pool_invariants(t);
  }
  /* One more insert triggers automatic repack when bucket_overflows >= bucket_count / 2. */
  TcTerm post = tc_integer(t, 777777);
  REQUIRE(post && tc_integer(t, 777777) == post);
  REQUIRE(t->bucket_overflows < t->bucket_count / 2u);
  check_pool_invariants(t);
  tc_terms_free(t);
}

/* 4. Equal (home, filter_tag) collisions with distinct full keys. */
static void test_compact_equal_tags_distinct_keys(void) {
  uint32_t h0 = test_int_hash(42);
  size_t want_home = cetta_mam_b10_home(h0, CETTA_MAM_B10_INIT_BUCKETS);
  uint16_t want_tag = cetta_mam_b10_filter_tag(h0);
  int64_t colliding[3] = {42, 0, 0};
  size_t found = 1;
  for (int64_t v = 43; found < 3 && v < 40000000; ++v) {
    uint32_t hv = test_int_hash(v);
    if (cetta_mam_b10_home(hv, CETTA_MAM_B10_INIT_BUCKETS) == want_home &&
        cetta_mam_b10_filter_tag(hv) == want_tag) {
      colliding[found++] = v;
    }
  }
  REQUIRE(found == 3);

  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm base = tc_symbol(t, "base", 4);
  REQUIRE(base);
  TcTermsMark m = tc_terms_mark(t);
  TcTerm k0 = tc_integer(t, colliding[0]);
  TcTerm k1 = tc_integer(t, colliding[1]);
  TcTerm k2 = tc_integer(t, colliding[2]);
  REQUIRE(k0 && k1 && k2 && k0 != k1 && k1 != k2 && k0 != k2);
  REQUIRE(cetta_mam_b10_home(t->node[k0].hash, CETTA_MAM_B10_INIT_BUCKETS) == want_home);
  REQUIRE(cetta_mam_b10_home(t->node[k1].hash, CETTA_MAM_B10_INIT_BUCKETS) == want_home);
  REQUIRE(cetta_mam_b10_home(t->node[k2].hash, CETTA_MAM_B10_INIT_BUCKETS) == want_home);
  REQUIRE(cetta_mam_b10_filter_tag(t->node[k0].hash) == want_tag);
  REQUIRE(cetta_mam_b10_filter_tag(t->node[k1].hash) == want_tag);
  REQUIRE(cetta_mam_b10_filter_tag(t->node[k2].hash) == want_tag);
  REQUIRE(tc_integer(t, colliding[0]) == k0);
  REQUIRE(tc_integer(t, colliding[1]) == k1);
  REQUIRE(tc_integer(t, colliding[2]) == k2);
  check_pool_invariants(t);

  /* Drop only k1: k0 and k2 with identical (home, filter_tag) must survive unaffected. */
  TcTerm keep2[2] = {k0, k2};
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){keep2, 2, true}));
  check_pool_invariants(t);
  REQUIRE(tc_integer(t, colliding[0]) == k0 && tc_integer(t, colliding[2]) == k2);
  TcTerm k1_new = tc_integer(t, colliding[1]);
  REQUIRE(k1_new && k1_new != k0 && k1_new != k2);
  check_pool_invariants(t);
  tc_terms_free(t);
}

/* 5. Side-key growth and recycle including real digit twins (both anchor- and bucket-indexed) and hash == 0. */
static void test_compact_side_keys_digit_twins_and_zero_hash(void) {
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm zero = tc_symbol(t, "zero", 4);
  TcTerm even = tc_symbol(t, "even", 4);
  TcTerm odd = tc_symbol(t, "odd", 3);
  TcTerm sym = tc_symbol(t, "side_sym", 8);
  REQUIRE(zero && even && odd && sym);

  /* Create pre-declaration digit expressions:
   *   n1 = (odd zero) -> anchor-indexed digit twin
   *   n2 = (even n1)  -> anchor-indexed digit twin
   *   n3 = (odd n1)   -> bucket-indexed sibling digit twin (appears twice in buckets after adopt!) */
  TcTerm n1 = tc_expression(t, (TcTerm[2]){odd, zero}, 2);
  TcTerm n2 = tc_expression(t, (TcTerm[2]){even, n1}, 2);
  TcTerm n3 = tc_expression(t, (TcTerm[2]){odd, n1}, 2);
  REQUIRE(n1 && n2 && n3);

  /* Adopt them as numbers: tcalc_digits.c registers secondary digit hashes via tc_index_term. */
  REQUIRE(tc_digits_declare(t, zero, even, odd));
  REQUIRE(tc_is_number(t, n1) && tc_is_number(t, n2) && tc_is_number(t, n3));
  REQUIRE(t->extra_keys_len >= 3);

  /* Also add explicit custom side keys including hash == 0 and duplicate-id second hash. */
  REQUIRE(tc_index_term(t, sym, 0u));
  REQUIRE(tc_index_term(t, sym, 0xdeadbeefu));
  /* Also create a fresh tc_add_number number after declaration. */
  TcTerm n6 = tc_expression(t, (TcTerm[2]){even, n3}, 2);
  REQUIRE(n6 && tc_is_number(t, n6));
  check_pool_invariants(t);

  /* Grow buckets past 128 -> 256 -> 512 with live digit twins and hash == 0 side keys. */
  TcTermsMark m = tc_terms_mark(t);
  for (int i = 0; i < 2200; ++i) REQUIRE(tc_integer(t, 50000 + i));
  REQUIRE(t->bucket_count >= 512);
  check_pool_invariants(t);
  /* Trigger explicit repack too. */
  REQUIRE(tc_compact_rehash(t, t->bucket_count));
  check_pool_invariants(t);

  /* Verify digit twins, tc_add_number, and ordinary lookup all agree after growth + repack. */
  REQUIRE(tc_expression(t, (TcTerm[2]){odd, zero}, 2) == n1);
  REQUIRE(tc_expression(t, (TcTerm[2]){even, n1}, 2) == n2);
  REQUIRE(tc_expression(t, (TcTerm[2]){odd, n1}, 2) == n3);
  REQUIRE(tc_expression(t, (TcTerm[2]){even, n3}, 2) == n6);
  REQUIRE(tc_symbol(t, "side_sym", 8) == sym);

  /* Drop temporary integers via tc_terms_collect_new while keeping digit twins & sym. */
  REQUIRE(tc_terms_collect_new(t, &m, keep_list, &(wanted){NULL, 0, true}));
  check_pool_invariants(t);
  REQUIRE(tc_expression(t, (TcTerm[2]){odd, n1}, 2) == n3);

  /* Full collect dropping sym, n2, n3, n6 (keeping only digit constructors): side keys must recycle cleanly. */
  TcTerm keep_min[3] = {zero, even, odd};
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep_min, 3, true}));
  check_pool_invariants(t);
  REQUIRE(t->extra_keys_len == 0 && !t->extra_indexed);
  tc_terms_free(t);
}

/* 6. Interrupted resize / repack preserves the previous bucket table and side keys untouched. */
static void test_compact_interrupted_resize_preserves_old_table(void) {
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm sym = tc_symbol(t, "kept", 4);
  REQUIRE(sym && tc_index_term(t, sym, 0u));
  TcTerm nums[50];
  for (int i = 0; i < 50; ++i) { nums[i] = tc_integer(t, 9000 + i); REQUIRE(nums[i]); }
  CettaMamBucket10 *old_buckets = t->buckets;
  size_t old_count = t->bucket_count, old_indexed = t->indexed, old_ov = t->bucket_overflows;
  size_t old_extra = t->extra_keys_len;

  /* Invalid / impossible target sizes must fail without touching the existing table. */
  REQUIRE(!tc_compact_rehash(t, 0));
  REQUIRE(!tc_compact_rehash(t, 64));
  REQUIRE(!tc_compact_rehash(t, 192));
  REQUIRE(!tc_compact_rehash(t, SIZE_MAX));
  REQUIRE(!tc_compact_rehash(t, (size_t)1u << (sizeof(size_t) * 8 - 1)));
  REQUIRE(t->buckets == old_buckets && t->bucket_count == old_count &&
          t->indexed == old_indexed && t->bucket_overflows == old_ov &&
          t->extra_keys_len == old_extra);
  for (int i = 0; i < 50; ++i) REQUIRE(tc_integer(t, 9000 + i) == nums[i]);
  REQUIRE(tc_symbol(t, "kept", 4) == sym);
  check_pool_invariants(t);
  tc_terms_free(t);
}

/* 7. Post-collection hysteresis and anti-thrash repack bounds near soft load. */
static void test_compact_hysteresis_and_no_repack_thrash(void) {
  /* Post-collection bucket sizing: exact 6*B - 2 / 6*B - 1 boundaries, 584484 regression,
   * and overflow-free behavior at SIZE_MAX. */
  REQUIRE(cetta_mam_b10_buckets_for(0u) == 128u);
  REQUIRE(cetta_mam_b10_buckets_for(128u * 6u - 2u) == 128u);
  REQUIRE(cetta_mam_b10_buckets_for(128u * 6u - 1u) == 256u);
  REQUIRE(cetta_mam_b10_buckets_for(1000u) == 256u);
  REQUIRE(cetta_mam_b10_buckets_for(65536u * 6u - 2u) == 65536u);
  REQUIRE(cetta_mam_b10_buckets_for(65536u * 6u - 1u) == 131072u);
  REQUIRE(cetta_mam_b10_buckets_for(584484u) == 131072u);
  REQUIRE(cetta_mam_b10_buckets_for(1100000u) == 262144u);
  REQUIRE(!cetta_mam_b10_needs_grow(584484u, cetta_mam_b10_buckets_for(584484u)));
  REQUIRE(!cetta_mam_b10_needs_grow(1100000u, cetta_mam_b10_buckets_for(1100000u)));
  REQUIRE(cetta_mam_b10_buckets_for(SIZE_MAX) >= CETTA_MAM_B10_INIT_BUCKETS);

  /* Saturating deletion credit: min(B, credit + d), requires BOTH overflows >= B/2 AND credit >= B. */
  REQUIRE(cetta_mam_b10_credit_add(0u, 128u, 50u) == 50u);
  REQUIRE(cetta_mam_b10_credit_add(100u, 128u, 50u) == 128u);
  REQUIRE(cetta_mam_b10_credit_add(128u, 128u, SIZE_MAX) == 128u);
  REQUIRE(!cetta_mam_b10_needs_repack(128u, 100u, 0u));
  REQUIRE(!cetta_mam_b10_needs_repack(128u, 100u, 127u));
  REQUIRE(!cetta_mam_b10_needs_repack(128u, 63u, 128u));
  REQUIRE(cetta_mam_b10_needs_repack(128u, 64u, 128u));

  /* Live pool check: retain 1,000 terms (78% of 128*10), collect must keep B=256 (not 128!). */
  TcTerms *t = tc_terms_new_compact(true);
  REQUIRE(t);
  TcTerm kept[1000];
  for (int i = 0; i < 1000; ++i) { kept[i] = tc_integer(t, 20000 + i); REQUIRE(kept[i]); }
  REQUIRE(t->bucket_count == 256u);
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){kept, 1000, true}));
  REQUIRE(t->bucket_count == 256u);
  check_pool_invariants(t);
  tc_terms_free(t);
}

/* Duplicate optional roots can be skipped inside one pass. A
 * failed mark never makes the same bad root safe to skip. */
typedef struct { TcTerm first, other, last; } root_fields;

static bool visit_columns(TcRetainer *kept, const void *data) {
  const root_fields *row = data;
  TcRootColumn a = {0}, b = {0};
  REQUIRE(tc_retain_next(kept, &a, row->first));
  REQUIRE(tc_retain_next(kept, &b, row->other));
  REQUIRE(tc_retain_next(kept, &a, 0) && a.last == row->first);
  size_t before = tc_retained_size(kept);
  REQUIRE(tc_retain_next(kept, &a, row->first));
  REQUIRE(tc_retained_size(kept) == before);
  if (!tc_retain_next(kept, &a, row->last)) {
    REQUIRE(a.last == row->first);
    REQUIRE(!tc_retain_next(kept, &a, row->last));
    return false;
  }
  return tc_retain_next(kept, &b, row->other) && tc_retain_next(kept, &a, row->first);
}

static void test_root_columns(bool compact, bool packed) {
  TcTerms *t = tc_terms_new_compact(compact);
  REQUIRE(t && (!packed || tc_terms_enable_inline_small(t)));
  TcTerm x = tc_integer(t, 12), y = tc_integer(t, 13);
  TcTerm xy = tc_expression(t, (TcTerm[]){x, y}, 2);
  TcTerm yx = tc_expression(t, (TcTerm[]){y, x}, 2);
  TcTerm z = tc_integer(t, 14), trash = tc_integer(t, 15);
  REQUIRE(x && y && xy && yx && z && trash);
  size_t live = tc_terms_live(t);
  REQUIRE(!tc_terms_collect_from(t, 1, visit_columns, &(root_fields){xy, yx, UINT32_MAX}));
  REQUIRE(tc_terms_live(t) == live && tc_integer(t, 15) == trash);
  for (int pass = 0; pass < 2; ++pass) {
    REQUIRE(tc_terms_collect_from(t, 1, visit_columns, &(root_fields){xy, yx, z}));
    REQUIRE(tc_terms_live(t) == live - 1);
    REQUIRE(tc_integer(t, 12) == x && tc_integer(t, 13) == y && tc_integer(t, 14) == z);
    REQUIRE(tc_expression(t, (TcTerm[]){x, y}, 2) == xy && tc_expression(t, (TcTerm[]){y, x}, 2) == yx);
  }
  tc_terms_free(t);
}

/* Drop two old slots on opposite sides of the pin boundary. Reuse
 * both, then release the replacements with a smaller pin range. The
 * next allocations issue the higher id first and the lower id second.
 * Only the repinned parent can keep the upper child alive. */
static void test_repin_recycled_parent(bool compact) {
  TcTerms *t = tc_terms_new_compact(compact);
  REQUIRE(t);
  TcTerm tag = tc_symbol(t, "tag", 3);
  TcTerm low = tc_symbol(t, "low", 3);
  size_t pinned = tc_terms_extent(t);
  TcTerm high = tc_symbol(t, "high", 4);
  TcTerm anchor = tc_symbol(t, "anchor", 6);
  REQUIRE(tag && low && low < pinned && high >= pinned && anchor > high);
  TcTerm keep[] = {tag, anchor};
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep, 2, true}));
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, pinned, keep_list, &(wanted){&anchor, 1, true}, &prefix));
  REQUIRE(t->live == 2 && t->last_collect_has_prefix);
  REQUIRE(tc_symbol(t, "temp_a", 6) == low);
  REQUIRE(tc_symbol(t, "temp_b", 6) == high);
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){NULL, 0, true}, &prefix));
  REQUIRE(t->live == 2 && t->last_collect_preserved_prefix);
  check_pool_invariants(t);

  TcTerm child = tc_symbol(t, "child", 5);
  TcTerm args[] = {tag, child};
  TcTerm parent = tc_expression(t, args, 2);
  REQUIRE(child == high && parent == low);
  REQUIRE(t->reused_len == 2 && !t->reused_overflow);
  REQUIRE(tc_symbol(t, "unreferenced", 12) > anchor);
  REQUIRE(tc_terms_collect_append(t, pinned, keep_list, &(wanted){NULL, 0, true}, &prefix));
  REQUIRE(t->last_collect_preserved_prefix && t->live == 4);
  REQUIRE(tc_item(t, parent, 1) == child && tc_symbol(t, "child", 5) == child);
  REQUIRE(tc_expression(t, args, 2) == parent && tc_symbol(t, "anchor", 6) == anchor);
  check_pool_invariants(t);

  /* After releasing the prefix, retaining just the original two roots frees both. */
  tc_root_prefix_free(prefix);
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep, 2, true}));
  REQUIRE(t->live == 2 && t->node[parent].kind == TC_RECYCLED_NODE);
  REQUIRE(t->node[child].kind == TC_RECYCLED_NODE);
  check_pool_invariants(t);
  tc_terms_free(t);
}

static void test_append_monotone_prefix_and_overlay_fast_paths(bool compact) {
  /* Pair A + B + C + D: zero-death fast path, incremental suffix+reused sweep,
   * dirty-anchor clearing on old prefix nodes, prefix reset flags, and reused id < pinned. */
  TcTerms *t = tc_terms_new_compact(compact);
  REQUIRE(t);
  TcTerm f = tc_symbol(t, "f", 1);
  TcTerm g = tc_symbol(t, "g", 1);
  TcTerm h = tc_symbol(t, "h", 1);
  TcTerm a = tc_symbol(t, "a", 1);
  TcTerm b = tc_symbol(t, "b", 1);
  TcTerm drop_early = tc_symbol(t, "drop_early", 10);
  TcTerm anchor_old = tc_expression(t, (TcTerm[]){f, a}, 2);
  REQUIRE(f && g && h && a && b && drop_early && anchor_old);

  /* First collect without prefix: creates a recycled low hole at drop_early (< pinned). */
  TcTerm keep0[] = {f, g, h, a, b, anchor_old};
  REQUIRE(tc_terms_collect_from(t, 1, keep_list, &(wanted){keep0, 6, true}));
  REQUIRE(!t->last_collect_preserved_prefix && !t->last_collect_has_prefix);
  size_t pinned = t->nodes; /* includes the recycled hole at drop_early */
  check_pool_invariants(t);

  /* Establish monotone prefix (first append: preserved=false, has_prefix=true, arms track_new). */
  TcRootPrefix *prefix = NULL;
  REQUIRE(tc_terms_collect_append(t, pinned, keep_list, &(wanted){NULL, 0, true}, &prefix));
  REQUIRE(prefix && !t->last_collect_preserved_prefix && t->last_collect_has_prefix && t->track_new);
  check_pool_invariants(t);

  /* Pair A: Zero-death append fast path. */
  TcTerm alive_new = tc_expression(t, (TcTerm[]){g, b}, 2);
  REQUIRE(alive_new);
  size_t live_before = t->live;
  REQUIRE(tc_terms_collect_append(t, pinned, keep_list, &(wanted){&alive_new, 1, true}, &prefix));
  REQUIRE(t->last_collect_preserved_prefix && t->last_collect_has_prefix);
  REQUIRE(t->live == live_before);
  REQUIRE(tc_expression(t, (TcTerm[]){g, b}, 2) == alive_new);
  check_pool_invariants(t);

  /* A dead weak parent, a surviving sibling on anchor_old and a dead suffix. */
  TcTerm high_child = tc_symbol(t, "high_child", 10);
  TcTerm dead_parent = tc_expression(t, (TcTerm[]){h, anchor_old}, 2); /* writes weak parent on anchor_old */
  TcTerm live_sibling = tc_expression(t, (TcTerm[]){g, anchor_old}, 2); /* sets TC_PARENT_HAS_SLOT on anchor_old */
  TcTerm dead_suffix = tc_expression(t, (TcTerm[]){f, high_child}, 2);
  REQUIRE(high_child && dead_parent && live_sibling && dead_suffix);
  TcTerm keep1[] = {live_sibling};
  REQUIRE(tc_terms_collect_append(t, pinned, keep_list, &(wanted){keep1, 1, true}, &prefix));
  REQUIRE(t->last_collect_preserved_prefix && t->last_collect_has_prefix);
  check_pool_invariants(t);
  REQUIRE(tc_expression(t, (TcTerm[]){g, anchor_old}, 2) == live_sibling);
  REQUIRE(tc_expression(t, (TcTerm[]){f, a}, 2) == anchor_old);
  REQUIRE(tc_expression(t, (TcTerm[]){g, b}, 2) == alive_new);
  /* Re-interning dead_parent must succeed cleanly without colliding or duplicating live_sibling. */
  TcTerm rebuilt_parent = tc_expression(t, (TcTerm[]){h, anchor_old}, 2);
  REQUIRE(rebuilt_parent && rebuilt_parent != live_sibling);
  REQUIRE(tc_expression(t, (TcTerm[]){g, anchor_old}, 2) == live_sibling);
  check_pool_invariants(t);

  /* Pair C: Reset prefix (simulating session_release) and start a fresh prefix. */
  tc_root_prefix_free(prefix);
  prefix = NULL;
  TcTerm keep2[] = {f, g, anchor_old, live_sibling};
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){keep2, 4, true}, &prefix));
  REQUIRE(prefix && !t->last_collect_preserved_prefix && t->last_collect_has_prefix);
  check_pool_invariants(t);
  REQUIRE(tc_expression(t, (TcTerm[]){g, anchor_old}, 2) == live_sibling);
  REQUIRE(tc_expression(t, (TcTerm[]){f, a}, 2) == anchor_old);

  /* Next append on the fresh prefix restores preserved=true. */
  TcTerm after_reset = tc_expression(t, (TcTerm[]){f, live_sibling}, 2);
  REQUIRE(after_reset);
  REQUIRE(tc_terms_collect_append(t, 1, keep_list, &(wanted){&after_reset, 1, true}, &prefix));
  REQUIRE(t->last_collect_preserved_prefix && t->last_collect_has_prefix);
  REQUIRE(tc_expression(t, (TcTerm[]){f, live_sibling}, 2) == after_reset);
  check_pool_invariants(t);

  /* Pair D2: Mixing collect_append (track_anchor_limit = extent) with a subsequent
   * tc_terms_mark + tc_terms_collect_new whose new anchor is >= prev_extent. */
  for (int pad = 0; t->recycled; ++pad) REQUIRE(tc_integer(t, 90000 + pad));
  TcTerm post_anchor = tc_expression(t, (TcTerm[]){f, after_reset}, 2);
  REQUIRE(post_anchor && post_anchor >= t->track_anchor_limit);
  TcTermsMark mix_mark = tc_terms_mark(t);
  TcTerm temp_on_post = tc_expression(t, (TcTerm[]){g, post_anchor}, 2);
  REQUIRE(temp_on_post);
  REQUIRE(tc_terms_collect_new(t, &mix_mark, keep_list, &(wanted){NULL, 0, true}));
  REQUIRE(!t->last_collect_preserved_prefix && !t->last_collect_has_prefix);
  REQUIRE(t->track_anchor_limit == UINT32_MAX && t->track_reused_limit == UINT32_MAX);
  REQUIRE((TcTerm)t->node[post_anchor].value == 0u);
  check_pool_invariants(t);

  /* Pair E: Overlay inline fast-path vs base weak parent, single parent, sibling slot,
   * self-sentinel tombstone, and extra_indexed (base_simple == false). */
  TcTerm vacant = tc_expression(t, (TcTerm[]){g, g}, 2);
  TcTerm single_anc = tc_expression(t, (TcTerm[]){f, g}, 2);
  TcTerm single_p = tc_expression(t, (TcTerm[]){f, single_anc}, 2);
  REQUIRE(vacant && single_anc && single_p);
  TcTerms *ovl = tc_terms_new_overlay(t);
  REQUIRE(ovl && ovl->base_simple);
  /* Base hits via inline weak parent & base hash table: */
  REQUIRE(tc_expression(ovl, (TcTerm[]){f, single_anc}, 2) == single_p);
  REQUIRE(tc_expression(ovl, (TcTerm[]){g, anchor_old}, 2) == live_sibling);
  /* Base misses on vacant, single-parent (fast-miss), and sibling-slot anchors: */
  TcTerm m_vac = tc_expression(ovl, (TcTerm[]){f, vacant}, 2);
  TcTerm m_sng = tc_expression(ovl, (TcTerm[]){g, single_anc}, 2);
  TcTerm m_sib = tc_expression(ovl, (TcTerm[]){f, anchor_old}, 2);
  REQUIRE(m_vac >= ovl->base_nodes && m_sng >= ovl->base_nodes && m_sib >= ovl->base_nodes);
  REQUIRE(tc_expression(ovl, (TcTerm[]){f, vacant}, 2) == m_vac);
  REQUIRE(tc_expression(ovl, (TcTerm[]){g, single_anc}, 2) == m_sng);
  REQUIRE(tc_expression(ovl, (TcTerm[]){f, anchor_old}, 2) == m_sib);
  /* Now add an extra index key on base and reset overlay: base_simple must flip false. */
  REQUIRE(tc_index_term(t, single_p, 0x12345678u));
  tc_terms_overlay_reset(ovl);
  REQUIRE(!ovl->base_simple);
  REQUIRE(tc_expression(ovl, (TcTerm[]){f, single_anc}, 2) == single_p);
  REQUIRE(tc_expression(ovl, (TcTerm[]){g, anchor_old}, 2) == live_sibling);
  TcTerm m_after = tc_expression(ovl, (TcTerm[]){g, single_anc}, 2);
  REQUIRE(m_after >= ovl->base_nodes);
  REQUIRE(tc_expression(ovl, (TcTerm[]){g, single_anc}, 2) == m_after);
  tc_terms_free(ovl);

  tc_root_prefix_free(prefix);
  tc_terms_free(t);
}

/* An append limit only records edits to older anchors. A marked
* collection must also visit a new, surviving anchor in the suffix.
* Exercise both a lost last parent and a sibling in the side index. */
static void test_new_anchor_after_prefix(void) {
  for (unsigned compact = 0; compact < 2; ++compact) {
    for (unsigned sibling = 0; sibling < 2; ++sibling) {
      TcTerms *t = tc_terms_new_compact(compact != 0);
      REQUIRE(t);
      TcTerm names[] = {tc_symbol(t, "a", 1), tc_symbol(t, "b", 1)};
      wanted initial = {names, 2, true};
      TcRootPrefix *prefix = NULL;
      REQUIRE(tc_terms_collect_append(t, 1, keep_list, &initial, &prefix));
      TcTermsMark mark = tc_terms_mark(t);
      TcTerm key = tc_expression(t, names, 2);
      TcTerm first[] = {names[0], key}, second[] = {names[1], key};
      TcTerm parent = tc_expression(t, first, 2);
      TcTerm kept[] = {key, sibling ? tc_expression(t, second, 2) : 0};
      wanted live = {kept, 1u + sibling, true};
      REQUIRE(key >= t->track_anchor_limit);
      REQUIRE(tc_expression_parent(tc_node_ro(t, key)->value) == parent);
      REQUIRE(tc_terms_collect_new(t, &mark, keep_list, &live));
      REQUIRE(tc_expression_parent(tc_node_ro(t, key)->value) != parent);
      REQUIRE(key && key < tc_total_nodes(t));
      REQUIRE(tc_expression_label(tc_node_ro(t, key)->value) == names[0]);
      TcTerm restored = tc_expression(t, first, 2);
      REQUIRE(restored && restored < tc_total_nodes(t));
      REQUIRE(tc_expression_label(tc_node_ro(t, restored)->value) == names[0]);
      REQUIRE(restored != kept[1]);
      REQUIRE(tc_expression(t, first, 2) == restored);
      if (sibling) REQUIRE(tc_expression(t, second, 2) == kept[1]);
      /* Keep this parent once, then discard it under the same mark. */
      live = (wanted){&restored, 1, true};
      REQUIRE(tc_terms_collect_new(t, &mark, keep_list, &live));
      REQUIRE(tc_expression(t, first, 2) == restored);
      live = (wanted){&key, 1, true};
      REQUIRE(tc_terms_collect_new(t, &mark, keep_list, &live));
      REQUIRE(tc_expression_parent(tc_node_ro(t, key)->value) != restored);
      TcTerm again = tc_expression(t, first, 2);
      REQUIRE(again && again < tc_total_nodes(t));
      REQUIRE(tc_expression_label(tc_node_ro(t, again)->value) == names[0]);
      tc_root_prefix_free(prefix);
      tc_terms_free(t);
    }
  }
}

int main(void) {
  reused_heads();
  transferred_names();
  test_new_anchor_after_prefix();
  for (int mode = 0; mode < 4; ++mode) test_root_columns((mode & 1) != 0, mode >= 2);
  test_repin_recycled_parent(false);
  test_repin_recycled_parent(true);
  test_append_monotone_prefix_and_overlay_fast_paths(false);
  test_append_monotone_prefix_and_overlay_fast_paths(true);
  test_wrapped_hash_clusters();
  test_dirty_anchor_self_sentinel_and_reused_mark();
  test_extra_indexed_fallback();
  test_low_recycled_and_grow_index();
  test_overflow_fallback_and_recovery();
  test_append_table_shrink_fallback();
  test_low_recycled_scalar_and_empty_retention_no_stale_binder();
  test_compact_early_hole_live_later_hit();
  test_compact_wraparound_cluster();
  test_compact_all_sticky_churn_bound_and_repack();
  test_compact_equal_tags_distinct_keys();
  test_compact_side_keys_digit_twins_and_zero_hash();
  test_compact_interrupted_resize_preserves_old_table();
  test_compact_hysteresis_and_no_repack_thrash();
  for (int k = 0; k < 8; ++k) {
    with_numbers = (k / 2) % 2;
    collections((k % 2) != 0);
  }
  printf("PASS: what a collection among new terms has to keep stays as it was, and nothing else does\n");
  return 0;
}
