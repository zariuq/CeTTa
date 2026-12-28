#include "tcalc_names.h"
#include "tcalc_memory.h"
#include "tcalc_binder.h"
#include "tcalc_pool.h"
#include "tcalc_cursor.h"
#include "tcalc_term_memo.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct TcNames {
  TcTermReader reader; /* first: the table of terms calls through it */
  TcTerms *terms;
  TcNumbers *numbers;
  uint32_t **sets;           /* by term, in pages: the set of its names and one more, or zero */
  size_t pages;
  TcTermMemo ranked, placed; /* by set and term */
  TcTerm *todo;              /* the terms that the present walk is in */
  size_t depth, capacity;
};

/* The terms of one page have numbers that follow each other. The terms with a name are often made one after the other,
 * between many that have none. So most pages are full or not there. */
enum { PAGE_TERMS = 1024 };

static bool stays(const TcTerms *terms, TcTerm term) {
  return term < tc_total_nodes(terms) && tc_node_fast(terms, term)->kind != TC_RECYCLED_NODE;
}

static bool keep_page(const TcTerms *terms, uint32_t *sets, size_t first) {
  bool any = false;
  for (size_t i = 0; i < PAGE_TERMS; ++i) {
    if (sets[i] && !stays(terms, (TcTerm)(first + i))) sets[i] = 0;
    any = any || sets[i];
  }
  return any;
}

/* What is known by a term that stays, as a term that stays. Nothing is kept if there is no memory for it, or if there is
 * more to it than to the terms, since all of it can be found again: a term can have a note for each set of names. */
static void keep_notes(const TcTerms *terms, TcTermMemo *memo) {
  TcTermMemo kept = {0};
  bool enough = true;
  for (size_t i = 0; enough && i < memo->capacity; ++i) {
    TcTermEntry of = memo->slots[i];
    if (of.value && stays(terms, (TcTerm)of.key) && stays(terms, of.value))
      enough = kept.used < terms->live && tc_memo_put(&kept, of.key, of.value);
  }
  if (!enough) {
    free(kept.slots);
    kept = (TcTermMemo){0};
  }
  free(memo->slots);
  *memo = kept;
}

/* Other terms get the numbers of those that were dropped. */
static void after_collection(TcTermReader *reader) {
  TcNames *n = (TcNames *)reader;
  for (size_t i = 0; i < n->pages; ++i) {
    if (!n->sets[i] || keep_page(n->terms, n->sets[i], i * PAGE_TERMS)) continue;
    free(n->sets[i]);
    n->sets[i] = NULL;
  }
  keep_notes(n->terms, &n->ranked);
  keep_notes(n->terms, &n->placed);
}

TcNames *tc_names_new(TcTerms *terms, TcNumbers *numbers) {
  TcNames *n = calloc(1, sizeof *n);
  if (!n) tc_out_of_memory();
  n->terms = terms;
  n->numbers = numbers;
  tc_add_reader(terms, &n->reader, after_collection);
  return n;
}

void tc_names_free(TcNames *n) {
  if (!n) return;
  tc_remove_reader(n->terms, &n->reader);
  for (size_t i = 0; i < n->pages; ++i) free(n->sets[i]);
  free(n->sets);
  free(n->ranked.slots);
  free(n->placed.slots);
  free(n->todo);
  free(n);
}

static void visit(TcNames *n, TcTerm term) {
  if (n->depth == n->capacity) {
    TcTerm *todo = tc_memory_more(n->todo, &n->capacity, sizeof *todo);
    if (!todo) tc_out_of_memory();
    n->todo = todo;
  }
  n->todo[n->depth++] = term;
}

static void remember(TcTermMemo *memo, uint64_t key, uint32_t value) {
  if (!tc_memo_put(memo, key, value)) tc_out_of_memory();
}

/* The set of the names of a term, and one more. Zero if nobody has asked for it. */
static uint32_t known_set(const TcNames *n, TcTerm term) {
  size_t page = term / PAGE_TERMS;
  return page < n->pages && n->sets[page] ? n->sets[page][term % PAGE_TERMS] : 0;
}

static void remember_set(TcNames *n, TcTerm term, uint32_t set) {
  size_t page = term / PAGE_TERMS;
  if (page >= n->pages) {
    size_t pages = page + 1 > 2 * n->pages ? page + 1 : 2 * n->pages;
    uint32_t **more = tc_memory(n->sets, pages, sizeof *more);
    if (!more) tc_out_of_memory();
    memset(more + n->pages, 0, (pages - n->pages) * sizeof *more);
    n->sets = more;
    n->pages = pages;
  }
  if (!n->sets[page] && !(n->sets[page] = tc_memory_zero(PAGE_TERMS, sizeof *n->sets[page]))) tc_out_of_memory();
  n->sets[page][term % PAGE_TERMS] = set;
}

/* False for most terms without a name, by what the table knows of them. */
static bool can_have_name(const TcTerms *terms, TcTerm term) {
  const TcNode *node = tc_node_fast(terms, term);
  return (node->binding & TC_NODE_BINDING) &&
         (node->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_LOCAL_NAME)) != TC_INFO_KNOWN;
}

/* The number of a name, if the term is one. */
static bool name_number(const TcTerms *terms, TcTerm term, uint32_t *number) {
  if (tc_binder_tag(terms, term) != TC_BINDER_NAME || tc_length(terms, term) != 2) return false;
  TcTerm written = tc_item(terms, term, 1);
  if (tc_kind(terms, written) != TC_INTEGER || (uint64_t)tc_value(terms, written) > UINT32_MAX) return false;
  *number = (uint32_t)tc_value(terms, written);
  return true;
}

TcNumberSet tc_names_of(TcNames *n, TcTerm term) {
  const TcTerms *terms = n->terms;
  if (!can_have_name(terms, term)) return 0;
  uint32_t found = known_set(n, term);
  if (found) return found - 1;
  visit(n, term);
  while (n->depth) {
    TcTerm at = n->todo[n->depth - 1];
    TcNumberSet set = 0;
    uint32_t number;
    size_t parts = n->depth;
    if (name_number(terms, at, &number)) set = tc_numbers_add(n->numbers, 0, number);
    else for (uint32_t i = 0, count = tc_length(terms, at); i < count; ++i) {
      TcTerm part = tc_item(terms, at, i);
      if (!can_have_name(terms, part)) continue;
      found = known_set(n, part);
      if (!found) visit(n, part);
      else if (n->depth == parts) set = tc_numbers_union(n->numbers, set, found - 1);
    }
    if (n->depth > parts) continue;
    --n->depth;
    remember_set(n, at, set + 1);
  }
  return known_set(n, term) - 1;
}

bool tc_names_before(TcNames *n, TcTerm term, uint32_t end) {
  TcNumberSet set = tc_names_of(n, term);
  return !set || tc_numbers_at(n->numbers, set, tc_numbers_count(n->numbers, set) - 1) < end;
}

bool tc_names_visit(TcNames *n, TcTerm term, uint32_t first, bool (*holds)(uint32_t name, void *data), void *data) {
  TcNumberSet set = tc_names_of(n, term);
  for (uint32_t rank = set ? tc_numbers_count(n->numbers, set) : 0; rank-- > 0;) {
    uint32_t name = tc_numbers_at(n->numbers, set, rank);
    if (name < first) break;
    if (!holds(name, data)) return false;
  }
  return true;
}

static TcTerm renamed(TcNames *n, TcNumberSet set, TcTerm term, bool placed) {
  if (!can_have_name(n->terms, term)) return term;
  TcTerms *terms = n->terms;
  TcTermMemo *memo = placed ? &n->placed : &n->ranked;
  /* the names before the first gap are their own ranks */
  uint32_t same = tc_numbers_gap(n->numbers, set, 0);
  if (tc_names_before(n, term, same)) return term;
  uint64_t in_set = (uint64_t)set << 32;
  TcTerm found = tc_memo_get(memo, in_set | term);
  if (found) return found;
  TcTerm small[16];
  visit(n, term);
  while (n->depth) {
    TcTerm at = n->todo[n->depth - 1], made = 0;
    uint32_t number, count = tc_length(terms, at);
    size_t parts = n->depth;
    if (name_number(terms, at, &number)) {
      bool known = placed ? number < tc_numbers_count(n->numbers, set) : tc_numbers_has(n->numbers, set, number);
      if (known) {
        small[0] = tc_item(terms, at, 0);
        small[1] = tc_integer(terms, placed ? tc_numbers_at(n->numbers, set, number) : tc_numbers_rank(n->numbers, set, number));
        made = small[1] ? tc_expression(terms, small, 2) : 0;
      }
    } else {
      TcTerm *items = count <= 16 ? small : tc_memory(NULL, count, sizeof *items);
      if (!items) tc_out_of_memory();
      for (uint32_t i = 0; i < count; ++i) {
        items[i] = tc_item(terms, at, i);
        if (tc_names_before(n, items[i], same)) continue;
        TcTerm part = tc_memo_get(memo, in_set | items[i]);
        if (part) items[i] = part;
        else visit(n, items[i]);
      }
      bool ready = n->depth == parts;
      if (ready) made = tc_expression(terms, items, count);
      if (items != small) free(items);
      if (!ready) continue;
    }
    if (!made) {
      n->depth = 0;
      return 0;
    }
    --n->depth;
    remember(memo, in_set | at, made);
  }
  return tc_memo_get(memo, in_set | term);
}

TcTerm tc_names_ranked(TcNames *n, TcNumberSet set, TcTerm term) { return renamed(n, set, term, false); }

TcTerm tc_names_placed(TcNames *n, TcNumberSet set, TcTerm term) { return renamed(n, set, term, true); }
