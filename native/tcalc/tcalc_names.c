#include "tcalc_names.h"
#include "tcalc_memory.h"
#include "tcalc_binder.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdio.h>
#include <stdlib.h>

struct TcNames {
  TcTerms *terms;
  TcNumbers *numbers;
  TcTermMemo sets;           /* by term: the set of its names, and one more */
  TcTermMemo ranked, placed; /* by set and term */
  TcTerm *todo;              /* the terms that the present walk is in */
  size_t depth, capacity;
};

TcNames *tc_names_new(TcTerms *terms, TcNumbers *numbers) {
  TcNames *n = calloc(1, sizeof *n);
  if (!n) tc_out_of_memory();
  n->terms = terms;
  n->numbers = numbers;
  return n;
}

void tc_names_free(TcNames *n) {
  if (!n) return;
  free(n->sets.slots);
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

/* False for most terms without a name, by what the table knows of them. */
static bool can_have_name(const TcTerms *terms, TcTerm term) {
  const TcNode *node = &terms->node[term];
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
  uint32_t found = tc_memo_get(&n->sets, term);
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
      found = tc_memo_get(&n->sets, part);
      if (!found) visit(n, part);
      else if (n->depth == parts) set = tc_numbers_union(n->numbers, set, found - 1);
    }
    if (n->depth > parts) continue;
    --n->depth;
    remember(&n->sets, at, set + 1);
  }
  return tc_memo_get(&n->sets, term) - 1;
}

/* Whether all names of the term come before this one. */
static bool names_before(TcNames *n, TcTerm term, uint32_t end) {
  TcNumberSet set = tc_names_of(n, term);
  return !set || tc_numbers_at(n->numbers, set, tc_numbers_count(n->numbers, set) - 1) < end;
}

static TcTerm renamed(TcNames *n, TcNumberSet set, TcTerm term, bool placed) {
  TcTerms *terms = n->terms;
  TcTermMemo *memo = placed ? &n->placed : &n->ranked;
  /* the names before the first gap are their own ranks */
  uint32_t same = tc_numbers_gap(n->numbers, set, 0);
  if (names_before(n, term, same)) return term;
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
        if (names_before(n, items[i], same)) continue;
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
