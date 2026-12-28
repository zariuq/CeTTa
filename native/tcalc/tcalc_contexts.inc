/* Part of the scoped inference service. See tcalc_contexts.h. */

/* An array of which the lists of several contexts are first parts. It goes on
 * behind the longest of them. Where a shorter one is extended its items are
 * copied, so the items of a context never change. */
typedef struct {
  size_t used, capacity;
  void *items;
} shared_items;

typedef struct {
  tc_context value; /* first: a context is reached by the address of its value */
  shared_items *entries, *bound;
} context_node;

/* What a question knows of its context: see owned_context. */
typedef struct {
  TcNumberSet names;
  const tc_context *context;
  uint32_t count; /* the question has the names below this one and no others, or it is UNORDERED_NAMES */
} own_context;
#define UNORDERED_NAMES UINT32_MAX

struct tc_contexts {
  size_t users;
  tr_ctx *ctx;
  TcNumbers *numbers;
  TcNames *names;
  context_node **nodes; /* by number, the empty context first */
  size_t count, capacity;
  size_t *index;        /* by the outer context and the last assumption: a number, or zero */
  size_t slots;
  shared_items **arrays;
  size_t narrays, array_cap;
  TcTermMemo lists;     /* canonical list for a set of assumption numbers */
  CettaMamSpines extensions;
  uint64_t through;
  /* The assumptions among the first `indexed` lists, by what a question can
   * have in common with them (index_facts). */
  size_t indexed;
  TcNumberSet bindings, judgments;
  TcTermMemo binding, answering, of_family;
  TcTermMemo ranked, placed, placed_sets; /* by names and an assumption, or a context */
  TcTripleMemo owned;                     /* the place in `own`, and one more */
  own_context *own;
  size_t nown, own_cap;
  uint64_t plain_j_mask[4]; /* judgments (j < 256) with at least one interned nameless fact */
  bool plain_j_high;        /* any judgment >= 256 with an interned nameless fact */
  uint64_t plain_j_gen;     /* incremented whenever plain_j_mask / plain_j_high grows */
};

/* Items with others behind them. `array` is the one that has them, or NULL. */
static const void *extend_items(tc_contexts *t, shared_items **array, const void *items, size_t count,
                                const void *more, size_t n, size_t size) {
  shared_items *a = *array;
  bool longest = a && a->used == count;
  if (!longest || n > a->capacity - count) {
    if (n > SIZE_MAX / 2 - count) tc_out_of_memory();
    size_t capacity = longest ? 2 * (count + n) : count + n;
    shared_items *b = resize(NULL, 1, sizeof *b);
    *b = (shared_items){.capacity = capacity, .items = resize(NULL, capacity, size)};
    if (count) memcpy(b->items, items, count * size);
    PUSH(t->arrays, t->narrays, t->array_cap, b);
    *array = a = b;
  }
  memcpy((char *)a->items + count * size, more, n * size);
  a->used = count + n;
  return a->items;
}

/* The items of an array with another one at this place. */
static const void *insert_item(tc_contexts *t, shared_items **array, const void *items, size_t count, size_t place,
                               const void *item, size_t size) {
  if (place == count) return extend_items(t, array, items, count, item, 1, size);
  const char *from = items;
  char *all = resize(NULL, count + 1, size);
  memcpy(all, from, place * size);
  memcpy(all + place * size, item, size);
  memcpy(all + (place + 1) * size, from + place * size, (count - place) * size);
  *array = NULL;
  const void *made = extend_items(t, array, NULL, 0, all, count + 1, size);
  free(all);
  return made;
}

/* The place of a name among the bound ones, or that of the next larger one. */
static size_t bound_place(const tc_context *c, uint32_t name) {
  size_t lo = 0, hi = c->nbound;
  while (lo < hi) {
    size_t i = lo + (hi - lo) / 2;
    if (c->bound[i].name < name) lo = i + 1;
    else hi = i;
  }
  return lo;
}

static const tc_assumption *context_binding(const tc_context *c, uint32_t name) {
  size_t place = bound_place(c, name);
  return place < c->nbound && c->bound[place].name == name ? c->bound[place].binding : NULL;
}

static void add_binding(tc_contexts *t, context_node *n, const tc_assumption *a) {
  if (a->family != TC_CALL_BINDING) return;
  if (!tc_sort_of_terms(tr_ctx_table(t->ctx), a->output)) n->value.sorts_of_terms = false;
  bool named = tr_term_kind(t->ctx, a->input) == TR_NAME;
  tc_bound_name last = {.name = named ? tr_term_index(t->ctx, a->input) : 0, .binding = a};
  if (!named || context_binding(&n->value, last.name)) {
    n->value.distinct = false;
    return;
  }
  n->value.bound = insert_item(t, &n->bound, n->value.bound, n->value.nbound, bound_place(&n->value, last.name),
                               &last, sizeof last);
  ++n->value.nbound;
}

static size_t context_slot(const tc_contexts *t, const tc_context *outer, const tc_assumption *last) {
  return (size_t)hash_assumption(outer->number, last) & (t->slots - 1);
}

static void index_context(tc_contexts *t, const tc_context *c) {
  size_t slot = context_slot(t, c->outer, &c->entries[c->count - 1]);
  while (t->index[slot]) slot = (slot + 1) & (t->slots - 1);
  t->index[slot] = c->number;
}

static const tc_context *numbered_context(const tc_contexts *t, uint32_t number) { return &t->nodes[number - 1]->value; }

static const tc_context *empty_context(const tc_contexts *t) { return numbered_context(t, 1); }

static const tc_context *add_context(tc_contexts *t, context_node made) {
  if (t->count == UINT32_MAX) tc_out_of_memory();
  context_node *n = resize(NULL, 1, sizeof *n);
  *n = made;
  PUSH(t->nodes, t->count, t->capacity, n);
  n->value.number = (uint32_t)t->count;
  if (!n->value.outer) {
    n->value.further = &n->value;
    n->value.named_only = n->value.number;
  } else if (!n->value.last) {
    n->value.last = &n->value;
    n->value.facts = tc_numbers_add(t->numbers, 0, n->value.number);
    if (n->value.entries->family != TC_CALL_BINDING && !n->value.names) {
      n->value.plain_facts = n->value.facts;
      n->value.named_only = empty_context(t)->number;
      uint32_t j = n->value.entries->judgment;
      if (j < 256) {
        uint64_t bit = UINT64_C(1) << (j & 63);
        if (!(t->plain_j_mask[j >> 6] & bit)) {
          t->plain_j_mask[j >> 6] |= bit;
          ++t->plain_j_gen;
        }
      } else if (!t->plain_j_high) {
        t->plain_j_high = true;
        ++t->plain_j_gen;
      }
    } else {
      n->value.plain_facts = 0;
      n->value.named_only = n->value.number;
    }
  } else if (!n->value.named_only) {
    n->value.named_only = n->value.number;
  }
  if (t->count <= t->slots / 2) {
    index_context(t, &n->value);
    return &n->value;
  }
  if (t->slots > SIZE_MAX / 2) tc_out_of_memory();
  t->slots = t->slots ? 2 * t->slots : 16;
  t->index = resize(t->index, t->slots, sizeof *t->index);
  memset(t->index, 0, t->slots * sizeof *t->index);
  for (size_t i = 1; i < t->count; ++i) index_context(t, &t->nodes[i]->value);
  return &n->value;
}

tc_contexts *tc_contexts_new(tr_ctx *ctx) {
  tc_contexts *t = resize(NULL, 1, sizeof *t);
  *t = (tc_contexts){.users = 1, .ctx = ctx, .numbers = tc_numbers_new()};
  t->names = tc_names_new(tr_ctx_table(ctx), t->numbers);
  add_context(t, (context_node){.value = {.closed = true, .distinct = true, .sorts_of_terms = true}});
  return t;
}

tc_contexts *tc_contexts_shared(tc_contexts *t) {
  ++t->users;
  return t;
}

void tc_contexts_free(tc_contexts *t) {
  if (!t || --t->users) return;
  for (size_t i = 0; i < t->count; ++i) free(t->nodes[i]);
  for (size_t i = 0; i < t->narrays; ++i) {
    free(t->arrays[i]->items);
    free(t->arrays[i]);
  }
  free(t->nodes);
  free(t->arrays);
  free(t->index);
  TcTermMemo *memos[] = {&t->lists, &t->binding, &t->answering, &t->of_family, &t->ranked,
                         &t->placed, &t->placed_sets};
  for (size_t i = 0; i < sizeof memos / sizeof *memos; ++i) free(memos[i]->slots);
  free(t->extensions.slots);
  free(t->owned.slots);
  free(t->own);
  tc_names_free(t->names);
  tc_numbers_free(t->numbers);
  free(t);
}

TcNumbers *tc_contexts_numbers(const tc_contexts *t) { return t->numbers; }

static const tc_context *extended_context(tc_contexts *t, const tc_context *outer, const tc_assumption *a) {
  for (size_t slot = context_slot(t, outer, a); t->index[slot]; slot = (slot + 1) & (t->slots - 1)) {
    const tc_context *c = numbered_context(t, (uint32_t)t->index[slot]);
    if (c->outer == outer && same_assumption(&c->entries[outer->count], a)) return c;
  }
  uint32_t names;
  const tc_context *last = outer->count ? extended_context(t, empty_context(t), a) : NULL, *further = outer->further;
  context_node made = *(const context_node *)outer;
  made.value.outer = outer;
  made.value.last = last;
  made.value.further = outer->count - further->count == further->count - further->further->count ? further->further : outer;
  made.value.closed = outer->closed && tr_term_closed_scope(t->ctx, a->input, &names) &&
                      tr_term_closed_scope(t->ctx, a->output, &names);
  made.value.entries = extend_items(t, &made.entries, outer->entries, outer->count, a, 1, sizeof *a);
  made.value.count = outer->count + 1;
  if (last) {
    made.value.facts = tc_numbers_add(t->numbers, outer->facts, last->number);
    made.value.names = tc_numbers_union(t->numbers, outer->names, last->names);
    made.value.input_names = last->input_names;
    if (last->plain_facts) {
      made.value.plain_facts = tc_numbers_add(t->numbers, outer->plain_facts, last->number);
      made.value.named_only = outer->named_only;
    } else {
      made.value.plain_facts = outer->plain_facts;
      made.value.named_only = outer->named_only == outer->number
                                  ? 0
                                  : extended_context(t, numbered_context(t, outer->named_only), a)->number;
    }
  } else {
    made.value.input_names = tc_names_of(t->names, a->input);
    made.value.names = tc_numbers_union(t->numbers, made.value.input_names, tc_names_of(t->names, a->output));
  }
  if (a->family != TC_CALL_BINDING) made.value.judgments = tc_numbers_add(t->numbers, outer->judgments, a->judgment);
  add_binding(t, &made, &made.value.entries[outer->count]);
  return add_context(t, made);
}

const tc_context *tc_context_of(tc_contexts *t, const tc_context *outer, const tc_assumption *added, size_t count) {
  const tc_context *c = outer ? outer : empty_context(t);
  for (size_t i = 0; i < count; ++i) c = extended_context(t, c, &added[i]);
  return c;
}

/* The number of an assumption. */
static uint32_t fact_number(tc_contexts *t, const tc_assumption *a) {
  return extended_context(t, empty_context(t), a)->number;
}

/* The outer list of this length, or the list itself if it is no longer. The
 * steps to it grow with the logarithm of the difference. */
static const tc_context *outer_at(const tc_context *c, size_t count) {
  while (c->count > count) c = c->further->count >= count ? c->further : c->outer;
  return c;
}

bool tc_context_mentions(const tc_contexts *t, const tc_context *c, uint32_t name) {
  return tc_numbers_has(t->numbers, c->names, name);
}

const tc_assumption *tc_context_binding(const tc_context *c, uint32_t name) { return context_binding(c, name); }

const tc_context **tc_contexts_of(tc_contexts *t, const tc_call_evidence *nodes, size_t count) {
  const tc_context **contexts = resize(NULL, count + 1, sizeof *contexts);
  for (size_t i = 0; i < count; ++i) {
    if (nodes[i].ncontext && !nodes[i].context) { free(contexts); return NULL; }
    contexts[i] = tc_context_of(t, NULL, nodes[i].context, nodes[i].ncontext);
  }
  return contexts;
}

/* Canonical history-independent order on context facts: bindings (@0 < @1 < ...)
 * precede non-binding assumptions, ordered structurally by assumption_cmp
 * rather than by insertion-order fact numbers. */
static int context_fact_cmp(const tr_ctx *ctx, CettaMamSpines *memo,
                            const tc_assumption *a, const tc_assumption *b) {
  bool ba = a->family == TC_CALL_BINDING, bb = b->family == TC_CALL_BINDING;
  if (ba != bb) return ba ? -1 : 1;
  return assumption_order(ctx, memo, a, b);
}

/* Only comparisons of facts already in this table may use this index.
 * Their terms and all descendants are retained with the contexts
 * (keep_contexts). Dropping the contexts drops the index. Grow by
 * width, so many small contexts need no large allocation. A missing
 * index, including after allocation failure, leaves the order intact. */
static CettaMamSpines *extension_index(tc_contexts *t, uint32_t width) {
  if (width > t->through) {
    t->through = (uint64_t)width * 2;
    free(t->extensions.slots);
    t->extensions = (CettaMamSpines){.count = width};
  }
  return &t->extensions;
}

/* The context of these assumptions, in canonical history-independent order.
 * Small contexts (<= 16) use stack insertion sort; larger contexts use
 * O(n log n) bottom-up merge sort to avoid quadratic blow-up. */
static const tc_context *context_of_facts(tc_contexts *t, TcNumberSet facts) {
  uint32_t count = tc_numbers_count(t->numbers, facts);
  if (!count) return empty_context(t);
  uint32_t known = tc_memo_get(&t->lists, facts);
  if (known) return numbered_context(t, known);
  /* A single addition often extends a known sorted list. Fact numbers
   * identify the proposed prefix, never its mathematical order. This
   * is precisely the stable merge with a singleton on the right when
   * the last entry of the prefix precedes or ties the addition. */
  if (count > 16) {
    uint32_t last = tc_numbers_at(t->numbers, facts, count - 1);
    uint32_t prior = tc_memo_get(&t->lists, tc_numbers_below(t->numbers, facts, last));
    if (prior) {
      const tc_context *before = numbered_context(t, prior);
      const tc_assumption *extra = numbered_context(t, last)->entries;
      if (context_fact_cmp(t->ctx, extension_index(t, count), &before->entries[before->count - 1], extra) <= 0) {
        const tc_context *after = extended_context(t, before, extra);
        remember(&t->lists, facts, after->number);
        return after;
      }
    }
  }
  tc_assumption few[16], *sorted = count <= 16 ? few : resize(NULL, count, sizeof *sorted);
  if (count <= 16) {
    for (uint32_t i = 0; i < count; ++i) {
      tc_assumption a = *numbered_context(t, tc_numbers_at(t->numbers, facts, i))->entries;
      uint32_t at = i;
      while (at && context_fact_cmp(t->ctx, NULL, &a, &sorted[at - 1]) < 0) {
        sorted[at] = sorted[at - 1];
        --at;
      }
      sorted[at] = a;
    }
  } else {
    for (uint32_t i = 0; i < count; ++i)
      sorted[i] = *numbered_context(t, tc_numbers_at(t->numbers, facts, i))->entries;
    tc_assumption *tmp = resize(NULL, count, sizeof *tmp);
    CettaMamSpines memo = {.count = count};
    tc_assumption *src = sorted, *dst = tmp;
    for (size_t width = 1; width < count; width *= 2) {
      for (size_t left = 0; left < count; left += 2 * width) {
        size_t mid = left + width < count ? left + width : count;
        size_t right = mid + width < count ? mid + width : count;
        size_t i = left, j = mid, k = left;
        while (i < mid && j < right)
          dst[k++] = context_fact_cmp(t->ctx, &memo, &src[i], &src[j]) <= 0 ? src[i++] : src[j++];
        while (i < mid) dst[k++] = src[i++];
        while (j < right) dst[k++] = src[j++];
      }
      tc_assumption *swap = src;
      src = dst;
      dst = swap;
    }
    free(memo.slots);
    if (src != sorted) memcpy(sorted, src, count * sizeof *sorted);
    free(tmp);
  }
  const tc_context *context = tc_context_of(t, NULL, sorted, count);
  if (sorted != few) free(sorted);
  remember(&t->lists, facts, context->number);
  return context;
}

/* Apply scope changes in derivation-introduction order, filtering out reset
 * families while preserving surviving entry order and appending newly assumed
 * facts without duplicates or dependence on table insertion numbers. */
static const tc_context *scoped_context(tc_contexts *t, const tc_context *own,
                                        const tc_scope *changes, size_t count,
                                        const tc_assumption *added) {
  size_t base_n = own ? own->count : 0;
  size_t cap = base_n + count;
  if (!cap) return empty_context(t);
  tc_assumption few[16], *items = cap <= 16 ? few : resize(NULL, cap, sizeof *items);
  size_t n = 0;
  if (base_n) {
    memcpy(items, own->entries, base_n * sizeof *items);
    n = base_n;
  }
  for (size_t i = 0; i < count; ++i) {
    if (changes[i].kind == TC_SCOPE_WITH) {
      const tc_assumption *a = added++;
      bool dup = false;
      for (size_t j = 0; j < n; ++j)
        if (same_assumption(&items[j], a)) { dup = true; break; }
      if (!dup) items[n++] = *a;
    } else {
      size_t kept = 0;
      for (size_t j = 0; j < n; ++j) {
        bool drop = false;
        for (size_t k = 0; k < changes[i].nfamilies; ++k)
          if (items[j].family == changes[i].families[k]) { drop = true; break; }
        if (!drop) items[kept++] = items[j];
      }
      n = kept;
    }
  }
  const tc_context *res = tc_context_of(t, NULL, items, n);
  if (items != few) free(items);
  return res;
}

static void add_to(tc_contexts *t, TcTermMemo *sets, uint64_t key, uint32_t number) {
  remember(sets, key, tc_numbers_add(t->numbers, tc_memo_get(sets, key), number));
}

static uint64_t question_key(uint32_t judgment, tr_term input) { return (uint64_t)judgment << 32 | input; }

/* Take the assumptions that have been made since the last time into the sets:
 * those without a name, those that bind a name, those of a question, of a
 * judgment and of a family. A binding answers no question. */
static void index_facts(tc_contexts *t) {
  for (; t->indexed < t->count; ++t->indexed) {
    const tc_context *fact = &t->nodes[t->indexed]->value;
    if (fact->last != fact) continue;
    const tc_assumption *a = fact->entries;
    if (a->family == TC_CALL_BINDING) {
      TcNumberSet bound = tc_names_of(t->names, a->input);
      for (uint32_t i = 0, n = tc_numbers_count(t->numbers, bound); i < n; ++i)
        add_to(t, &t->binding, tc_numbers_at(t->numbers, bound, i), fact->number);
      t->bindings = tc_numbers_add(t->numbers, t->bindings, fact->number);
      continue;
    }
    t->judgments = tc_numbers_add(t->numbers, t->judgments, a->judgment);
    add_to(t, &t->answering, question_key(a->judgment, a->input), fact->number);
    add_to(t, &t->of_family, a->family, fact->number);
  }
}

/* Whether the context has no assumption of the families of the goal. */
static bool lacks_families(tc_contexts *t, const tc_context *context, const tc_call_goal *goal) {
  index_facts(t);
  for (size_t i = 0; i < goal->as.empty.nfamilies; ++i)
    if (tc_numbers_common(t->numbers, context->facts, tc_memo_get(&t->of_family, goal->as.empty.families[i]))) return false;
  return true;
}

/* The assumptions of a premise: those of its conclusion after these changes.
 * The added ones are given in the order of the changes. */
static TcNumberSet changed_facts(tc_contexts *t, TcNumberSet facts, const tc_scope *changes, size_t count,
                                 const tc_assumption *added) {
  for (size_t i = 0; i < count; ++i) {
    if (changes[i].kind == TC_SCOPE_WITH) {
      facts = tc_numbers_add(t->numbers, facts, fact_number(t, added++));
      continue;
    }
    index_facts(t);
    for (size_t k = 0; k < changes[i].nfamilies; ++k)
      facts = tc_numbers_without(t->numbers, facts, tc_memo_get(&t->of_family, changes[i].families[k]));
  }
  return facts;
}

/* A closed term with the ranks of its names in the set, or with the names of
 * these ranks. Zero stands for no renaming. */
static tr_term renamed_closed(tc_contexts *t, TcNumberSet names, tr_term term, bool placed) {
  if (!names) return term;
  return placed ? tc_names_placed(t->names, names, term) : tc_names_ranked(t->names, names, term);
}

/* A term of the table for a solver, which has to read it before it looks at
 * it. TR_NONE without memory for that. */
static tr_term read_term(const tc_contexts *t, tr_term term) { return term ? tr_term_of(t->ctx, term) : TR_NONE; }

static tr_term renamed_term(tc_contexts *t, TcNumberSet names, tr_term term, bool placed) {
  return read_term(t, renamed_closed(t, names, term, placed));
}

tr_term tc_term_placed(tc_contexts *t, TcNumberSet names, tr_term term) { return renamed_term(t, names, term, true); }

/* The same for an assumption. Zero if it has a name that is not in the set. */
static uint32_t renamed_fact(tc_contexts *t, TcNumberSet names, uint32_t number, bool placed) {
  const tc_context *fact = numbered_context(t, number);
  if (!names || !fact->names) return number;
  TcTermMemo *memo = placed ? &t->placed : &t->ranked;
  uint64_t key = (uint64_t)names << 32 | number;
  uint32_t known = tc_memo_get(memo, key);
  if (known) return known;
  tc_assumption a = *fact->entries;
  a.input = renamed_term(t, names, a.input, placed);
  a.output = renamed_term(t, names, a.output, placed);
  if (!a.input || !a.output) return 0;
  known = fact_number(t, &a);
  remember(memo, key, known);
  return known;
}

/* The assumptions of a cited step under the names of the step that cites it.
 * False if one has a name that is none of these. */
static bool placed_facts(tc_contexts *t, TcNumberSet names, const tc_context *context, TcNumberSet *facts) {
  *facts = context->facts;
  if (!names) return true;
  uint64_t under = (uint64_t)names << 32;
  uint32_t found = 0;
  const tc_context *known = context;
  while (known->count && !(found = tc_memo_get(&t->placed_sets, under | known->number))) known = known->outer;
  *facts = found ? found - 1 : 0;
  while (known != context) {
    known = outer_at(context, known->count + 1);
    uint32_t fact = renamed_fact(t, names, known->last->number, true);
    if (!fact) return false;
    *facts = tc_numbers_add(t->numbers, *facts, fact);
    remember(&t->placed_sets, under | known->number, *facts + 1);
  }
  return true;
}

/* A search through assumptions for those that a question can reach. A name
 * costs a unit of work where it is opened, so the arrays by name are not longer
 * than what has been paid. */
typedef struct {
  const uint32_t *fact; /* the numbers of the assumptions */
  uint64_t *counts;     /* the names that count, see tc_numbers_put */
  uint32_t *waiting;    /* by name: the first assumption that waits for it, as its place in `fact` and one more */
  uint32_t *next;       /* the one that waits behind an assumption, in the same way */
  uint32_t *todo, ntodo;
  bool *reached, wait;  /* whether some assumption has had to wait */
} fact_search;

/* An assumption is reached when all names of its input count, and then those of its output count, too. As long as one
 * is missing it waits for this one. */
static void look_at_fact(const tc_contexts *t, fact_search *s, uint32_t place) {
  const tc_context *fact = numbered_context(t, s->fact[place]);
  uint32_t missing;
  if (!tc_numbers_covered(t->numbers, fact->input_names, s->counts, &missing)) {
    s->next[place] = s->waiting[missing];
    s->waiting[missing] = place + 1;
    s->wait = true;
    return;
  }
  s->reached[place] = true;
  if (s->wait)
    for (TcNumbersWalk w = tc_numbers_walk(fact->names); tc_numbers_step(t->numbers, &w);)
      for (uint64_t more = w.bits & ~s->counts[w.word]; more; more &= more - 1)
        for (uint32_t *first = &s->waiting[w.word * 64 + tc_low_bit(more)]; *first; *first = s->next[*first - 1])
          s->todo[s->ntodo++] = *first - 1;
  tc_numbers_put(t->numbers, fact->names, s->counts);
}

/* Keep those of the assumptions that a question with these names can reach, or
 * all of them, in their order. `names` becomes the set of the names that count.
 * A name is mostly bound before others have it in their sorts, so the search
 * begins with the last assumption, and hardly any one has to wait. */
static uint32_t reached_facts(tc_contexts *t, bool whole, uint32_t *fact, uint32_t count, TcNumberSet *names) {
  uint64_t end = tc_numbers_end(t->numbers, *names);
  for (uint32_t i = 0; i < count; ++i) {
    uint64_t last = tc_numbers_end(t->numbers, numbered_context(t, fact[i])->names);
    if (end < last) end = last;
  }
  size_t words = (size_t)(end / 64) + 1, places = words + count;
  if (places < words || places > SIZE_MAX / 1024) tc_out_of_memory();
  size_t bytes = words * (sizeof(uint64_t) + 64 * sizeof(uint32_t)) + count * (2 * sizeof(uint32_t) + sizeof(bool));
  uint64_t few[128], *room = few;
  if (bytes <= sizeof few) memset(few, 0, bytes);
  else if (!(room = tc_memory_zero(bytes, 1))) tc_out_of_memory();
  fact_search s = {.fact = fact, .counts = room, .waiting = (uint32_t *)(room + words)};
  s.next = s.waiting + 64 * words;
  s.todo = s.next + count;
  s.reached = (bool *)(s.todo + count);
  tc_numbers_put(t->numbers, *names, s.counts);
  for (uint32_t i = count; i--;) {
    if (whole) tc_numbers_put(t->numbers, numbered_context(t, fact[i])->names, s.counts);
    else look_at_fact(t, &s, i);
    while (s.ntodo) look_at_fact(t, &s, s.todo[--s.ntodo]);
  }
  uint32_t kept = 0;
  for (uint32_t i = 0; i < count; ++i)
    if (whole || s.reached[i]) fact[kept++] = fact[i];
  *names = tc_numbers_from(t->numbers, s.counts, words);
  if (room != few) free(room);
  return kept;
}

static int number_order(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return (x > y) - (x < y);
}

/* The set of these numbers, of which none comes twice. */
static TcNumberSet set_of(TcNumbers *n, uint32_t *number, size_t count) {
  for (size_t i = 1; i < count; ++i)
    if (number[i - 1] > number[i]) {
      qsort(number, count, sizeof *number, number_order);
      break;
    }
  return tc_numbers_of(n, number, count);
}

/* A stored context already summarizes two tests. Its judgment set
 * omits bindings. Its names include the inputs AND the outputs of
 * every assumption. Below the first hole in the input names each
 * name is present and is its own rank. The same test applies to an
 * entire set or to its cached prefix and one more fact. */
static bool visible_unchanged(const TcNumbers *numbers, const tc_context *c, bool whole,
                              TcNumberSet judgments, uint32_t first_gap) {
  return tc_numbers_end(numbers, c->names) <= first_gap &&
         (whole || tc_numbers_within(numbers, c->judgments, judgments));
}

static bool all_visible(tc_contexts *t, bool whole, TcNumberSet judgments,
                        TcNumberSet facts, TcNumberSet names, uint32_t count) {
  if (count <= 16) return false;
  TcNumbers *n = t->numbers;
  uint32_t gap = tc_numbers_gap(n, names, 0), known = tc_memo_get(&t->lists, facts);
  if (known) return visible_unchanged(n, numbered_context(t, known), whole, judgments, gap);
  uint32_t last = tc_numbers_at(n, facts, count - 1);
  uint32_t prior = tc_memo_get(&t->lists, tc_numbers_below(n, facts, last));
  return prior && visible_unchanged(n, numbered_context(t, prior), whole, judgments, gap) &&
         visible_unchanged(n, numbered_context(t, last), whole, judgments, gap);
}

/* A question under names of its own. What an inference can find out about it
 * starts from its input: an assumption answers questions about its own input
 * only, and a question that comes from this one has names of it, names that
 * assumptions have given to it, and names that were opened for it. So of the
 * assumptions of these judgments, and of the bindings, count those of which
 * every name in the input counts; the names in their outputs count, too. The
 * rest of the context cannot be reached, and it is left out. With `whole`
 * everything counts.
 *
 * The question then gets the numbers 0, 1, 2, ... for the names that count, in
 * the same order. Two questions that differ in their names, or in what they
 * cannot reach, are the same question. `names` in the result is the set of the
 * names that count, so its i-th name is the name i of the question. It is zero
 * if nothing changes. */
static own_context owned_context(tc_contexts *t, bool whole, TcNumberSet judgments, TcNumberSet facts, TcNumberSet names) {
  uint32_t by = whole ? UINT32_MAX : judgments;
  uint32_t known = tc_triple_get(&t->owned, by, facts, names);
  if (known) return t->own[known - 1];
  TcNumbers *n = t->numbers;
  /* those with a name first, the others from the end on */
  uint32_t all = tc_numbers_count(n, facts), count = 0, plain = all;
  bool unchanged = all_visible(t, whole, judgments, facts, names, all);
  uint32_t *fact = unchanged ? NULL : resize(NULL, (size_t)all + 1, sizeof *fact);
  for (TcNumbersWalk w = tc_numbers_walk(facts); !unchanged && tc_numbers_step(n, &w);)
    for (; w.bits; w.bits &= w.bits - 1) {
      const tc_context *f = numbered_context(t, w.word * 64 + tc_low_bit(w.bits));
      if (!whole && f->judgments && !tc_numbers_has(n, judgments, f->entries->judgment)) continue;
      if (f->names) fact[count++] = f->number;
      else fact[--plain] = f->number;
    }
  TcNumberSet counted = names;
  if (count) count = reached_facts(t, whole, fact, count, &counted);
  own_context own = {.count = tc_numbers_count(n, counted)};
  if (tc_numbers_gap(n, counted, 0) != own.count) own.names = counted;
  bool known_facts = true;
  for (uint32_t i = 0; own.names && i < count; ++i) known_facts &= (fact[i] = renamed_fact(t, own.names, fact[i], false)) != 0;
  /* no memory for the terms of one: the question can always be asked as it stands */
  if (!known_facts) own = (own_context){.context = context_of_facts(t, facts), .count = UNORDERED_NAMES};
  else {
    /* When every fact is nameless and selected, the input set is
     * already the answer, even on a miss of the prefix test. */
    TcNumberSet selected = facts;
    if (!unchanged && plain) {
      memmove(fact + count, fact + plain, (all - plain) * sizeof *fact);
      selected = set_of(n, fact, count + (all - plain));
    }
    own.context = context_of_facts(t, selected);
    PUSH(t->own, t->nown, t->own_cap, own);
    if (t->nown > UINT32_MAX || !tc_triple_put(&t->owned, by, facts, names, (uint32_t)t->nown)) tc_out_of_memory();
  }
  free(fact);
  return own;
}

void tc_derivation_scopes_free(TcDerivationScopes *scopes) {
  for (size_t i = 0; i < scopes->count; ++i) free(scopes->names[i]);
  free(scopes->names);
  free((void *)scopes->contexts);
  free(scopes->asked);
  tc_contexts_free(scopes->table);
  *scopes = (TcDerivationScopes){0};
}
