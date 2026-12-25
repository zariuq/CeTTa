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
  tr_ctx *ctx;
  TcNumbers *numbers;
  TcNames *names;
  context_node **nodes; /* by number, the empty context first */
  size_t count, capacity;
  size_t *index;        /* by the outer context and the last assumption: a number, or zero */
  size_t slots;
  shared_items **arrays;
  size_t narrays, array_cap;
  TcTermMemo lists;     /* by a set of assumptions: the list of them in the order of their numbers */
  /* The assumptions among the first `indexed` lists, by what a question can
   * have in common with them (index_facts). */
  size_t indexed;
  TcNumberSet plain, bindings, judgments;
  TcTermMemo binding, answering, of_judgment, of_family;
  TcTermMemo usable;                      /* by a set of assumptions and one of judgments */
  TcTermMemo ranked, placed, placed_sets; /* by names and an assumption, or a context */
  TcTripleMemo owned;                     /* the place in `own`, and one more */
  own_context *own;
  size_t nown, own_cap;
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
  if (!n->value.outer) n->value.further = &n->value;
  else if (!n->value.last) {
    n->value.last = &n->value;
    n->value.facts = tc_numbers_add(t->numbers, 0, n->value.number);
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
  *t = (tc_contexts){.ctx = ctx, .numbers = tc_numbers_new()};
  t->names = tc_names_new(tr_ctx_table(ctx), t->numbers);
  add_context(t, (context_node){.value = {.closed = true, .distinct = true, .sorts_of_terms = true}});
  return t;
}

void tc_contexts_free(tc_contexts *t) {
  if (!t) return;
  for (size_t i = 0; i < t->count; ++i) free(t->nodes[i]);
  for (size_t i = 0; i < t->narrays; ++i) {
    free(t->arrays[i]->items);
    free(t->arrays[i]);
  }
  free(t->nodes);
  free(t->arrays);
  free(t->index);
  TcTermMemo *memos[] = {&t->lists, &t->binding, &t->answering, &t->of_judgment, &t->of_family, &t->usable,
                         &t->ranked, &t->placed, &t->placed_sets};
  for (size_t i = 0; i < sizeof memos / sizeof *memos; ++i) free(memos[i]->slots);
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
  } else {
    made.value.names = tc_numbers_union(t->numbers, tc_names_of(t->names, a->input), tc_names_of(t->names, a->output));
  }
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

/* The context of these assumptions, as the list in the order of their numbers. */
static const tc_context *context_of_facts(tc_contexts *t, TcNumberSet facts) {
  uint32_t count = tc_numbers_count(t->numbers, facts), kept = count, known = 0;
  if (!count) return empty_context(t);
  /* the longest first part that has been made */
  for (TcNumberSet part = facts; kept && !(known = tc_memo_get(&t->lists, part));)
    part = tc_numbers_below(t->numbers, part, tc_numbers_at(t->numbers, part, --kept));
  const tc_context *context = known ? numbered_context(t, known) : empty_context(t);
  for (; kept < count; ++kept) {
    context = extended_context(t, context, numbered_context(t, tc_numbers_at(t->numbers, facts, kept))->entries);
    remember(&t->lists, context->facts, context->number);
  }
  return context;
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
    if (!fact->names) t->plain = tc_numbers_add(t->numbers, t->plain, fact->number);
    if (a->family == TC_CALL_BINDING) {
      TcNumberSet bound = tc_names_of(t->names, a->input);
      for (uint32_t i = 0, n = tc_numbers_count(t->numbers, bound); i < n; ++i)
        add_to(t, &t->binding, tc_numbers_at(t->numbers, bound, i), fact->number);
      t->bindings = tc_numbers_add(t->numbers, t->bindings, fact->number);
      continue;
    }
    t->judgments = tc_numbers_add(t->numbers, t->judgments, a->judgment);
    add_to(t, &t->answering, question_key(a->judgment, a->input), fact->number);
    add_to(t, &t->of_judgment, a->judgment, fact->number);
    add_to(t, &t->of_family, a->family, fact->number);
  }
}

/* Of a set of assumptions the bindings, and those of the judgments in a set of
 * another table. */
static TcNumberSet usable_facts(tc_contexts *t, TcNumberSet facts, const TcNumbers *other, TcNumberSet judgments) {
  index_facts(t);
  TcNumberSet used = tc_numbers_shared(t->numbers, t->judgments, other, judgments);
  uint64_t key = (uint64_t)facts << 32 | used;
  uint32_t known = tc_memo_get(&t->usable, key);
  if (known) return known - 1;
  TcNumberSet usable = tc_numbers_common(t->numbers, facts, t->bindings);
  for (uint32_t i = 0, n = tc_numbers_count(t->numbers, used); i < n; ++i) {
    TcNumberSet of = tc_memo_get(&t->of_judgment, tc_numbers_at(t->numbers, used, i));
    usable = tc_numbers_union(t->numbers, usable, tc_numbers_common(t->numbers, facts, of));
  }
  remember(&t->usable, key, usable + 1);
  return usable;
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
  bool *reached;
  uint64_t *counts;     /* whether a name counts, for 64 names in a word */
  uint32_t *waiting;    /* by name: the first assumption that waits for it, as its place in `fact` and one more */
  uint32_t *next;       /* the one that waits behind an assumption, in the same way */
  uint32_t *todo, ntodo;
} fact_search;

static void *cleared(size_t count, size_t size) {
  void *p = tc_memory_zero(count, size);
  if (!p) tc_out_of_memory();
  return p;
}

static void count_names(const tc_contexts *t, fact_search *s, TcNumberSet names) {
  for (TcNumbersWalk w = tc_numbers_walk(names); tc_numbers_step(t->numbers, &w);) {
    uint64_t more = w.bits & ~s->counts[w.word];
    s->counts[w.word] |= more;
    for (; more; more &= more - 1)
      for (uint32_t *first = &s->waiting[w.word * 64 + tc_low_bit(more)]; *first; *first = s->next[*first - 1])
        s->todo[s->ntodo++] = *first - 1;
  }
}

/* An assumption is reached with the last name of its input. As long as one is
 * missing it waits for this one. */
static void look_at_fact(tc_contexts *t, fact_search *s, uint32_t place) {
  const tc_context *fact = numbered_context(t, s->fact[place]);
  for (TcNumbersWalk w = tc_numbers_walk(tc_names_of(t->names, fact->entries->input)); tc_numbers_step(t->numbers, &w);) {
    uint64_t missing = w.bits & ~s->counts[w.word];
    if (!missing) continue;
    uint32_t *first = &s->waiting[w.word * 64 + tc_low_bit(missing)];
    s->next[place] = *first;
    *first = place + 1;
    return;
  }
  s->reached[place] = true;
  count_names(t, s, fact->names);
}

static size_t names_end(const TcNumbers *n, TcNumberSet names) {
  return names ? (size_t)tc_numbers_at(n, names, tc_numbers_count(n, names) - 1) + 1 : 0;
}

/* Keep those of the assumptions that a question with these names can reach, or
 * all of them, in their order. `names` becomes the set of the names that count. */
static uint32_t reached_facts(tc_contexts *t, bool whole, uint32_t *fact, uint32_t count, TcNumberSet *names) {
  size_t end = names_end(t->numbers, *names);
  for (uint32_t i = 0; i < count; ++i) {
    size_t last = names_end(t->numbers, numbered_context(t, fact[i])->names);
    if (end < last) end = last;
  }
  fact_search s = {.fact = fact, .reached = cleared(count, sizeof *s.reached), .counts = cleared(end / 64 + 1, sizeof *s.counts),
                   .waiting = cleared(end, sizeof *s.waiting), .next = cleared(count, sizeof *s.next),
                   .todo = cleared(count, sizeof *s.todo)};
  count_names(t, &s, *names);
  for (uint32_t i = 0; i < count; ++i) {
    if (whole) count_names(t, &s, numbered_context(t, fact[i])->names);
    else look_at_fact(t, &s, i);
    while (s.ntodo) look_at_fact(t, &s, s.todo[--s.ntodo]);
  }
  uint32_t kept = 0, found = 0;
  for (uint32_t i = 0; i < count; ++i)
    if (whole || s.reached[i]) fact[kept++] = fact[i];
  for (size_t word = 0; word <= end / 64; ++word)
    for (uint64_t bits = s.counts[word]; bits; bits &= bits - 1) s.waiting[found++] = (uint32_t)word * 64 + tc_low_bit(bits);
  *names = tc_numbers_of(t->numbers, s.waiting, found);
  free(s.reached);
  free(s.counts);
  free(s.waiting);
  free(s.next);
  free(s.todo);
  return kept;
}

static int number_order(const void *a, const void *b) {
  uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
  return (x > y) - (x < y);
}

/* A question under names of its own. What an inference can find out about it
 * starts from its input: an assumption answers questions about its own input
 * only, and a question that comes from this one has names of it, names that
 * assumptions have given to it, and names that were opened for it. So of the
 * assumptions count those of which every name in the input counts; the names in
 * their outputs count, too. The rest of the context cannot be reached, and it is
 * left out. With `whole` everything counts.
 *
 * The question then gets the numbers 0, 1, 2, ... for the names that count, in
 * the same order. Two questions that differ in their names, or in what they
 * cannot reach, are the same question. `names` in the result is the set of the
 * names that count, so its i-th name is the name i of the question. It is zero
 * if nothing changes. */
static own_context owned_context(tc_contexts *t, bool whole, TcNumberSet facts, TcNumberSet names) {
  uint32_t known = tc_triple_get(&t->owned, whole, facts, names);
  if (known) return t->own[known - 1];
  index_facts(t);
  TcNumbers *n = t->numbers;
  TcNumberSet plain = tc_numbers_common(n, facts, t->plain), local = tc_numbers_without(n, facts, t->plain), counted = names;
  uint32_t count = 0, *fact = resize(NULL, (size_t)tc_numbers_count(n, local) + 1, sizeof *fact);
  for (TcNumbersWalk w = tc_numbers_walk(local); tc_numbers_step(n, &w);)
    for (; w.bits; w.bits &= w.bits - 1) fact[count++] = w.word * 64 + tc_low_bit(w.bits);
  if (count) count = reached_facts(t, whole, fact, count, &counted);
  own_context own = {.count = tc_numbers_count(n, counted)};
  if (tc_numbers_gap(n, counted, 0) != own.count) own.names = counted;
  if (own.names) {
    for (uint32_t i = 0; i < count; ++i) fact[i] = renamed_fact(t, own.names, fact[i], false);
    qsort(fact, count, sizeof *fact, number_order);
  }
  /* no memory for the terms of one: the question can always be asked as it stands */
  if (count && !fact[0]) own = (own_context){.context = context_of_facts(t, facts), .count = UNORDERED_NAMES};
  else {
    own.context = context_of_facts(t, tc_numbers_union(n, plain, tc_numbers_of(n, fact, count)));
    PUSH(t->own, t->nown, t->own_cap, own);
    if (t->nown > UINT32_MAX || !tc_triple_put(&t->owned, whole, facts, names, (uint32_t)t->nown)) tc_out_of_memory();
  }
  free(fact);
  return own;
}

void tc_derivation_scopes_free(TcDerivationScopes *scopes) {
  for (size_t i = 0; i < scopes->count; ++i) free(scopes->names[i]);
  free(scopes->names);
  free((void *)scopes->contexts);
  tc_contexts_free(scopes->table);
  *scopes = (TcDerivationScopes){0};
}
