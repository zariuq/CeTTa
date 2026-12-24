/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * The index of a list of inferences: which of them can answer a question, and
 * what the questions of a judgment can depend on. It is found once for all runs
 * over the list, and an inference behind the others adds what it says itself.
 *
 * Where the inferences only compare terms, a question depends on the
 * assumptions about its own judgment and about those that it can come to ask,
 * and of these on the ones that it can reach (owned_context). It can depend on
 * all of its context where an inference asks that something is not assumed or
 * not derivable, where a producer computes the answer from the context, and in
 * a run that chooses values, since a choice goes through all names of the
 * question. */

static bool enumerating(const run *r) { return r->candidate_at || r->arguments.at; }

/* Walks through the terms of an inference. A statement can nest deeply and have
 * very many equal parts: each is looked at once in a walk, by a loop. */
typedef struct {
  const tr_ctx *ctx;
  const tc_call_rule *rule;
  bool *known; /* the locals that have a value */
  term_list todo;
  TcTermMemo seen; /* by term: the last walk that has come to it */
  uint32_t walk;
} value_walk;

static void walk_to(value_walk *w, tr_term t) {
  uint32_t names;
  if (!t || tr_term_closed_scope(w->ctx, t, &names) || tc_memo_get(&w->seen, t) == w->walk) return;
  if (!tc_memo_put(&w->seen, t, w->walk)) tc_out_of_memory();
  PUSH(w->todo.items, w->todo.count, w->todo.capacity, t);
}

static void begin_walk(value_walk *w, tr_term t) {
  w->todo.count = 0;
  ++w->walk;
  walk_to(w, t);
}

static void walk_to_parts(value_walk *w, tr_term t) {
  tr_kind kind = tr_term_kind(w->ctx, t);
  if (kind == TR_APP || kind == TR_LAM)
    for (uint32_t i = 0; i < tr_term_arity(w->ctx, t); ++i) walk_to(w, tr_term_arg(w->ctx, t, i));
}

/* Whether every local of a term of the inference has a value. */
static bool has_values(value_walk *w, tr_term term) {
  for (begin_walk(w, term); w->todo.count;) {
    tr_term t = w->todo.items[--w->todo.count];
    if (tr_term_kind(w->ctx, t) == TR_LOCAL && !w->known[tr_term_index(w->ctx, t)]) return false;
    walk_to_parts(w, t);
  }
  return true;
}

/* Whether a term is a local that is applied to different names. Comparing it
 * with a value determines the local, unless the local is one that can have
 * these names itself. */
static bool applied_to_names(const tr_ctx *ctx, const tc_call_rule *rule, tr_term t) {
  tr_term head = tr_term_arg(ctx, t, 0);
  if (tr_term_kind(ctx, head) != TR_LOCAL) return false;
  bool outside = !rule->local_depths || !rule->local_depths[tr_term_index(ctx, head)];
  for (uint32_t i = 1; i < tr_term_arity(ctx, t); ++i) {
    tr_term argument = tr_term_arg(ctx, t, i);
    tr_kind kind = tr_term_kind(ctx, argument);
    if (kind != TR_BVAR && !(kind == TR_FRESH && outside)) return false;
    for (uint32_t j = 1; j < i; ++j)
      if (tr_term_arg(ctx, t, j) == argument) return false;
  }
  return true;
}

/* Give a value to each local that comparing the term with a value determines.
 * False if the term computes something: then the comparison can stay open. */
static bool determine(value_walk *w, tr_term term) {
  const tr_ctx *ctx = w->ctx;
  bool compared = true;
  for (begin_walk(w, term); w->todo.count;) {
    tr_term t = w->todo.items[--w->todo.count];
    tr_kind kind = tr_term_kind(ctx, t);
    if (kind == TR_LOCAL) w->known[tr_term_index(ctx, t)] = true;
    const char *name = kind == TR_APP ? tr_symbol_name(ctx, tr_term_symbol(ctx, t)) : "";
    if (!strcmp(name, "@text")) compared = false;
    else if (strcmp(name, "@apply")) walk_to_parts(w, t);
    else if (applied_to_names(ctx, w->rule, t)) w->known[tr_term_index(ctx, tr_term_arg(ctx, t, 0))] = true;
    else compared = false;
  }
  return compared;
}

static bool changes_have_values(value_walk *w, const tc_scope *changes, size_t count) {
  for (size_t i = 0; changes && i < count; ++i)
    if (changes[i].kind == TC_SCOPE_WITH && (!has_values(w, changes[i].with.input) || !has_values(w, changes[i].with.output)))
      return false;
  return true;
}

/* Whether the inference can come to a goal with a local that has no value yet:
 * then one is chosen for it (supply_operand, offer_instances). */
static bool can_choose(const tr_ctx *ctx, const tc_call_rule *rule) {
  if (rule->admission || rule->producer || (rule->ngoals && !rule->goals)) return false;
  bool *known = resize(NULL, (size_t)rule->locals + 1, sizeof *known);
  memset(known, 0, ((size_t)rule->locals + 1) * sizeof *known);
  value_walk w = {.ctx = ctx, .rule = rule, .known = known};
  bool ready = determine(&w, rule->input) && has_values(&w, rule->input);
  for (size_t i = 0; i < rule->ngoals && ready; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      ready = has_values(&w, g->as.call.input) &&
              changes_have_values(&w, g->as.call.scope, g->as.call.nscope);
      determine(&w, g->as.call.output);
      ready = ready && has_values(&w, g->as.call.output);
      break;
    case TC_CALL_EACH: {
      /* without a member nothing gets a value */
      bool *member = &known[g->as.each.member], before = *member;
      ready = has_values(&w, g->as.each.collection);
      *member = true;
      ready = ready && has_values(&w, g->as.each.input) &&
              changes_have_values(&w, g->as.each.scope, g->as.each.nscope);
      *member = before;
      break;
    }
    case TC_CALL_EQUATION: {
      tr_term left = g->as.equation.left, right = g->as.equation.right;
      if (has_values(&w, left)) determine(&w, right);
      else if (has_values(&w, right)) determine(&w, left);
      ready = has_values(&w, left) && has_values(&w, right);
      break;
    }
    case TC_CALL_APART:
      ready = has_values(&w, g->as.equation.left) && has_values(&w, g->as.equation.right);
      break;
    case TC_CALL_GUARD:
      ready = has_values(&w, g->as.test.guard.a) && has_values(&w, g->as.test.guard.b);
      break;
    case TC_CALL_TERM_KIND: ready = has_values(&w, g->as.shape.term); break;
    case TC_CALL_READ: determine(&w, g->as.read.pattern); break;
    case TC_CALL_READ_MEMBER:
      ready = has_values(&w, g->as.member.collection);
      determine(&w, g->as.member.pattern);
      break;
    case TC_CALL_COMPUTE: determine(&w, g->as.compute.output); break;
    default: break;
    }
  }
  ready = ready && has_values(&w, rule->output);
  for (uint32_t i = 0; rule->check_parameters && i < rule->parameters && ready; ++i) ready = known[i];
  free(known);
  free(w.todo.items);
  free(w.seen.slots);
  return !ready;
}

/* The judgment that a goal asks. */
static bool asked_judgment(const tc_call_goal *g, uint32_t *judgment) {
  switch (g->kind) {
  case TC_CALL_PREMISE:
  case TC_CALL_ABSENT: *judgment = g->as.call.judgment; return true;
  case TC_CALL_EACH: *judgment = g->as.each.judgment; return true;
  default: return false;
  }
}

static judgment_dependency *dependency_at(TcInferenceIndex *x, uint32_t judgment) {
  while (x->judgments <= judgment) {
    judgment_dependency of = {.calls = tc_numbers_add(x->numbers, 0, (uint32_t)x->judgments)};
    PUSH(x->of, x->judgments, x->judgment_cap, of);
  }
  return &x->of[judgment];
}

/* The questions of the judgment depend on this, too. */
static void add_dependency(TcInferenceIndex *x, uint32_t judgment, judgment_dependency more) {
  judgment_dependency *of = dependency_at(x, judgment), before = *of;
  of->calls = tc_numbers_union(x->numbers, of->calls, more.calls);
  of->whole |= more.whole;
  of->chooses |= more.chooses;
  of->hidden |= more.hidden;
  if (of->changed || (of->calls == before.calls && of->whole == before.whole && of->chooses == before.chooses &&
                      of->hidden == before.hidden)) return;
  of->changed = true;
  PUSH(x->changed, x->nchanged, x->changed_cap, judgment);
}

/* A judgment depends on what those depend on that its inferences ask. */
static void add_call(TcInferenceIndex *x, uint32_t judgment, uint32_t asked) {
  judgment_dependency *of = dependency_at(x, asked);
  of->askers = tc_numbers_add(x->numbers, of->askers, judgment);
  add_dependency(x, judgment, *of);
}

static void add_dependencies(TcInferenceIndex *x, const tr_ctx *ctx, const tc_call_rule *rule) {
  judgment_dependency of = {.whole = rule->producer != NULL, .chooses = can_choose(ctx, rule)};
  const tc_call_producer *p = rule->producer;
  if (p && p->calls)
    for (size_t i = 0; i < p->ncalls; ++i) add_call(x, rule->judgment, p->calls[i]);
  else of.hidden = p && p->ncalls;
  uint32_t asked;
  for (size_t i = 0; rule->goals && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    of.whole |= g->kind == TC_CALL_ABSENT || g->kind == TC_CALL_EMPTY;
    if (asked_judgment(g, &asked)) add_call(x, rule->judgment, asked);
  }
  add_dependency(x, rule->judgment, of);
}

/* Tell those that ask a judgment what has come to it, until all know. */
static void spread_dependencies(TcInferenceIndex *x) {
  while (x->nchanged) {
    judgment_dependency *at = &x->of[x->changed[--x->nchanged]], of = *at;
    at->changed = false;
    for (TcNumbersWalk w = tc_numbers_walk(of.askers); tc_numbers_step(x->numbers, &w);)
      for (; w.bits; w.bits &= w.bits - 1) add_dependency(x, w.word * 64 + tc_low_bit(w.bits), of);
  }
}

/* The index of the inferences of a run, with those that have come since it was used last. */
static TcInferenceIndex *rule_index(run *r) {
  TcInferenceIndex *x = r->index;
  if (x->count >= r->nrules && x->conclusions) return x;
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (!x->numbers) x->numbers = tc_numbers_new();
  if (!x->conclusions && !(x->conclusions = tc_conclusions_new(ctx, settled_form))) tc_out_of_memory();
  for (; x->count < r->nrules; ++x->count) {
    if (r->views.only_cited && r->views.only_cited(r->views.data, x->count)) continue;
    const tc_call_rule *rule = &r->rules[x->count];
    if (!tc_conclusions_add(x->conclusions, rule->judgment, rule->input, x->count + 1)) tc_out_of_memory();
    add_dependencies(x, ctx, rule);
  }
  spread_dependencies(x);
  return x;
}

static judgment_dependency dependency_of(run *r, uint32_t judgment) {
  TcInferenceIndex *x = rule_index(r);
  judgment_dependency of = judgment < x->judgments ? x->of[judgment] :
                           (judgment_dependency){.calls = tc_numbers_add(x->numbers, 0, judgment)};
  const tr_state *s = r->snapshot;
  of.whole |= !compares_as_written(s) || tr_state_rational(s) || (of.chooses && (enumerating(r) || r->candidates.values));
  return of;
}

/* A question that must have no answer is decided before the one that asks it:
 * it can never come to ask the judgment of this one. Each judgment that it can
 * ask costs a unit of work. */
static bool descends(run *r, uint32_t from, uint32_t to) {
  judgment_dependency of = dependency_of(r, to);
  const TcNumbers *n = r->index->numbers;
  if (of.hidden || tc_numbers_has(n, of.calls, from)) return false;
  size_t asked = tc_numbers_count(n, of.calls);
  if (asked > r->work) {
    r->work = 0;
    r->cut = true;
    return false;
  }
  r->work -= asked;
  return true;
}

/* Give the question of a premise names of its own. The assumptions are those
 * of its whole context. Returns the names under which its answers are read. */
static TcNumberSet own_question(run *r, request *question, TcNumberSet facts) {
  tc_contexts *t = r->contexts;
  judgment_dependency of = dependency_of(r, question->judgment);
  own_context own = owned_context(t, of.whole, of.whole ? facts : usable_facts(t, facts, r->index->numbers, of.calls),
                                  tc_names_of(t->names, question->input));
  tr_term input = renamed_term(t, own.names, question->input, false);
  if (!input) { /* no memory for it */
    question->context = context_of_facts(t, facts);
    return 0;
  }
  question->input = input;
  question->context = own.context;
  return own.names;
}

static void clear_index(TcInferenceIndex *x) {
  tc_numbers_free(x->numbers);
  free(x->of);
  free(x->changed);
  tc_conclusions_free(x->conclusions);
  free(x->arity);
  tc_closed_free(x->closed);
}

TcInferenceIndex *tc_inference_index_new(void) { return calloc(1, sizeof(TcInferenceIndex)); }

void tc_inference_index_free(TcInferenceIndex *index) {
  if (index) clear_index(index);
  free(index);
}
