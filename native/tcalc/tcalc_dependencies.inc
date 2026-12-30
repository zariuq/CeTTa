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

static bool supplied_first(const run *r) { return r->views.first && r->views.supplied_first; }
static bool enumerating(const run *r) { return r->candidate_at || (r->enumerates && !supplied_first(r)); }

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

/* The locals of the inference that a step does not show: neither its input does, nor what it cites, reads or computes.
 * A derivation gives their values. The set has their numbers. */
static TcNumberSet not_shown(TcNumbers *numbers, const tr_ctx *ctx, const tc_call_rule *rule) {
  bool *known = resize(NULL, (size_t)rule->locals + 1, sizeof *known);
  memset(known, 0, ((size_t)rule->locals + 1) * sizeof *known);
  value_walk w = {.ctx = ctx, .rule = rule, .known = known};
  determine(&w, rule->input);
  for (size_t i = 0; rule->goals && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      determine(&w, g->as.call.input);
      determine(&w, g->as.call.output);
      break;
    case TC_CALL_READ: determine(&w, g->as.read.pattern); break;
    case TC_CALL_READ_MEMBER: determine(&w, g->as.member.pattern); break;
    case TC_CALL_COMPUTE: determine(&w, g->as.compute.output); break;
    default: break;
    }
  }
  TcNumberSet set = 0;
  for (uint32_t i = 0; i < rule->locals; ++i)
    if (!known[i]) set = tc_numbers_add(numbers, set, i);
  free(known);
  free(w.todo.items);
  free(w.seen.slots);
  return set;
}

/* All locals of a term get values. */
static void give_values(value_walk *w, tr_term term) {
  for (begin_walk(w, term); w->todo.count;) {
    tr_term t = w->todo.items[--w->todo.count];
    if (tr_term_kind(w->ctx, t) == TR_LOCAL) w->known[tr_term_index(w->ctx, t)] = true;
    walk_to_parts(w, t);
  }
}

/* The locals that have values when the inference comes to this goal, if its question and all answers before it have no
 * unknowns. What a condition is about counts, since a derivation says it (note_condition). What an EACH expects of its
 * answers does not: there can be no members. The set has their numbers. */
static TcNumberSet determined_before(TcNumbers *numbers, const tr_ctx *ctx, const tc_call_rule *rule, size_t goal) {
  bool *known = resize(NULL, (size_t)rule->locals + 1, sizeof *known);
  memset(known, 0, ((size_t)rule->locals + 1) * sizeof *known);
  value_walk w = {.ctx = ctx, .rule = rule, .known = known};
  determine(&w, rule->input);
  for (size_t i = 0; i < goal; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      determine(&w, g->as.call.input);
      determine(&w, g->as.call.output);
      break;
    case TC_CALL_ABSENT:
      give_values(&w, g->as.call.input);
      for (size_t k = 0; g->as.call.scope && k < g->as.call.nscope; ++k) {
        if (g->as.call.scope[k].kind != TC_SCOPE_WITH) continue;
        give_values(&w, g->as.call.scope[k].with.input);
        give_values(&w, g->as.call.scope[k].with.output);
      }
      break;
    case TC_CALL_EACH: {
      bool member = known[g->as.each.member];
      determine(&w, g->as.each.input);
      known[g->as.each.member] = member;
      break;
    }
    case TC_CALL_EQUATION:
      if (has_values(&w, g->as.equation.left)) determine(&w, g->as.equation.right);
      else if (has_values(&w, g->as.equation.right)) determine(&w, g->as.equation.left);
      break;
    case TC_CALL_APART:
      give_values(&w, g->as.equation.left);
      give_values(&w, g->as.equation.right);
      break;
    case TC_CALL_GUARD:
      give_values(&w, g->as.test.guard.a);
      give_values(&w, g->as.test.guard.b);
      break;
    case TC_CALL_TERM_KIND: give_values(&w, g->as.shape.term); break;
    case TC_CALL_READ: determine(&w, g->as.read.pattern); break;
    case TC_CALL_READ_MEMBER: determine(&w, g->as.member.pattern); break;
    case TC_CALL_COMPUTE: determine(&w, g->as.compute.output); break;
    default: break;
    }
  }
  TcNumberSet set = 0;
  for (uint32_t i = 0; i < rule->locals; ++i)
    if (known[i]) set = tc_numbers_add(numbers, set, i);
  free(known);
  free(w.todo.items);
  free(w.seen.slots);
  return set;
}

/* Whether these locals are all that the term has. */
static bool determines(const tr_ctx *ctx, const tc_call_rule *rule, const TcNumbers *numbers, TcNumberSet determined, tr_term term) {
  bool *known = resize(NULL, (size_t)rule->locals + 1, sizeof *known);
  for (uint32_t i = 0; i < rule->locals; ++i) known[i] = tc_numbers_has(numbers, determined, i);
  value_walk w = {.ctx = ctx, .rule = rule, .known = known};
  bool all = has_values(&w, term);
  free(known);
  free(w.todo.items);
  free(w.seen.slots);
  return all;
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

typedef struct owned_question {
  uint32_t judgment, how;
  TcNumberSet facts, names;
  own_context own; /* without a context where nothing is kept */
} owned_question;
enum { OWNED_PLACES = 1024 };

/* A context that was found is right as long as the inferences for no judgment say something new and the table of contexts
 * stays. */
static void forget_owned(TcInferenceIndex *x) {
  if (x->owned) memset(x->owned, 0, OWNED_PLACES * sizeof *x->owned);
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
  of->given |= more.given;
  of->grows_context |= more.grows_context;
  if (of->calls != before.calls) of->used = of->among = 0;
  if (of->changed || (of->calls == before.calls && of->whole == before.whole && of->chooses == before.chooses &&
                      of->hidden == before.hidden && of->given == before.given &&
                      of->grows_context == before.grows_context)) return;
  of->changed = true;
  PUSH(x->changed, x->nchanged, x->changed_cap, judgment);
}

/* A judgment depends on what those depend on that its inferences ask. */
static void add_call(TcInferenceIndex *x, uint32_t judgment, uint32_t asked) {
  judgment_dependency *of = dependency_at(x, asked);
  of->askers = tc_numbers_add(x->numbers, of->askers, judgment);
  add_dependency(x, judgment, *of);
}

static void add_dependencies(TcInferenceIndex *x, const tr_ctx *ctx, const tc_call_rule *rule, bool given) {
  judgment_dependency of = {.whole = rule->producer != NULL, .chooses = can_choose(ctx, rule), .given = given};
  of.grows_context = rule->fresh != 0;
  const tc_call_producer *p = rule->producer;
  if (p && p->calls)
    for (size_t i = 0; i < p->ncalls; ++i) {
      add_call(x, rule->judgment, p->calls[i]);
      x->of[p->calls[i]].read_by_producer = true;
    }
  else of.hidden = p && p->ncalls;
  uint32_t asked;
  for (size_t i = 0; rule->goals && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    of.whole |= g->kind == TC_CALL_ABSENT || g->kind == TC_CALL_EMPTY;
    if (g->kind == TC_CALL_PREMISE) of.grows_context |= g->as.call.nscope != 0;
    if (g->kind == TC_CALL_EACH) of.grows_context |= g->as.each.nscope != 0;
    if (asked_judgment(g, &asked)) add_call(x, rule->judgment, asked);
    const tc_scope *sc = g->kind == TC_CALL_EACH
                             ? g->as.each.scope
                             : (g->kind == TC_CALL_PREMISE || g->kind == TC_CALL_ABSENT ? g->as.call.scope : NULL);
    size_t nsc = g->kind == TC_CALL_EACH
                     ? g->as.each.nscope
                     : (g->kind == TC_CALL_PREMISE || g->kind == TC_CALL_ABSENT ? g->as.call.nscope : 0);
    for (size_t k = 0; sc && k < nsc; ++k)
      if (sc[k].kind == TC_SCOPE_WITH && sc[k].with.family != TC_CALL_BINDING)
        dependency_at(x, sc[k].with.judgment)->assumable = true;
  }
  add_dependency(x, rule->judgment, of);
  x->of[rule->judgment].produced |= rule->producer != NULL;
}

/* Tell those that ask a judgment what has come to it, until all know. */
static void spread_dependencies(TcInferenceIndex *x) {
  if (x->nchanged) forget_owned(x);
  while (x->nchanged) {
    judgment_dependency *at = &x->of[x->changed[--x->nchanged]], of = *at;
    at->changed = false;
    for (TcNumbersWalk w = tc_numbers_walk(of.askers); tc_numbers_step(x->numbers, &w);)
      for (; w.bits; w.bits &= w.bits - 1) add_dependency(x, w.word * 64 + tc_low_bit(w.bits), of);
  }
}

static TcHead head_in_judgment(const void *owner, const TcTerms *terms, TcTerm term, bool whole) {
  (void)owner;
  return tc_operation_head(terms, term, whole, plain_operation);
}

/* The index of the inferences of a run, with those that have come since it was used last. */
static TcInferenceIndex *rule_index(run *r) {
  TcInferenceIndex *x = r->index;
  if (x->count >= r->nrules && x->conclusions) return x;
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (!x->numbers) x->numbers = tc_numbers_new();
  if (!x->conclusions && !(x->conclusions = tc_conclusions_new(tr_ctx_table(ctx), head_in_judgment, NULL, false))) tc_out_of_memory();
  for (; x->count < r->nrules; ++x->count) {
    if (r->views.only_cited && r->views.only_cited(r->views.data, x->count)) continue;
    const tc_call_rule *rule = &r->rules[x->count];
    meet_inference(x, tr_ctx_table(ctx), rule);
    if (!tc_conclusions_add(x->conclusions, rule->judgment, rule->input, x->count + 1)) tc_out_of_memory();
    add_dependencies(x, ctx, rule, x->count + r->views.lines >= r->nrules);
    x->sought = x->count + 1;
    x->of[rule->judgment].concluded = true;
    x->reads_proofs |= rule->producer && rule->producer->ncalls;
  }
  spread_dependencies(x);
  return x;
}

/* Whether an unknown that nothing determines is given values. They can come from the whole context. */
static bool values_offered(const run *r) { return enumerating(r) || r->candidates.values; }

static judgment_dependency dependency_of(run *r, uint32_t judgment) {
  TcInferenceIndex *x = rule_index(r);
  judgment_dependency of = judgment < x->judgments ? x->of[judgment] :
                           (judgment_dependency){.calls = tc_numbers_add(x->numbers, 0, judgment)};
  of.whole |= r->whole || (of.chooses && values_offered(r));
  return of;
}

/* The judgments that a question of this one can come to ask, as far as something has been assumed about them: a set of
 * the table of contexts. It is found again when something is assumed about another one. */
static TcNumberSet usable_judgments(run *r, uint32_t judgment) {
  TcInferenceIndex *x = rule_index(r);
  tc_contexts *t = r->contexts;
  index_facts(t);
  judgment_dependency *of = dependency_at(x, judgment);
  if (t != x->contexts) return tc_numbers_shared(t->numbers, t->judgments, x->numbers, of->calls);
  if (of->among != t->judgments) {
    of->used = tc_numbers_shared(t->numbers, t->judgments, x->numbers, of->calls);
    of->among = t->judgments;
  }
  return of->used;
}

/* Whether something is assumed that an answer to a question of the judgment could come from: about the judgment itself,
 * or about one that its inferences can come to ask. A binding is nothing of this kind. */
static bool uses_context(run *r, uint32_t judgment, const tc_context *context) {
  if (!context->count) return false;
  const judgment_dependency *of = dependency_at(rule_index(r), judgment);
  return of->whole || tc_numbers_shared(r->contexts->numbers, context->judgments, r->index->numbers, of->calls);
}

/* Whether questions of the judgment are answered without an inference where this is assumed. What is assumed, or a line
 * that was given, can say more than the inferences. */
static bool computes_under(run *r, uint32_t judgment, const tc_context *context) {
  return r->views.computed && r->views.computes(r->views.data, judgment, TR_NONE) &&
         !dependency_at(rule_index(r), judgment)->given && !uses_context(r, judgment, context);
}

/* Whether an inference ends at its first premise: there is no inference for what that asks, and the question has no
 * assumption about it. Where terms are compared as they are written, `input` is that of the question. If the premise
 * asks about the same, then only an assumption about this answers it. */
static bool ends_at_once(run *r, const tc_context *context, const tc_call_rule *rule, tr_term input) {
  if (!rule->ngoals || !rule->goals || rule->goals[0].kind != TC_CALL_PREMISE) return false;
  const tc_call_goal *first = rule->goals;
  uint32_t asked = first->as.call.judgment;
  if (r->index->of[asked].concluded) return false;
  for (size_t i = 0; i < first->as.call.nscope; ++i)
    if (!first->as.call.scope || first->as.call.scope[i].kind != TC_SCOPE_RESET) return false;
  tc_contexts *t = r->contexts;
  if (!tc_numbers_has(t->numbers, context->judgments, asked)) return true;
  if (!input || first->as.call.input != rule->input) return false;
  index_facts(t);
  return !tc_numbers_shared(t->numbers, context->facts, t->numbers, tc_memo_get(&t->answering, question_key(asked, input)));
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

/* The context of a question. Its judgment, the names in its input, the assumptions around it, whether values are
 * offered and whether the state compares terms as they are written decide it, with the inferences. Questions have the
 * same few of them again and again, so the index keeps the last one for each place of a small table. */
static own_context context_of_question(run *r, uint32_t judgment, TcNumberSet facts, TcNumberSet names) {
  TcInferenceIndex *x = rule_index(r);
  tc_contexts *t = r->contexts;
  uint32_t mixed = (judgment * UINT32_C(0x9e3779b1) ^ facts) * UINT32_C(0x85ebca77) ^ names * UINT32_C(0xc2b2ae3d);
  owned_question *kept = NULL;
  uint32_t how = values_offered(r) | (uint32_t)r->whole << 1;
  if (t == x->contexts) {
    if (!x->owned && !(x->owned = tc_memory_zero(OWNED_PLACES, sizeof *x->owned))) tc_out_of_memory();
    kept = &x->owned[(mixed ^ mixed >> 15) % OWNED_PLACES];
    if (kept->own.context && kept->judgment == judgment && kept->facts == facts && kept->names == names && kept->how == how)
      return kept->own;
  }
  bool whole = dependency_of(r, judgment).whole;
  own_context own = owned_context(t, whole, whole ? 0 : usable_judgments(r, judgment), facts, names);
  if (kept && own.count != UNORDERED_NAMES) *kept = (owned_question){judgment, how, facts, names, own};
  return own;
}

/* Give the question of a premise names of its own. The assumptions are those
 * of its whole context. The names in the result are those under which its
 * answers are read. */
static own_context own_question(run *r, uint32_t judgment, tr_term *input, TcNumberSet facts) {
  tc_contexts *t = r->contexts;
  TcNumberSet names = tc_names_of(t->names, *input);
  if (!facts && !names) return (own_context){.context = empty_context(t)};
  own_context own = context_of_question(r, judgment, facts, names);
  tr_term renamed = renamed_closed(t, own.names, *input, false);
  /* no memory for it: the question can be asked as it stands */
  if (!renamed) return (own_context){.context = context_of_facts(t, facts), .count = UNORDERED_NAMES};
  *input = renamed;
  return own;
}

/* All that was found out about the inferences. */
static void forget_inferences(TcInferenceIndex *x) {
  forget_kept(x);
  tc_numbers_free(x->numbers);
  free(x->of);
  free(x->changed);
  tc_conclusions_free(x->conclusions);
  free(x->arity);
  free(x->unseen.slots);
  free(x->before.slots);
  free_stack_program(x->stack);
  forget_owned(x);
  *x = (TcInferenceIndex){.reader = x->reader, .terms = x->terms, .closed = x->closed, .contexts = x->contexts,
                          .owned = x->owned, .kept = x->kept};
}

/* The table of contexts for the runs over these inferences. What a context is does not depend on a run, so the next one
 * finds it again. A table that has become large is let go. */
static tc_contexts *lasting_contexts(TcInferenceIndex *x, tr_ctx *ctx) {
  enum { MOST_CONTEXTS = 1 << 16 };
  if (x->contexts && x->contexts->count > MOST_CONTEXTS) let_go_of_contexts(x);
  if (!x->contexts) x->contexts = tc_contexts_new(ctx);
  return tc_contexts_shared(x->contexts);
}

static void let_go_of_contexts(TcInferenceIndex *x) {
  forget_kept(x);
  tc_contexts_free(x->contexts);
  x->contexts = NULL;
  forget_owned(x);
  for (size_t i = 0; i < x->judgments; ++i) x->of[i].used = x->of[i].among = 0;
}

static void clear_index(TcInferenceIndex *x) {
  let_go_of_contexts(x);
  free(x->owned);
  x->owned = NULL;
  forget_inferences(x);
  tc_closed_free(x->closed);
  if (x->terms) tc_remove_reader(x->terms, &x->reader);
}

/* An inference that no question looks for has been passed over, and only its arity can be known. If one of the others
 * is gone everything is found out again. */
void tc_inference_index_shorten(TcInferenceIndex *x, size_t count, size_t before) {
  if (x->sought > count) forget_inferences(x);
  if (x->count > count) x->count = count;
  for (size_t i = count; i < before && i < x->arities; ++i) x->arity[i] = 0;
}

TcInferenceIndex *tc_inference_index_new(void) { return calloc(1, sizeof(TcInferenceIndex)); }

void tc_inference_index_free(TcInferenceIndex *index) {
  if (index) clear_index(index);
  free(index);
}
