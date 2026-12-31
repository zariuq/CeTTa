/* Part of the scoped inference service. See tcalc_inference.c and reference/LICENSE. */

/* What is known of a step, the last three once it has been replayed. */
typedef struct {
  bool needed;        /* the last step rests on it */
  bool needs_absence; /* an inference of its derivation asks that something is not assumed or not derivable */
  bool open;          /* it uses a name that its context does not bind */
} replayed_step;

typedef struct {
  const tc_call_evidence *nodes;
  const tc_context *const *contexts;
  TcNumberSet *const *names; /* under which each step cites its parents, see TcDerivationScopes */
  bool fewer; /* a step can assume less than the premise that cites it */
  replayed_step *steps;
  /* The statements of the present inference that no step has: what it assumes
   * for a premise and the cited step does not have, what it asks to be absent,
   * and what it assumes for that. */
  tc_assumption *unseen;
  size_t nunseen, unseen_cap;
} replayed_derivation;

/* Whether the cited step binds each name that it has and that the premise with
 * these assumptions binds. An answer has no other names than its question. */
static bool keeps_bindings(tc_contexts *t, const tc_context *cited, tr_term input, TcNumberSet names, TcNumberSet facts) {
  TcNumbers *n = t->numbers;
  TcNumberSet used = tc_numbers_union(n, cited->names, tc_names_of(t->names, input));
  TcNumberSet bindings = tc_numbers_common(n, facts, t->bindings);
  for (uint32_t i = 0, k = tc_numbers_count(n, used); i < k; ++i) {
    uint32_t name = tc_numbers_at(n, used, i);
    if (context_binding(cited, name)) continue;
    if (names) name = tc_numbers_at(n, names, name);
    if (tc_numbers_common(n, bindings, tc_memo_get(&t->binding, name))) return false;
  }
  return true;
}

/* What is derived from some assumptions is derived from more, and what is
 * derived under some names is derived under others in the same order. So a step
 * can assume less than its premise, and have other names. Three things have to
 * be seen to.
 *
 * An inference that asks that something is not assumed or not derivable is
 * right in its own context only, and so is what rests on it.
 *
 * A step that uses a name has its binding if the premise has it: the sort of
 * the name decides which inferences are right.
 *
 * The statement speaks of sequents in which each term has its sort. Here a
 * term can be anything, so what an inference assumes has to be formed even
 * where the step leaves it out. The names in it have the sorts at which the
 * inference binds them there, so these bindings are looked at with it. */
static bool premise_context(run *r, replayed_derivation *d, size_t at, size_t cited, TcNumberSet names,
                            const tc_scope *changes, size_t nchanges, const tc_assumption *added, size_t nadded) {
  tc_contexts *t = r->contexts;
  const replayed_step *step = &d->steps[cited];
  TcNumberSet facts = changed_facts(t, d->contexts[at]->facts, changes, nchanges, added), own;
  if (!placed_facts(t, names, d->contexts[cited], &own)) return false;
  if (d->fewer && !step->needs_absence ? !tc_numbers_within(t->numbers, own, facts) : own != facts) return false;
  tell_unseen(t, 0, own, added, nadded, &d->unseen, &d->nunseen, &d->unseen_cap);
  index_facts(t);
  return !step->open || keeps_bindings(t, d->contexts[cited], d->nodes[cited].input, names, facts);
}

static bool replay_premise(run *r, frame *f, replayed_derivation *d, size_t at, size_t *parent,
                            const tc_call_goal *goal, const tc_replay_observer *observer) {
  const tc_call_evidence *node = &d->nodes[at];
  if (*parent == node->nparents) return false;
  size_t port = *parent;
  size_t cited = node->parents[(*parent)++];
  if (!cited || cited > at) return false;
  citation child = {.step = d->nodes[cited - 1], .context = d->contexts[cited - 1],
                    .names = d->names && d->names[at] ? d->names[at][port] : 0};
  child.step.input = renamed_term(r->contexts, child.names, child.step.input, true);
  child.step.output = renamed_term(r->contexts, child.names, child.step.output, true);
  if (!child.step.input || !child.step.output) return false;
  bool each = goal->kind == TC_CALL_EACH;
  uint32_t judgment = each ? goal->as.each.judgment : goal->as.call.judgment;
  tr_term input = each ? goal->as.each.input : goal->as.call.input;
  tr_term output = each ? goal->as.each.output : goal->as.call.output;
  const tc_scope *scope = each ? goal->as.each.scope : goal->as.call.scope;
  size_t nscope = each ? goal->as.each.nscope : goal->as.call.nscope;
  if (child.step.judgment != judgment || !changes_given(r, scope, nscope)) return false;
  tc_assumption few[FEW_CHANGES], *added = nscope <= FEW_CHANGES ? few : resize(NULL, nscope, sizeof *added);
  size_t nadded;
  tr_term asked;
  /* The child's own match can depend on its written representative.
   * At the call boundary compare its value with the instantiated request. */
  bool matches = premise_question(r, f, judgment, input, &child, NULL, scope, nscope, &asked, added, &nadded) &&
                 same_value(r, child.step.input, asked) &&
                 premise_context(r, d, at, cited - 1, child.names, scope, nscope, added, nadded) &&
                 match_stated(r, f, judgment, output, child.step.output);
  if (matches && observer && observer->premise) {
    tc_premise_instance_view view = {.node = at, .port = port, .cited = cited,
      .first_fresh = f->first_name, .openings = goal->openings, .nopenings = goal->nopenings,
      .changes = scope, .nchanges = nscope, .withs = added, .nwiths = nadded};
    matches = observer->premise(observer->data, &view);
    if (!matches) r->undecided = true;
  }
  if (added != few) free(added);
  if (matches && d->steps[cited - 1].needs_absence && used_deeper(r, f)) {
    r->undecided = true;
    return false;
  }
  return matches;
}

static bool replay_absence(run *r, frame *f, const tc_call_goal *g, replayed_derivation *d, size_t at);

/* The value that a step records for a local. On a branch the local is a variable that stands for a function. */
static bool take_binding(run *r, frame *f, tc_call_binding binding) {
  if (!on_a_branch(r, f, binding.local)) {
    tr_term local = tr_local(tr_state_ctx(r->snapshot), binding.local);
    TcClosedAnswer taken = match_values(r, f, local, binding.value);
    if (taken != TC_CLOSED_OPEN) return taken == TC_CLOSED_YES;
  }
  return open_world(r, f) && equalize(r, f, f->locals[binding.local], binding.value);
}

static bool replay_rule(run *r, frame *f, replayed_derivation *d, size_t at, const tc_replay_observer *observer) {
  const tc_call_evidence *node = &d->nodes[at];
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  size_t parent = 0, read_at = 0, member_at = 0;
  if (node->nbindings > rule->locals) return false;
  for (size_t i = 0; i < node->nbindings; ++i) {
    if (!pay(r)) return false;
    tc_call_binding binding = node->bindings[i];
    uint32_t names;
    if (binding.local >= rule->locals || !tr_term_closed_scope(ctx, binding.value, &names) ||
        names > r->requests[f->request].names || !term_visible(r, f, binding.value, false))
      return false;
    for (size_t j = 0; j < i; ++j)
      if (!pay(r) || node->bindings[j].local == binding.local) return false;
    if (!take_binding(r, f, binding)) return false;
  }
  if (!match_stated(r, f, rule->judgment, rule->input, node->input)) return false;
  for (; f->next < rule->ngoals; ++f->next) {
    if (!pay(r)) return false;
    const tc_call_goal *g = &rule->goals[f->next];
    switch (g->kind) {
    case TC_CALL_CUTOFF:
      return false;
    case TC_CALL_PREMISE:
      if (!replay_premise(r, f, d, at, &parent, g, observer)) return false;
      break;
    case TC_CALL_ABSENT:
      if (!replay_absence(r, f, g, d, at)) return false;
      break;
    case TC_CALL_EACH: {
      uint32_t local = g->as.each.member;
      tr_term collection;
      if (local >= rule->locals || !operand_value(r, f, UINT32_MAX, g->as.each.collection, &collection) ||
          !term_visible(r, f, collection, true)) return false;
      f->each_list = carrier_members(r, f, &g->as.each.carrier, collection);
      if (!f->each_list) return false;
      f->each_saved = f->locals[local];
      for (uint32_t i = 0; i < tr_term_arity(ctx, f->each_list); ++i) {
        if (!pay(r)) return false;
        f->locals[local] = tr_term_arg(ctx, f->each_list, i);
        if (!replay_premise(r, f, d, at, &parent, g, observer)) return false;
      }
      f->locals[local] = f->each_saved;
      f->each_list = TR_NONE;
      break;
    }
    case TC_CALL_EQUATION: {
      tr_term a = g->as.equation.left, b = g->as.equation.right;
      TcClosedAnswer equal = or_world(r, f, equal_values(r, f, g->as.equation));
      if (equal == TC_CLOSED_NO) return false;
      if (equal == TC_CLOSED_OPEN &&
          (!replayed_pattern(r, f, &a) || !replayed_pattern(r, f, &b) || !equalize(r, f, a, b))) return false;
      break;
    }
    case TC_CALL_APART:
      if (!apart(r, f, g->as.equation, NULL)) return false;
      break;
    case TC_CALL_GUARD:
      if (!check_guard(r, f, g, NULL)) return false;
      break;
    case TC_CALL_TERM_KIND: {
      tr_term value;
      if (!operand_value(r, f, UINT32_MAX, g->as.shape.term, &value) || tr_term_kind(ctx, value) != g->as.shape.kind)
        return false;
      break;
    }
    case TC_CALL_EMPTY:
      if ((g->as.empty.nfamilies && !g->as.empty.families) || !lacks_families(r->contexts, d->contexts[at], g)) return false;
      break;
    case TC_CALL_COMPUTE: {
      tr_term input, value;
      if (!operand_value(r, f, UINT32_MAX, g->as.compute.input, &input) ||
          !provide(r, f, g->as.compute.name, input, &value) ||
          !match_replayed(r, f, g->as.compute.output, value)) return false;
      break;
    }
    case TC_CALL_READ: {
      if (read_at == node->nreads) return false;
      tr_occ occurrence = node->reads[read_at++];
      uint32_t space;
      tr_term pattern = g->as.read.pattern;
      if (!open_world(r, f) || !tr_occ_space(f->world, occurrence, &space) || space != g->as.read.space ||
          !replayed_pattern(r, f, &pattern) || !pattern) return false;
      tr_use use = {pattern, occurrence};
      tr_firing step = {.reads = &use, .nreads = 1};
      if (!admit(r, f, &step, NULL, NULL)) return false;
      break;
    }
    case TC_CALL_READ_MEMBER: {
      if (member_at == node->nmember_reads) return false;
      uint32_t position = node->member_reads[member_at++].position;
      tr_term collection;
      if (!operand_value(r, f, UINT32_MAX, g->as.member.collection, &collection) ||
          !term_visible(r, f, collection, true)) return false;
      tr_term members = carrier_members(r, f, &g->as.member.carrier, collection);
      if (!members || position >= tr_term_arity(ctx, members) ||
          !match_replayed(r, f, g->as.member.pattern, tr_term_arg(ctx, members, position))) return false;
      break;
    }
    default:
      r->undecided = true;
      return false;
    }
  }
  tr_term output;
  return parent == node->nparents && read_at == node->nreads && member_at == node->nmember_reads &&
         operand_value(r, f, rule->judgment, rule->output, &output) && same_value(r, output, node->output);
}

static bool observe_instance(run *r, frame *f, size_t node, const tc_replay_observer *observer) {
  if (!observer || !observer->observe) return true;
  uint32_t count = r->rules[f->rule].locals;
  tr_term *values = count ? resize(NULL, count, sizeof *values) : NULL;
  for (uint32_t i = 0; i < count; ++i)
    if (!resolved_local(r, f, i, &values[i])) values[i] = TR_NONE;
  bool ok = observer->observe(observer->data, node, f->rule, values, count);
  free(values);
  return ok;
}

/* The input of the outermost question has exactly the names that the caller
 * supplies in its context. */
static bool root_visible(const run *r, const tc_context *given, tr_term input) {
  return names_visible(r, input, (name_scope){.visible = given->names});
}

/* The root stands in the context of its caller. */
static bool replay_root_scope(const run *r, const tc_call_evidence *root, const tc_context *given,
                              const tc_context *caller) {
  uint32_t names;
  return given->closed && tr_term_closed_scope(tr_state_ctx(r->snapshot), root->input, &names) &&
         given->facts == caller->facts && root_visible(r, given, root->input);
}

/* The question of a node: its input, its context, and the names that they
 * use. False if one of its terms has an unknown or a loose index, or its
 * output a name above all of these. */
static bool replayed_question(const run *r, const tc_call_evidence *node, const tc_context *context, request *q) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t names, outputs;
  if (!context->closed || !tr_term_closed_scope(ctx, node->input, &names) ||
      !tr_term_closed_scope(ctx, node->output, &outputs)) return false;
  *q = (request){.judgment = node->judgment, .input = node->input, .context = context, .ctx = context->entries,
                 .nctx = context->count};
  record_names(r, q);
  return outputs <= q->names;
}

/* A parent that is no earlier step is refused by the replay. */
static void find_needed(const tc_call_evidence *nodes, size_t count, replayed_step *steps) {
  steps[count - 1].needed = true;
  for (size_t at = count; at--;)
    for (size_t i = 0; steps[at].needed && nodes[at].parents && i < nodes[at].nparents; ++i) {
      size_t parent = nodes[at].parents[i];
      if (parent && parent <= at) steps[parent - 1].needed = true;
    }
}

static bool rests_on_absence(const run *r, const tc_call_evidence *node, const replayed_step *steps) {
  for (size_t i = 0; i < node->nparents; ++i)
    if (steps[node->parents[i] - 1].needs_absence) return true;
  return asks_absence(r, node);
}

/* A number that no name of the question has costs a step of its own, since a
 * derivation can leave out as many as it likes. */
static bool pay_names(run *r, const request *q, uint32_t top) {
  uint32_t count = top - tr_names(r->snapshot);
  size_t missing = count - tc_numbers_count(r->contexts->numbers, q->visible);
  if (missing > r->work || UINT32_MAX - r->root_level <= count) return false;
  r->work -= missing;
  return true;
}

/* The step says that its answer is computed: so it is computed again. */
static tr_verdict replay_computed(run *r, const tc_call_evidence *node) {
  if (!r->views.computed || node->produced || node->nparents || node->nreads || node->nmember_reads || node->nfresh ||
      node->nbindings || node->ncomputations || node->nabsences || node->nscope_uses) return TR_REFUSED;
  tr_term output;
  tr_verdict found = r->views.computed(r->views.data, node->judgment, node->input, &r->work, &output);
  if (found == TR_BUDGET_EXHAUSTED) note_limit(r);
  return found == TR_ADMITTED && same_value(r, output, node->output) ? TR_ADMITTED : TR_REFUSED;
}

tr_verdict tc_replay_with_views(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, tc_contexts *table,
                                     const tc_context *const *contexts, TcNumberSet *const *names, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer, TcInputViews views, bool fewer) {
  if (!snapshot || !work || !count || !nodes || !table || !contexts || (ncontext && !context) || (nrules && !rules) ||
      (nproviders && !providers)) return TR_REFUSED;
  if (observer && observer->formation.requirements) return TR_NO_VERDICT;
  tc_memory_reserve();
  uint32_t base = tr_names(snapshot);
  request goal;
  TcTermMemo context_asks = {0};
  run r = {.views = views, .snapshot = snapshot, .rules = rules, .nrules = nrules, .providers = providers,
           .nproviders = nproviders, .work = *work, .requests = &goal, .contexts = table, .context_asks = &context_asks,
           .own_names = views.own_names && !base};
  r.terms = tr_ctx_table(tr_state_ctx(snapshot));
  r.index = views.index ? views.index : &r.own_index;
  if (observer) r.candidates.formation = observer->formation;
  const tc_context *caller = tc_context_of(table, NULL, context, ncontext);
  if (!replay_root_scope(&r, &nodes[count - 1], contexts[count - 1], caller)) return TR_REFUSED;
  r.closed = closed_terms(r.index, snapshot);
  replayed_derivation derivation = {.nodes = nodes, .contexts = contexts, .names = names, .fewer = fewer,
                                    .steps = resize(NULL, count, sizeof *derivation.steps)};
  memset(derivation.steps, 0, count * sizeof *derivation.steps);
  find_needed(nodes, count, derivation.steps);
  if (views.asks) r.answers = resize(NULL, count, sizeof *r.answers);
  for (uint32_t i = 0; i < base; ++i) {
    uint32_t level = tr_state_name_level(snapshot, i);
    if (level > r.root_level) r.root_level = level;
  }
  tr_verdict verdict = TR_ADMITTED;
  for (size_t at = 0; at < count && verdict == TR_ADMITTED; ++at) {
    if (!pay(&r)) { verdict = TR_BUDGET_EXHAUSTED; break; }
    r.chosen = false;
    if (views.apart_at) r.views.apart = views.apart_at[at] ? views.apart : NULL;
    const tc_call_evidence *node = &nodes[at];
    rule_values values = {.items = values.few};
    derivation.nunseen = 0;
    if ((node->nparents && !node->parents) || (node->nreads && !node->reads) ||
        (node->nmember_reads && !node->member_reads) ||
        (node->nbindings && (!node->bindings || node->assumed || node->produced)) ||
        !replayed_question(&r, node, contexts[at], &goal)) {
      verdict = TR_REFUSED;
      break;
    }
    verdict = TR_REFUSED;
    if (names_visible(&r, node->output, (name_scope){.visible = goal.visible})) {
      if (node->assumed) {
        if (node->rule == TC_CALL_ASSUMED && node->assumption && node->assumption <= goal.nctx &&
            !node->nparents && !node->nreads && !node->nmember_reads && !node->nfresh) {
          const tc_assumption *fact = &goal.ctx[node->assumption - 1];
          if (fact->judgment == node->judgment && same_value(&r, fact->output, node->output)) {
            if (same_value(&r, fact->input, node->input)) verdict = TR_ADMITTED;
            else if (!pay_names(&r, &goal, goal.names)) verdict = TR_BUDGET_EXHAUSTED;
            else {
              frame f = {0};
              tr_state *comparison = NULL;
              if (open_scope(&r, &f, &goal, goal.names, goal.names, 0) &&
                  assume_matches(&r, f.world, &comparison, fact->input, node->input))
                verdict = TR_ADMITTED;
              tr_state_free(comparison);
              clear_frame(&f);
            }
          }
        }
      } else if (node->rule == TC_CALL_COMPUTED) {
        verdict = replay_computed(&r, node);
      } else if (node->rule < nrules) {
        const tc_call_rule *rule = &rules[node->rule];
        if (rule->judgment == node->judgment && !rule->admission && rule->fresh == node->nfresh) {
          if (rule->producer) {
            if (producer_rule(rule) && node->produced && !node->nreads && !node->nmember_reads &&
                !node->nfresh && !node->ncomputations && !node->nabsences &&
                producer_parents(&r, &goal, rule->producer, nodes, contexts, names ? names[at] : NULL, at))
                verdict = computed ? computed(node, &r.work, data) : TR_NO_VERDICT;
          } else if (!node->produced && (!rule->ngoals || rule->goals)) {
            uint32_t first = rule->fresh ? node->first_name : goal.names;
            if (first >= goal.names && UINT32_MAX - first >= rule->fresh) {
              uint32_t top = first + rule->fresh;
              if (!pay_names(&r, &goal, top)) verdict = TR_BUDGET_EXHAUSTED;
              else {
                frame f = {.home = &r, .rule = node->rule};
                if (open_rule_frame(&r, &f, first) && replay_rule(&r, &f, &derivation, at, observer) &&
                    parameters_formed(&r, &f, &values))
                  verdict = observe_instance(&r, &f, at, observer) ? TR_ADMITTED : TR_NO_VERDICT;
                clear_frame(&f);
              }
            }
          }
        }
      }
    }
    if (lacks_terms(&r) || r.cut || r.undecided || (r.chosen && verdict == TR_REFUSED)) verdict = unsettled(&r);
    if (verdict == TR_ADMITTED) {
      derivation.steps[at].needs_absence = rests_on_absence(&r, node, derivation.steps);
      derivation.steps[at].open = tc_numbers_count(table->numbers, goal.visible) != contexts[at]->nbound || base;
      if (views.asks && derivation.steps[at].needed) {
        r.answers[at] = (answer_note){.output = node->output, .context = contexts[at]->number,
                                      .on_absence = derivation.steps[at].needs_absence};
        verdict = check_step(&r, &goal, node, names ? names[at] : NULL, &values, derivation.unseen, derivation.nunseen,
                             &r.work, &r.answers[at].asks);
        /* a later step can know what this one waits for */
        if (verdict == TR_NO_VERDICT && r.answers[at].asks && at + 1 < count) verdict = TR_ADMITTED;
      }
    }
    free_values(&values);
  }
  free(derivation.steps);
  free(derivation.unseen);
  free(r.answers);
  free(context_asks.slots);
  clear_index(&r.own_index);
  free(r.opened_levels);
  *work = r.work;
  return verdict;
}

tr_verdict tc_replay_derivation_under(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer) {
  if (!snapshot || (count && !nodes)) return TR_REFUSED;
  tc_contexts *table = tc_contexts_new(tr_state_ctx(snapshot));
  const tc_context **contexts = tc_contexts_of(table, nodes, count);
  tr_verdict verdict = tc_replay_with_views(snapshot, rules, nrules, nodes, table, contexts, NULL, count, context, ncontext,
                                            providers, nproviders, computed, data, work, observer, (TcInputViews){0}, false);
  free(contexts);
  tc_contexts_free(table);
  return verdict;
}
