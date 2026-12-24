/* Part of the scoped inference service. See tcalc_inference.c and reference/LICENSE. */
/* Evidence may list the assumptions of a context in any order. */
static bool same_assumptions(const run *r, const request *request_, const tc_call_evidence *node) {
  if (!node->ncontext) return !request_->nctx;
  if (!node->context || !request_->nctx) return false;
  if (same_context(request_->ctx, request_->nctx, node->context, node->ncontext)) return true;
  tc_assumption *expected = resize(NULL, request_->nctx, sizeof *expected);
  tc_assumption *actual = resize(NULL, node->ncontext, sizeof *actual);
  memcpy(expected, request_->ctx, request_->nctx * sizeof *expected);
  memcpy(actual, node->context, node->ncontext * sizeof *actual);
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  bool same = context_agrees(expected, canon_context(ctx, expected, request_->nctx),
                             actual, canon_context(ctx, actual, node->ncontext), &r->views);
  free(expected);
  free(actual);
  return same;
}

static bool replay_premise(run *r, frame *f, const tc_call_evidence *nodes, size_t at,
                            size_t *parent, const tc_call_goal *goal, const tc_replay_observer *observer) {
  const tc_call_evidence *node = &nodes[at];
  if (*parent == node->nparents) return false;
  size_t port = *parent;
  size_t cited = node->parents[(*parent)++];
  if (!cited || cited > at) return false;
  const tc_call_evidence *child = &nodes[cited - 1];
  bool each = goal->kind == TC_CALL_EACH;
  uint32_t judgment = each ? goal->as.each.judgment : goal->as.call.judgment;
  tr_term input = each ? goal->as.each.input : goal->as.call.input;
  tr_term output = each ? goal->as.each.output : goal->as.call.output;
  const tc_scope *scope = each ? goal->as.each.scope : goal->as.call.scope;
  size_t nscope = each ? goal->as.each.nscope : goal->as.call.nscope;
  if (child->judgment != judgment) return false;
  bool observing = observer && observer->premise;
  tc_assumption *withs = NULL;
  size_t nwiths = 0;
  request expected;
  if (!open_premise(r, f, judgment, input, child, NULL, scope, nscope, &expected,
                    observing ? &withs : NULL, &nwiths)) return false;
  /* Use the child's own representative at its proof addresses. Only
   * the call boundary compares its value with the instantiated request. */
  tr_term cited_input = child->input;
  bool matches = same_assumptions(r, &expected, child);
  if (matches && cited_input != expected.input) {
    if (judgment == r->views.computation && child->produced && r->views.answers) {
      tr_verdict result = r->views.answers(r->views.data, expected.input, child, &r->work);
      if (result == TR_BUDGET_EXHAUSTED) r->cut = true;
      if (result == TR_NO_VERDICT) r->undecided = true;
      matches = result == TR_ADMITTED;
    } else matches = canonical_value(r, judgment, &cited_input) && cited_input == expected.input;
  }
  if (matches) matches = match_value(r, f, judgment, output, child->output);
  if (matches && observing) {
    tc_premise_instance_view view = {.node = at, .port = port, .cited = cited,
      .first_fresh = f->first_name, .openings = goal->openings, .nopenings = goal->nopenings,
      .changes = scope, .nchanges = nscope, .withs = withs, .nwiths = nwiths};
    matches = observer->premise(observer->data, &view);
    if (!matches) r->undecided = true;
  }
  free((void *)expected.ctx);
  free(withs);
  return matches;
}

static bool replay_absence(run *r, frame *f, const tc_call_goal *g);

static bool replay_rule(run *r, frame *f, const tc_call_evidence *nodes, size_t at,
                        const tc_replay_observer *observer) {
  const tc_call_evidence *node = &nodes[at];
  const tc_call_rule *rule = &r->rules[f->rule];
  tr_ctx *ctx = tr_state_ctx(f->world);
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
    if (!equalize(r, f, f->locals[binding.local], binding.value)) return false;
  }
  if (!match_conclusion(r, f)) return false;
  for (; f->next < rule->ngoals; ++f->next) {
    if (!pay(r)) return false;
    const tc_call_goal *g = &rule->goals[f->next];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      if (!replay_premise(r, f, nodes, at, &parent, g, observer)) return false;
      break;
    case TC_CALL_ABSENT:
      if (!replay_absence(r, f, g)) return false;
      break;
    case TC_CALL_EACH: {
      uint32_t local = g->as.each.member, names;
      tr_term collection = open_term(r, f, g->as.each.collection);
      if (local >= rule->locals || !resolve_value(r, f->world, &collection, &names) ||
          !term_visible(r, f, collection, true)) return false;
      tr_term members = carrier_members(r, f, &g->as.each.carrier, collection);
      if (!members) return false;
      tr_term saved = f->locals[local];
      for (uint32_t i = 0; i < tr_term_arity(ctx, members); ++i) {
        if (!pay(r)) return false;
        f->locals[local] = tr_term_arg(ctx, members, i);
        if (!replay_premise(r, f, nodes, at, &parent, g, observer)) return false;
      }
      f->locals[local] = saved;
      break;
    }
    case TC_CALL_EQUATION:
      if (!equalize(r, f, open_term(r, f, g->as.equation.left), open_term(r, f, g->as.equation.right)))
        return false;
      break;
    case TC_CALL_APART:
      if (!apart(r, f, g->as.equation, NULL)) return false;
      break;
    case TC_CALL_GUARD:
      if (!check_guard(r, f, g, NULL)) return false;
      break;
    case TC_CALL_TERM_KIND: {
      tr_term value = open_term(r, f, g->as.shape.term);
      uint32_t names;
      if (!resolve_value(r, f->world, &value, &names) || tr_term_kind(ctx, value) != g->as.shape.kind)
        return false;
      break;
    }
    case TC_CALL_EMPTY:
      if (g->as.empty.nfamilies && !g->as.empty.families) return false;
      for (size_t i = 0; i < node->ncontext; ++i)
        for (size_t j = 0; j < g->as.empty.nfamilies; ++j)
          if (node->context[i].family == g->as.empty.families[j]) return false;
      break;
    case TC_CALL_COMPUTE:
      if (!compute(r, f, g)) return false;
      break;
    case TC_CALL_READ: {
      if (read_at == node->nreads) return false;
      tr_occ occurrence = node->reads[read_at++];
      uint32_t space;
      tr_term pattern = open_term(r, f, g->as.read.pattern);
      if (!pattern || !tr_occ_space(f->world, occurrence, &space) || space != g->as.read.space) return false;
      tr_use use = {pattern, occurrence};
      tr_firing step = {.reads = &use, .nreads = 1};
      if (!admit(r, f, &step, NULL, NULL)) return false;
      break;
    }
    case TC_CALL_READ_MEMBER: {
      if (member_at == node->nmember_reads) return false;
      uint32_t position = node->member_reads[member_at++].position;
      tr_term collection = open_term(r, f, g->as.member.collection);
      uint32_t names;
      if (!resolve_value(r, f->world, &collection, &names) || !term_visible(r, f, collection, true)) return false;
      tr_term members = carrier_members(r, f, &g->as.member.carrier, collection);
      if (!members || position >= tr_term_arity(ctx, members) ||
          !equalize(r, f, open_term(r, f, g->as.member.pattern), tr_term_arg(ctx, members, position))) return false;
      break;
    }
    default:
      r->undecided = true;
      return false;
    }
  }
  tr_term output = open_term(r, f, rule->output), stated = node->output;
  uint32_t names;
  return parent == node->nparents && read_at == node->nreads && member_at == node->nmember_reads &&
         resolve_value(r, f->world, &output, &names) && canonical_value(r, rule->judgment, &output) &&
         (output == stated || (canonical_value(r, rule->judgment, &stated) && output == stated)) &&
         parameters_formed(r, f);
}

static bool observe_instance(const run *r, const frame *f, size_t node, const tc_replay_observer *observer) {
  if (!observer || !observer->observe) return true;
  uint32_t count = r->rules[f->rule].locals;
  tr_term *values = count ? calloc(count, sizeof *values) : NULL;
  if (count && !values) return false;
  for (uint32_t i = 0; i < count; ++i) resolved_local(r, f, i, &values[i]);
  bool ok = observer->observe(observer->data, node, f->rule, values, count);
  free(values);
  return ok;
}

/* A root operand may use exactly the names supplied by its caller.
 * Do not add the operand itself to the set when checking that fact. */
static bool root_visible(const run *r, request scope, tr_term input) {
  record_visible(r, &scope);
  name_scope names = {.request = &scope};
  bool valid = tr_term_visit_names(tr_state_ctx(r->snapshot), input, tr_names(r->snapshot),
                                   name_visible, &names);
  free(scope.visible);
  return valid;
}

static bool replay_root_scope(const run *r, const tc_call_evidence *root,
                              const tc_assumption *context, size_t count) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t base = tr_names(r->snapshot), names, limit = base;
  if (!tr_term_closed_scope(ctx, root->input, &names)) return false;
  if (!count) return !root->ncontext && names <= base;
  if (!context_names(ctx, context, count, &limit) || names > limit) return false;
  request given = {.ctx = context, .nctx = count, .names = limit};
  return same_assumptions(r, &given, root) && root_visible(r, given, root->input);
}

tr_verdict tc_replay_with_views(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer, TcInputViews views) {
  if (!snapshot || !work || !count || !nodes || (nrules && !rules) || (nproviders && !providers))
    return TR_REFUSED;
  tr_ctx *ctx = tr_state_ctx(snapshot);
  uint32_t base = tr_names(snapshot), names;
  request goal;
  run r = {.views = views, .snapshot = snapshot, .rules = rules, .nrules = nrules, .providers = providers,
           .nproviders = nproviders, .work = *work, .requests = &goal};
  if (observer) r.candidates.formation = observer->formation;
  if (!replay_root_scope(&r, &nodes[count - 1], context, ncontext)) return TR_REFUSED;
  for (uint32_t i = 0; i < base; ++i) {
    uint32_t level = tr_state_name_level(snapshot, i);
    if (level > r.root_level) r.root_level = level;
  }
  tr_verdict verdict = TR_ADMITTED;
  for (size_t at = 0; at < count && verdict == TR_ADMITTED; ++at) {
    if (!pay(&r)) { verdict = TR_BUDGET_EXHAUSTED; break; }
    r.chosen = false;
    const tc_call_evidence *node = &nodes[at];
    uint32_t output_names;
    if ((node->nparents && !node->parents) || (node->nreads && !node->reads) ||
        (node->nmember_reads && !node->member_reads) ||
        (node->nbindings && (!node->bindings || node->assumed || node->produced)) ||
        !tr_term_closed_scope(ctx, node->input, &names) || !context_names(ctx, node->context, node->ncontext, &names) ||
        !tr_term_closed_scope(ctx, node->output, &output_names) || output_names > (names < base ? base : names)) {
      verdict = TR_REFUSED;
      break;
    }
    goal = (request){.input = node->input, .judgment = node->judgment, .ctx = node->context,
                     .nctx = node->ncontext, .names = names < base ? base : names};
    record_visible(&r, &goal);
    name_scope visible = {.request = &goal};
    verdict = TR_REFUSED;
    if (tr_term_visit_names(ctx, node->output, base, name_visible, &visible)) {
      if (node->assumed) {
        if (node->rule == TC_CALL_ASSUMED && node->assumption && node->assumption <= node->ncontext &&
            !node->nparents && !node->nreads && !node->nmember_reads && !node->nfresh) {
          const tc_assumption *fact = &node->context[node->assumption - 1];
          if (fact->judgment == node->judgment && fact->output == node->output) {
            if (fact->input == node->input) verdict = TR_ADMITTED;
            else if (goal.names - base > r.work || UINT32_MAX - r.root_level <= goal.names - base)
              verdict = TR_BUDGET_EXHAUSTED;
            else {
              r.work -= goal.names - base;
              frame f = {0};
              tr_state *comparison = NULL;
              if (open_scope(&r, &f, &goal, goal.names, goal.names, 0) &&
                  assume_matches(&r, f.world, &comparison, fact->input, node->input))
                verdict = TR_ADMITTED;
              tr_state_free(comparison);
              frame_free(&f);
            }
          }
        }
      } else if (node->rule < nrules) {
        const tc_call_rule *rule = &rules[node->rule];
        if (rule->judgment == node->judgment && !rule->admission && rule->fresh == node->nfresh) {
          if (rule->producer) {
            if (producer_rule(rule) && node->produced && !node->nreads && !node->nmember_reads &&
                !node->nfresh && !node->ncomputations && !node->nabsences &&
                producer_parents(&r, &goal, rule->producer, nodes, at))
                verdict = computed ? computed(node, &r.work, data) : TR_NO_VERDICT;
          } else if (!node->produced && (!rule->ngoals || rule->goals)) {
            uint32_t first = rule->fresh ? node->first_name : goal.names;
            if (first >= goal.names && UINT32_MAX - first >= rule->fresh) {
              uint32_t top = first + rule->fresh;
              if (top - base > r.work || UINT32_MAX - r.root_level <= top - base)
                verdict = TR_BUDGET_EXHAUSTED;
              else {
                r.work -= top - base;
                frame f = {.rule = node->rule};
                if (open_rule_frame(&r, &f, first, top) && replay_rule(&r, &f, nodes, at, observer))
                  verdict = observe_instance(&r, &f, at, observer) ? TR_ADMITTED : TR_NO_VERDICT;
                frame_free(&f);
              }
            }
          }
        }
      }
    }
    free(goal.visible);
    if (r.cut) verdict = TR_BUDGET_EXHAUSTED;
    else if (r.undecided || (r.chosen && verdict == TR_REFUSED)) verdict = TR_NO_VERDICT;
  }
  *work = r.work;
  return verdict;
}

tr_verdict tc_replay_derivation_under(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer) {
  return tc_replay_with_views(snapshot, rules, nrules, nodes, count, context, ncontext, providers, nproviders,
                              computed, data, work, observer, (TcInputViews){0});
}
