/* A computed premise can itself ask positive questions. Each subscriber
 * belongs to exactly one rule instance in one context. A turn visits
 * a finite prefix of each stream, indexed by arrival order across all
 * of this subscriber's questions. */
typedef struct {
  uint32_t judgment, nsorts;
  tr_term input;
  tr_term *sorts;
  tc_table_reply *items;
  size_t count, capacity;
} subquestion;

typedef struct producer_source {
  struct producer_source *next;
  size_t caller, rule;
  uint32_t first;
  subquestion *queries;
  size_t opened, count, capacity;
  size_t *arrivals;
  size_t received, slots;
  size_t served;
  bool queued;
} producer_source;

struct tc_producer_table {
  run *machine;
  producer_source *source;
  size_t start, end;
  size_t *chosen;
  size_t count, capacity;
  bool invalid, used_new;
};

static bool permitted(const tc_call_producer *p, uint32_t j) {
  for (size_t i = 0; p->calls && i < p->ncalls; ++i)
    if (p->calls[i] == j) return true;
  return false;
}

static bool unknown_read(tc_producer_table *table);

tc_proof_view tc_producer_proof(const tc_producer_table *table, size_t citation) {
  if (!table || !citation || citation > table->end) return (tc_proof_view){0};
  size_t id = table->source->arrivals[citation - 1];
  const tc_call_report *report = &table->machine->result;
  if (!table->machine->keeps_steps || !id || id > report->nevidence) return (tc_proof_view){0};
  return (tc_proof_view){&report->evidence[id - 1], id};
}

tc_proof_view tc_proof_child(tc_proof_view proof, size_t port) {
  if (!proof.node || port >= proof.node->nparents) return (tc_proof_view){0};
  size_t id = proof.node->parents[port];
  if (!id || id >= proof.position) return (tc_proof_view){0};
  return (tc_proof_view){proof.node - (proof.position - id), id};
}

bool tc_producer_cite(tc_producer_table *table, size_t citation) {
  if (!table) return false;
  if (!citation || citation > table->end) return unknown_read(table);
  if (citation > table->start) table->used_new = true;
  size_t id = table->source->arrivals[citation - 1];
  PUSH(table->chosen, table->count, table->capacity, id);
  return true;
}

const TcDerivationScopes *tc_producer_scopes(const tc_producer_table *table) {
  return table ? &table->machine->scopes : NULL;
}

tr_term tc_producer_name(const tc_producer_table *table, uint32_t i) {
  if (!table || i >= UINT32_MAX - table->source->first) return TR_NONE;
  return tr_name(tr_state_ctx(table->machine->snapshot), table->source->first + i);
}

static bool unknown_read(tc_producer_table *table) {
  table->invalid = true;
  return false;
}

static bool subgoal_operand(const run *r, const request *caller, uint32_t first, uint32_t fresh,
                            tr_term term) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t count;
  return term && term <= tr_ctx_terms(ctx) && tr_term_closed_scope(ctx, term, &count) &&
         count <= first + fresh && names_visible(r, term, (name_scope){caller->visible, first, fresh});
}

/* No rule runs here. New requests are opened by the scheduler once the
 * producer returns and every borrowed answer has been released. */
bool tc_producer_read(tc_producer_table *table, uint32_t judgment, tr_term input,
                      const tr_term *sorts, uint32_t nsorts,
                      const tc_table_reply **answers, size_t *count) {
  if (!table) return false;
  run *r = table->machine;
  producer_source *source = table->source;
  const request *caller = &r->requests[source->caller];
  if (!answers || !count || (nsorts && !sorts) || judgment == TC_CALL_BINDING ||
      nsorts > UINT32_MAX - source->first ||
      !permitted(r->rules[source->rule].producer, judgment) ||
      !subgoal_operand(r, caller, source->first, nsorts, input))
    return unknown_read(table);
  *answers = NULL;
  *count = 0;
  for (uint32_t i = 0; i < nsorts; ++i)
    if (!subgoal_operand(r, caller, source->first, i, sorts[i])) return unknown_read(table);
  for (size_t i = 0; i < source->count; ++i) {
    subquestion *q = &source->queries[i];
    if (q->judgment != judgment || q->input != input || q->nsorts != nsorts ||
        (nsorts && memcmp(q->sorts, sorts, nsorts * sizeof(*sorts)))) continue;
    size_t use = q->count;
    while (use && q->items[use - 1].citation > table->end) --use;
    *answers = q->items;
    *count = use;
    return true;
  }
  subquestion q = {.input = input, .judgment = judgment, .nsorts = nsorts};
  if (nsorts) {
    q.sorts = resize(NULL, nsorts, sizeof *q.sorts);
    memcpy(q.sorts, sorts, nsorts * sizeof *q.sorts);
  }
  PUSH(source->queries, source->count, source->capacity, q);
  return true;
}

static void wake_producer(run *r, const frame *waiting, size_t answer) {
  producer_source *source = waiting->subscriber;
  subquestion *q = &source->queries[waiting->next];
  PUSH(source->arrivals, source->received, source->slots, answer);
  tc_table_reply hit = {note_of(r, answer).output, source->received};
  PUSH(q->items, q->count, q->capacity, hit);
  if (!source->queued) {
    source->queued = true;
    push_entry(r, (work_item){.kind = ENTER_RULE, .request = source->caller, .rule = source->rule, .source = source});
  }
}

static bool open_scope(run *r, frame *f, const request *called, uint32_t first, uint32_t top, uint32_t locals);

/* The questions of a producer have the names and the context of its own one,
 * with the names that it opens: it reads their answers as they stand. */
static void subscribe(run *r, producer_source *source) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  for (; source->opened < source->count && !r->cut; ++source->opened) {
    const subquestion *q = &source->queries[source->opened];
    const request *caller = &r->requests[source->caller];
    size_t depth = r->limit ? caller->depth + 1 : 0;
    uint32_t top = source->first + q->nsorts;
    uint32_t cost = top - tr_names(r->snapshot);
    if (cost > r->work || UINT32_MAX - r->root_level <= cost) {
      r->cut = true;
      return;
    }
    r->work -= cost;
    frame *wait = new_frame(r, source->caller, source->rule);
    wait->subscriber = source;
    wait->next = source->opened;
    if (!open_scope(r, wait, caller, source->first, top, 0)) {
      drop_frame(r, wait);
      r->undecided = true;
      continue;
    }
    if (r->next_name < top) r->next_name = top;
    TcNumberSet facts = caller->context->facts;
    for (uint32_t j = 0; j < q->nsorts; ++j) {
      tc_assumption binding = {TC_CALL_BINDING, TC_CALL_BINDING, tr_name(ctx, source->first + j), q->sorts[j]};
      facts = tc_numbers_add(r->contexts->numbers, facts, fact_number(r->contexts, &binding));
    }
    request asked = {.judgment = q->judgment, .input = q->input, .context = context_of_facts(r->contexts, facts),
                     .by_inferences = caller->by_inferences};
    if (!asked.context->closed) {
      drop_frame(r, wait);
      r->undecided = true;
      continue;
    }
    size_t id = request_at(r, wait->world, asked, depth);
    if (!await(r, wait, id)) drop_frame(r, wait);
  }
}

static void free_sources(producer_source *source) {
  while (source) {
    producer_source *next = source->next;
    for (size_t i = 0; i < source->count; ++i) {
      free(source->queries[i].sorts);
      free(source->queries[i].items);
    }
    free(source->queries);
    free(source->arrivals);
    free(source);
    source = next;
  }
}

static uint32_t first_opening(const run *r, const request *caller) {
  uint32_t base = tr_names(r->snapshot);
  return caller->names < base ? base : caller->names;
}

/* Whether a producer can have asked the question of a step: its context is
 * that of the producer with bindings for the names that it opened. */
static bool admissible_child(run *r, const request *caller, const tc_call_evidence *child, const tc_context *context) {
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  TcNumbers *n = r->contexts->numbers;
  uint32_t first = first_opening(r, caller);
  TcNumberSet added = tc_numbers_without(n, context->facts, caller->context->facts), opened = 0;
  uint32_t count = tc_numbers_count(n, added);
  if (count > UINT32_MAX - first || !tc_numbers_within(n, caller->context->facts, context->facts)) return false;
  if (count >= r->work) { r->cut = true; return false; }
  r->work -= count;
  for (uint32_t i = 0; i < count; ++i) {
    const tc_assumption *fact = numbered_context(r->contexts, tc_numbers_at(n, added, i))->entries;
    if (fact->family != TC_CALL_BINDING || fact->judgment != TC_CALL_BINDING ||
        tr_term_kind(ctx, fact->input) != TR_NAME) return false;
    uint32_t name = tr_term_index(ctx, fact->input);
    if (name < first || name - first >= count || tc_numbers_has(n, opened, name) ||
        !subgoal_operand(r, caller, first, name - first, fact->output)) return false;
    opened = tc_numbers_add(n, opened, name);
  }
  return subgoal_operand(r, caller, first, count, child->input);
}

static bool producer_parents(run *r, const request *caller, const tc_call_producer *producer,
                             const tc_call_evidence *nodes, const tc_context *const *contexts,
                             const TcNumberSet *names, size_t at) {
  const tc_call_evidence *node = &nodes[at];
  bool ok = true;
  for (size_t i = 0; ok && i < node->nparents; ++i) {
    size_t index = node->parents[i];
    ok = pay(r) && index && index <= at && permitted(producer, nodes[index - 1].judgment) && !(names && names[i]) &&
         admissible_child(r, caller, &nodes[index - 1], contexts[index - 1]);
  }
  return ok;
}

/* Subscriptions and received facts live with the question. A cursor
 * sees a fixed prefix, even if a different cursor resumes first.
 * After the first traversal retain exactly the proofs that cite one
 * of the newly received facts. Independent repeated citations remain. */
static void advance_producer(run *r, work_item item) {
  const tc_call_rule *rule = &r->rules[item.rule];
  const tc_call_producer *producer = rule->producer;
  request *asked = &r->requests[item.request];
  if (!producer_rule(rule)) {
    r->undecided = true;
    close_producer(producer, item.cursor);
    return;
  }
  producer_source *source = item.source;
  if (producer->ncalls && item.kind == ENTER_RULE) {
    if (!source) {
      source = resize(NULL, 1, sizeof *source);
      *source = (producer_source){.next = r->sources, .rule = item.rule, .caller = item.request,
                                  .first = first_opening(r, asked)};
      r->sources = source;
      item.source = source;
    }
    source->queued = false;
    item.start = source->served;
    item.answer = source->received;
    source->served = source->received;
  }
  tc_producer_table table = {.machine = r, .source = source, .start = item.start, .end = item.answer};
  tc_producer_request input = {r->snapshot, asked->input, asked->ctx, asked->nctx, r->authority,
                               r->candidates.derivations, r->candidates.rank, source ? &table : NULL};
  size_t remaining = r->work;
  tc_producer_answer answer = producer->next(&input, &item.cursor, &remaining, producer->data);
  if (remaining > r->work) answer.status = TC_PRODUCER_UNDECIDED;
  else r->work = remaining;
  if (table.invalid || (table.count && answer.status != TC_PRODUCER_ANSWER &&
                        answer.status != TC_PRODUCER_EXHAUSTED))
    answer.status = TC_PRODUCER_UNDECIDED;
  if (answer.status == TC_PRODUCER_ANSWER && (!table.end || table.used_new)) {
    tr_ctx *ctx = tr_state_ctx(r->snapshot);
    name_scope visible = {.visible = asked->visible};
    uint32_t names;
    if (!tr_term_closed_scope(ctx, answer.output, &names) || names > asked->names ||
        !names_visible(r, answer.output, visible) ||
        !tr_term_closed_scope(ctx, answer.witness, &names) || names > asked->names ||
        !names_visible(r, answer.witness, visible))
      answer.status = TC_PRODUCER_UNDECIDED;
    else {
      tc_call_evidence proof = {.rule = item.rule, .input = asked->input, .output = answer.output,
        .context = asked->ctx, .ncontext = asked->nctx, .judgment = asked->judgment, .produced = answer.witness,
        .parents = table.chosen, .nparents = table.count};
      if (record_answer(r, asked, proof, NULL, NULL, false, 0, false)) table.chosen = NULL;
    }
  }
  free(table.chosen);
  bool wanted = asked->opening == item.opening; /* this answer may have been enough */
  if (source && !table.invalid && wanted) subscribe(r, source);
  switch (answer.status) {
  case TC_PRODUCER_ANSWER:
  case TC_PRODUCER_PENDING:
    if (!wanted) break;
    item.kind = ADVANCE_PRODUCER;
    push_entry(r, item);
    return;
  case TC_PRODUCER_COMPLETE: break;
  case TC_PRODUCER_EXHAUSTED: r->cut = true; break;
  default: r->undecided = true; break;
  }
  close_producer(producer, item.cursor);
}
