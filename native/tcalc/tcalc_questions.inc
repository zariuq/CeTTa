/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * The life of a question. The inferences for it run in frames, and a frame
 * that asks another question waits there for its answers. A question ends when
 * nothing is under way for it any more, so that no other answer can come, or
 * when the answer that it has is enough. What still waits on its behalf then
 * goes, and a question that nobody waits for any more stops. It can be asked
 * again later, and goes on from the answers that it has. */

static void clear_frame(frame *f) {
  tr_state_free(f->world);
  free(f->locals);
  free(f->bindings);
  free(f->parents);
  free(f->parent_names);
  free(f->given);
  free(f->scope_uses);
  free(f->reads);
  free(f->member_reads);
  free(f->computations);
  free(f->computation_uses);
  free(f->absences);
}

static void free_frame(frame *f) {
  clear_frame(f);
  free(f);
}

/* The same inference once more. It waits for nothing. */
static frame *fork_frame(const tc_call_rule *rule, const frame *waiting) {
  frame *f = resize(NULL, 1, sizeof *f);
  *f = *waiting;
  f->asked = f->coming = 0;
  f->all_there = false;
  f->before_there = f->after_there = f->before_own = f->after_own = NULL;
  f->tied = false;
  if (waiting->world) f->world = tr_state_fork_frame(waiting->world);
  f->locals = resize(NULL, (size_t)rule->locals + 1, sizeof *f->locals);
  memcpy(f->locals, waiting->locals, rule->locals * sizeof *f->locals);
  if (f->nbindings) {
    f->bindings = resize(NULL, f->binding_cap, sizeof *f->bindings);
    memcpy(f->bindings, waiting->bindings, f->nbindings * sizeof *f->bindings);
  }
  f->parents = resize(NULL, waiting->parent_cap, sizeof *f->parents);
  memcpy(f->parents, waiting->parents, f->nparents * sizeof *f->parents);
  if (f->parent_names) {
    f->parent_names = resize(NULL, waiting->parent_cap, sizeof *f->parent_names);
    memcpy(f->parent_names, waiting->parent_names, f->nparents * sizeof *f->parent_names);
  }
  if (f->given) {
    f->given = resize(NULL, waiting->parent_cap, sizeof *f->given);
    memcpy(f->given, waiting->given, f->nparents * sizeof *f->given);
  }
  if (f->nscope_uses) {
    f->scope_uses = resize(NULL, f->scope_use_cap, sizeof *f->scope_uses);
    memcpy(f->scope_uses, waiting->scope_uses, f->nscope_uses * sizeof *f->scope_uses);
  }
  f->reads = resize(NULL, rule->ngoals + 1, sizeof *f->reads);
  memcpy(f->reads, waiting->reads, f->nreads * sizeof *f->reads);
  if (f->nmember_reads) {
    f->member_reads = resize(NULL, rule->ngoals + 1, sizeof *f->member_reads);
    memcpy(f->member_reads, waiting->member_reads, f->nmember_reads * sizeof *f->member_reads);
  }
  f->computations = resize(NULL, rule->ngoals + 1, sizeof *f->computations);
  memcpy(f->computations, waiting->computations, f->ncomputations * sizeof *f->computations);
  if (f->ncomputations) {
    f->computation_uses = resize(NULL, rule->ngoals + 1, sizeof *f->computation_uses);
    memcpy(f->computation_uses, waiting->computation_uses, f->ncomputations * sizeof *f->computation_uses);
  }
  if (f->nabsences) {
    f->absences = resize(NULL, f->absence_cap, sizeof *f->absences);
    memcpy(f->absences, waiting->absences, f->nabsences * sizeof *f->absences);
  }
  return f;
}

/* The question and the inference of an item. */
static size_t request_of(const work_item *item) { return item->caller ? item->caller->request : item->request; }
static size_t rule_of(const work_item *item) { return item->caller ? item->caller->rule : item->rule; }

/* Whether this inference is laid aside, how many tasks of the question are,
 * and whether the question is asked only for what is. See tcalc_turns.inc. */
static bool laid_aside(const request *q, size_t rule) { return q->shares && rule < q->shares->split; }
static size_t tasks_aside(const request *q) { return q->shares ? q->shares->laid : 0; }
static bool rests(const run *r, const request *q) { return q->seen != r->look; }

static void set_limit(run *r, size_t id, size_t rule);
static void hold(run *r, const work_item *item);
static bool waits_beside(run *r);
static void go_on(run *r, size_t id);
static void take_up(run *r, size_t id);
static void forget_shares(run *r, request *q);

/* A part of the work for a question begins. */
static void begin_task(request *q, size_t rule) {
  ++q->tasks;
  if (laid_aside(q, rule)) ++q->shares->laid;
}

/* It is done. What belongs to an earlier opening of the question does not
 * count any more. */
static void end_task(run *r, size_t id, size_t rule, uint32_t opening) {
  request *q = &r->requests[id];
  if (q->opening != opening) return;
  --q->tasks;
  if (laid_aside(q, rule)) --q->shares->laid;
  else if (q->tasks == q->tied + tasks_aside(q)) PUSH(r->quiet, r->nquiet, r->quiet_cap, id);
  else PUSH(r->hushed, r->nhushed, r->hushed_cap, id);
}

static frame *new_frame(run *r, size_t id, size_t rule) {
  frame *f = resize(NULL, 1, sizeof *f);
  *f = (frame){.home = r, .request = id, .rule = rule, .opening = r->requests[id].opening, .used_ok = true};
  begin_task(&r->requests[id], rule);
  return f;
}

static frame *copy_frame(run *r, const frame *f) {
  if (f->choice) ++r->choosing[f->choice - 1].frames;
  begin_task(&r->requests[f->request], f->rule);
  return fork_frame(&r->rules[f->rule], f);
}

/* The derivation says what this local is, once. */
static void note_local(frame *f, uint32_t local, tr_term value) {
  for (size_t i = 0; i < f->nbindings; ++i)
    if (f->bindings[i].local == local) return;
  tc_call_binding binding = {local, value};
  PUSH(f->bindings, f->nbindings, f->binding_cap, binding);
}

static void drop_frame(run *r, frame *f) {
  if (f->choice) {
    value_choice *of = &r->choosing[f->choice - 1];
    /* a value that was not tried can do */
    if (!--of->frames && !of->found) r->requests[f->request].doubt = true;
  }
  end_task(r, f->request, f->rule, f->opening);
  free_frame(f);
}

/* The frame is one of those of its question that wait. */
static void link_own(run *r, frame *f) {
  request *own = &r->requests[f->request];
  f->after_own = own->own;
  if (own->own) own->own->before_own = f;
  own->own = f;
  ++r->nwaiting;
}

static void link_frame(run *r, frame *f, size_t asked) {
  request *there = &r->requests[asked];
  f->asked = asked;
  f->all_there = false;
  f->before_there = there->last_waiting;
  if (there->last_waiting) there->last_waiting->after_there = f;
  else there->waiting = f;
  there->last_waiting = f;
  link_own(r, f);
}

static void untie_frame(run *r, frame *f) {
  request *q = &r->requests[f->request];
  if (f->tied && !laid_aside(q, f->rule)) --q->tied;
  f->tied = false;
}

static void unlink_frame(run *r, frame *f) {
  request *own = &r->requests[f->request];
  if (!f->all_there) {
    request *there = &r->requests[f->asked];
    if (f->before_there) f->before_there->after_there = f->after_there;
    else there->waiting = f->after_there;
    if (f->after_there) f->after_there->before_there = f->before_there;
    else there->last_waiting = f->before_there;
  }
  if (f->before_own) f->before_own->after_own = f->after_own;
  else own->own = f->after_own;
  if (f->after_own) f->after_own->before_own = f->before_own;
  f->before_there = f->after_there = f->before_own = f->after_own = NULL;
  untie_frame(r, f);
  --r->nwaiting;
}

static void push_item(run *r, work_item item) {
  if (r->npending == r->pending_cap && r->now > r->npending / 2) {
    /* the places of the items that have had their turn */
    r->npending -= r->now;
    memmove(r->pending, r->pending + r->now, r->npending * sizeof *r->pending);
    r->frontier = r->frontier > r->now ? r->frontier - r->now : 0;
    r->now = 0;
  }
  PUSH(r->pending, r->npending, r->pending_cap, item);
}

/* An inference without a frame: one to enter, or a producer. */
static void push_entry(run *r, work_item item) {
  request *q = &r->requests[item.request];
  item.opening = q->opening;
  begin_task(q, item.rule);
  push_item(r, item);
}

static void wake_producer(run *r, const frame *waiting, size_t answer);

static void enqueue(run *r, frame *waiting, size_t evidence) {
  if (r->limit && r->levels[evidence - 1].held) { r->boundary = true; return; }
  if (waiting->subscriber) {
    r->requests[waiting->request].doubt |= r->requests[waiting->asked].partial;
    wake_producer(r, waiting, evidence);
    return;
  }
  untie_frame(r, waiting);
  ++waiting->coming;
  push_item(r, (work_item){.kind = RECEIVE_ANSWER, .caller = waiting, .answer = evidence});
}

/* The frame waits for the answers of a question, first of all for those that
 * it has. False if none is there and none can come. */
static bool await(run *r, frame *f, size_t asked) {
  const request *q = &r->requests[asked], *own = &r->requests[f->request];
  if ((q->ended && !q->answered && q->doubt) || (asked == r->root && r->lacks_answers)) r->undecided = true;
  link_frame(r, f, asked);
  if (!q->ended && rests(r, q) && !rests(r, own) && !laid_aside(own, f->rule)) go_on(r, asked);
  for (size_t i = 0; i < q->nanswers; ++i) enqueue(r, f, q->answers[i]);
  if (!q->ended && !f->coming) PUSH(r->hushed, r->nhushed, r->hushed_cap, f->request);
  if (!q->ended || f->coming) return true;
  unlink_frame(r, f);
  return false;
}

/* The question that can still have another answer for this frame, or NULL. */
static request *not_ended(const run *r, const frame *f) {
  if (f->all_there) return NULL;
  request *q = &r->requests[f->asked];
  return q->ended ? NULL : q;
}

/* The frame that goes on with an answer from the queue. The waiting one goes
 * itself if nothing else can come for it. */
static frame *receiving_frame(run *r, frame *waiting) {
  if (--waiting->coming || not_ended(r, waiting)) return copy_frame(r, waiting);
  unlink_frame(r, waiting);
  return waiting;
}

static bool stale(const run *r, const work_item *item) {
  const frame *f = item->caller;
  if (item->kind == RECEIVE_ANSWER) return f->dropped;
  return f ? f->opening != r->requests[f->request].opening : item->opening != r->requests[item->request].opening;
}

/* An item that gets no turn. It does not count as a task any more. */
static void discard_item(run *r, const work_item *item) {
  free(item->tried);
  switch (item->kind) {
  case ENTER_RULE: break;
  case ADVANCE_PRODUCER: close_producer(r->rules[item->rule].producer, item->cursor); break;
  case RECEIVE_ANSWER:
    if (!--item->caller->coming && item->caller->dropped) free(item->caller);
    break;
  case NEXT_VIEW:
    r->views.close(item->cursor);
    free_frame(item->caller);
    break;
  default: free_frame(item->caller); break;
  }
}

/* An item that has no turn now goes, or waits with what is laid aside. */
static bool no_turn(run *r, const work_item *item) {
  const request *q = &r->requests[request_of(item)];
  if (stale(r, item)) discard_item(r, item);
  else if (rests(r, q) || laid_aside(q, rule_of(item))) hold(r, item);
  else return false;
  return true;
}

static void skip_items(run *r) {
  while (r->now < r->npending && no_turn(r, &r->pending[r->now])) ++r->now;
  while (r->next_proposal < r->nproposals && no_turn(r, &r->proposals[r->next_proposal])) ++r->next_proposal;
}

/* What is under way for a question has no use any more. Its frames that wait
 * go now, and what is in the queue goes when its turn comes. */
static void stop_work(run *r, request *q) {
  while (q->own) {
    frame *f = q->own;
    unlink_frame(r, f);
    const request *asked = not_ended(r, f);
    if (asked && asked->waiting) r->doubtful_waiting = true;
    else if (asked) PUSH(r->orphans, r->norphans, r->orphan_cap, f->asked);
    if (!f->coming) { free_frame(f); continue; }
    clear_frame(f);
    f->dropped = true;
  }
  forget_shares(r, q);
  q->tasks = q->tied = 0;
  ++q->opening;
}

/* The question has ended: the frames that wait there go, but for those with
 * an answer in the queue. */
static void dismiss(run *r, const request *q) {
  for (frame *f = q->waiting, *next; f; f = next) {
    next = f->after_there;
    if (f->coming) continue;
    unlink_frame(r, f);
    drop_frame(r, f);
  }
}

static size_t next_rule(run *r, uint32_t judgment, tr_term input, const tc_context *context, size_t after);

static bool start_next(run *r, size_t id) {
  request *q = &r->requests[id];
  if (!q->next_rule) return false;
  size_t rule = q->next_rule - 1;
  push_entry(r, (work_item){.kind = ENTER_RULE, .request = id, .rule = rule});
  q->next_rule = next_rule(r, q->judgment, q->input, q->context, q->next_rule);
  if (q->first && q->next_rule && r->views.allowance) set_limit(r, id, rule);
  return true;
}

/* A question that nothing waits for stops. It can be asked again, and goes on
 * from the answers that it has. */
static void close_request(run *r, request *q) {
  stop_work(r, q);
  q->open = false;
}

/* What the last turn left behind. Questions that nothing waits for stop. For
 * the others in the list nothing is under way any more, except for frames that
 * wait in a knot: where the inferences are taken in turn the next one begins,
 * or what was laid aside goes on, and otherwise the question has all its
 * answers. */
static void settle(run *r) {
  while (r->norphans) {
    size_t id = r->orphans[--r->norphans];
    request *q = &r->requests[id];
    if (q->open && !q->ended && !q->waiting && id != r->root) close_request(r, q);
  }
  while (r->nquiet) {
    size_t id = r->quiet[--r->nquiet];
    request *q = &r->requests[id];
    if (r->limit || !q->open || q->ended || q->tasks != q->tied + tasks_aside(q) || start_next(r, id)) continue;
    take_up(r, id);
    if (q->tasks) continue;
    q->ended = true;
    for (frame *f = q->waiting; f; f = f->after_there) r->requests[f->request].doubt |= q->doubt;
    dismiss(r, q);
  }
}

/* Whether another inference of the question can be taken in place of the
 * present one. */
static bool has_choice(const run *r, size_t id) {
  const request *q = &r->requests[id];
  return q->open && !q->ended && q->next_rule && (q->waiting || id == r->root);
}

static void leave_knot(run *r, size_t id) {
  request *q = &r->requests[id];
  for (frame *f = q->own; f; f = f->after_own) {
    if (laid_aside(q, f->rule)) continue;
    q->tied += !f->tied;
    f->tied = true;
  }
  start_next(r, id);
}

/* Nothing is left in the queue, so what waits does so for itself, by way of
 * others: an inference gets no answer from a question that waits for this
 * very inference. The question that was opened last takes its next one, and
 * one that rests only if nothing is laid aside that could have a turn. The
 * frames in the knot stay, since one of these answers can still reach them.
 * If there is no such question either, no finite derivation is left that has
 * not been found, unless something is laid aside. */
static bool untie(run *r) {
  while (r->nchoices && !has_choice(r, r->choices[r->nchoices - 1])) --r->nchoices;
  for (size_t i = r->nchoices; i--;) {
    size_t id = r->choices[i];
    if (!has_choice(r, id) || (rests(r, &r->requests[id]) && waits_beside(r))) continue;
    leave_knot(r, id);
    return true;
  }
  return false;
}

/* Marks of the present survey. */
#define WANTED(r) ((r)->round)
#define MOVING(r) ((r)->round + 1)

static void mark(run *r, id_stack *todo, size_t id, uint64_t with) {
  r->requests[id].round = with;
  PUSH(todo->items, todo->count, todo->cap, id);
}

/* Mark the questions that the outermost one waits for, by way of others.
 * With `doubt` stop at one that an inference left undecided. */
static bool mark_wanted(run *r, id_stack *todo, bool doubt) {
  r->round += 2;
  mark(r, todo, r->root, WANTED(r));
  while (todo->count) {
    const request *q = &r->requests[todo->items[--todo->count]];
    if (doubt && q->doubt) return true;
    for (const frame *f = q->own; f; f = f->after_own) {
      const request *asked = not_ended(r, f);
      if (asked && asked->round != WANTED(r)) mark(r, todo, f->asked, WANTED(r));
    }
  }
  return false;
}

/* The questions that can get an answer from this one can go on, too, but not
 * by way of what they have laid aside. */
static void mark_moving(run *r, id_stack *todo, size_t id) {
  mark(r, todo, id, MOVING(r));
  while (todo->count) {
    const request *q = &r->requests[todo->items[--todo->count]];
    for (const frame *f = q->waiting; f; f = f->after_there)
      if (r->requests[f->request].round == WANTED(r) && !laid_aside(&r->requests[f->request], f->rule))
        mark(r, todo, f->request, MOVING(r));
  }
}

/* Whether something of the question has or waits for its turn, beside what is
 * laid aside in it. */
static bool moves(const request *q) {
  size_t waiting = tasks_aside(q);
  for (const frame *f = q->own; f; f = f->after_own) {
    if (laid_aside(q, f->rule)) continue;
    if (f->coming) return true;
    ++waiting;
  }
  return q->tasks > waiting;
}

/* Whether a question waits in a knot: nothing is under way for it nor for those that it waits for, by way of others,
 * beside what is laid aside. All of them are in `near` then. False as well if they have more than so many tasks. */
static bool near_knot(run *r, size_t id, size_t *tasks) {
  id_stack *near = &r->near;
  near->count = 0;
  r->round += 2;
  mark(r, near, id, WANTED(r));
  for (size_t i = 0; i < near->count; ++i) {
    const request *q = &r->requests[near->items[i]];
    if (q->tasks > *tasks || moves(q)) return false;
    *tasks -= q->tasks;
    for (const frame *f = q->own; f; f = f->after_own) {
      const request *asked = laid_aside(q, f->rule) ? NULL : not_ended(r, f);
      if (asked && asked->round != WANTED(r)) mark(r, near, f->asked, WANTED(r));
    }
  }
  return true;
}

/* Leave the small knots that have come into being while the queue goes on. A survey finds the larger ones, too, but
 * beside a part without an end each survey is due after twice as many turns as the one before, and so every knot that a
 * question meets would double its cost. A look from a question that has begun to wait costs a constant.
 * Of the questions in a knot that have another inference, the one that was asked last takes it. If there is none, those
 * that wait for them get nothing from them either, and it is looked at from there. */
static void leave_near_knots(run *r) {
  enum { TASKS = 256 };
  if (r->now == r->npending) return; /* see untie */
  size_t begun = r->nhushed + 1, tasks = 0;
  while (r->nhushed) {
    if (r->nhushed < begun) {
      begun = r->nhushed;
      tasks = TASKS;
    }
    size_t id = r->hushed[--r->nhushed], last = SIZE_MAX;
    const request *q = &r->requests[id];
    if (!r->nchoices || !q->open || q->ended || !q->tasks || !near_knot(r, id, &tasks)) continue;
    for (size_t i = 0; i < r->near.count; ++i)
      if (has_choice(r, r->near.items[i]) && (last == SIZE_MAX || r->near.items[i] > last)) last = r->near.items[i];
    if (last != SIZE_MAX) {
      leave_knot(r, last);
      continue;
    }
    for (size_t i = 0; i < r->near.count; ++i)
      for (const frame *f = r->requests[r->near.items[i]].waiting; f && tasks; f = f->after_there, --tasks)
        if (!laid_aside(&r->requests[f->request], f->rule) && r->requests[f->request].round != WANTED(r))
          PUSH(r->hushed, r->nhushed, r->hushed_cap, f->request);
  }
}

/* Stop the questions that wait only for each other while nothing else waits
 * for them, and leave the knots beside which something goes on. This looks at
 * every question and every waiting frame. It is due after as many turns as
 * there were of them the last time, so all surveys together cost no more than
 * a constant for each turn. */
static void survey(run *r) {
  id_stack todo = {0};
  mark_wanted(r, &todo, false);
  for (size_t id = 0; id < r->nrequests; ++id) {
    request *q = &r->requests[id];
    if (q->open && !q->ended && q->round != WANTED(r)) close_request(r, q);
  }
  for (size_t id = 0; r->nchoices && id < r->nrequests; ++id) {
    const request *q = &r->requests[id];
    if (q->round == WANTED(r) && !q->ended && moves(q)) mark_moving(r, &todo, id);
  }
  for (size_t i = r->nchoices; i--;) {
    size_t id = r->choices[i];
    if (!has_choice(r, id) || r->requests[id].round != WANTED(r)) continue;
    leave_knot(r, id);
    mark_moving(r, &todo, id);
  }
  size_t kept = 0;
  for (size_t i = 0; i < r->nchoices; ++i)
    if (has_choice(r, r->choices[i])) r->choices[kept++] = r->choices[i];
  r->nchoices = kept;
  free(todo.items);
  r->doubtful_waiting = false;
  r->surveyed = r->turns;
  r->surveyed_size = r->nrequests + r->nwaiting;
}

static bool survey_due(const run *r) {
  return (r->doubtful_waiting || r->nchoices) && r->turns - r->surveyed > r->surveyed_size;
}

/* What stayed undecided in a turn is said of its question. */
static void note_doubt(run *r, size_t id) {
  if (r->undecided || r->chosen) r->requests[id].doubt = true;
  r->undecided = r->chosen = false;
}

/* Mark the questions that can still get an answer, or have an inference that
 * stayed undecided, and those that wait for one of them. When nothing is left
 * to do, all others have all their answers. Questions in a circle, which wait
 * for each other, do not end by themselves. */
static void mark_unsettled(run *r) {
  id_stack todo = {0};
  r->round += 2;
  for (size_t id = 0; id < r->nrequests; ++id) {
    const request *q = &r->requests[id];
    if (!q->ended && (!q->open || q->next_rule || q->doubt)) mark(r, &todo, id, WANTED(r));
  }
  while (todo.count) {
    const request *q = &r->requests[todo.items[--todo.count]];
    for (const frame *f = q->waiting; f; f = f->after_there)
      if (r->requests[f->request].round != WANTED(r)) mark(r, &todo, f->request, WANTED(r));
  }
  free(todo.items);
}

/* Whether the outermost question can have an answer that was not found, or an
 * answer that it has was compared without a decision. */
static bool doubtful(run *r) {
  const request *root = &r->requests[r->root];
  if (root->answered) return root->partial || root->doubt;
  id_stack todo = {0};
  bool doubt = mark_wanted(r, &todo, true);
  free(todo.items);
  return doubt;
}
