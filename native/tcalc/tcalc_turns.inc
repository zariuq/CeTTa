/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * An inference with an allowance. Where the first answer is enough, the
 * inferences for a question are taken one after the other, so one that does
 * not end keeps all others from their turn. When so many units have been used
 * since it began, an inference with an allowance is laid aside, with all that
 * is under way for its question, and the next one begins. What is asked only
 * for it is laid aside with it: the questions that go on are those that the
 * outermost one asks, by way of frames that are not laid aside.
 *
 * What is laid aside waits in lists, one for each question, and the questions
 * with such a list have their turns one after the other. Together they have as
 * many units as what goes on, and all of them while that has nothing to do. So
 * all that is under way has its turn after finitely many others, however the
 * questions are nested, and an inference that does not end hides no answer.
 * An allowance decides which work comes first. Nothing is dropped or done
 * twice. When the later inferences have ended without an answer, what was laid
 * aside for them goes on as before.
 *
 * But the part of each question in these turns gets smaller as long as others
 * are laid aside, too. An inference that has only a few steps left can wait for
 * a very long time then. So the outermost question with something laid aside is
 * tried in the plain order as well: from its beginning, and each inference until
 * it has ended, as if none had an allowance (try_in_order in tcalc_stack.inc).
 * Only what the stack does not decide has no try, above all a question that has
 * an answer and can get further ones from itself, by way of others (NO_TRY).
 * The first try has as many units as the allowance that was used up, and each
 * one has twice as many as the one before. All tries together have a quarter of
 * the units since something was laid aside. So
 * - where the stack comes to an end in this order, the question ends after at most
 *   sixteen times as many units, whatever the others do (or as many allowances,
 *   if that is more), and
 * - where it does not, all else takes at most a third more than without tries. */

static shares *shares_of(request *q) {
  if (!q->shares) {
    q->shares = resize(NULL, 1, sizeof *q->shares);
    *q->shares = (shares){0};
  }
  return q->shares;
}

/* The inference that has just begun for a question, with others behind it. The
 * limits are a heap, the one that is reached first at its top. */
static void set_limit(run *r, size_t id, size_t rule) {
  const request *q = &r->requests[id];
  size_t units = r->views.allowance(r->views.data, rule), i = r->nlimits;
  if (!units || units >= r->work) return;
  limit own = {.at = r->work - units, .request = id, .next = q->next_rule, .units = units, .opening = q->opening};
  PUSH(r->limits, r->nlimits, r->limit_cap, own);
  for (; i && r->limits[(i - 1) / 2].at < own.at; i = (i - 1) / 2) r->limits[i] = r->limits[(i - 1) / 2];
  r->limits[i] = own;
}

static limit take_limit(run *r) {
  limit first = r->limits[0], last = r->limits[--r->nlimits];
  size_t i = 0;
  for (size_t below; (below = 2 * i + 1) < r->nlimits; i = below) {
    below += below + 1 < r->nlimits && r->limits[below + 1].at > r->limits[below].at;
    if (r->limits[below].at <= last.at) break;
    r->limits[i] = r->limits[below];
  }
  r->limits[i] = last;
  return first;
}

/* The question is the last of those with a list. */
static void line_up(run *r, size_t id) {
  if (r->nbeside == r->beside_cap && r->next_beside > r->nbeside / 2) {
    r->nbeside -= r->next_beside;
    memmove(r->beside, r->beside + r->next_beside, r->nbeside * sizeof *r->beside);
    r->next_beside = 0;
  }
  PUSH(r->beside, r->nbeside, r->beside_cap, id);
}

/* An item of what is laid aside waits in the list of its question. */
static void hold(run *r, const work_item *item) {
  size_t id = request_of(item);
  shares *s = shares_of(&r->requests[id]);
  if (s->nheld == s->held_cap && s->next > s->nheld / 2) {
    s->nheld -= s->next;
    memmove(s->held, s->held + s->next, s->nheld * sizeof *s->held);
    s->next = 0;
  }
  PUSH(s->held, s->nheld, s->held_cap, *item);
  if (!s->queued) line_up(r, id);
  s->queued = true;
}

/* Whether something is in the lists. The first one is not empty then. */
static bool waits_beside(run *r) {
  for (; r->next_beside < r->nbeside; ++r->next_beside) {
    shares *s = r->requests[r->beside[r->next_beside]].shares;
    if (s && s->next < s->nheld) return true;
    if (s) s->queued = false;
  }
  return false;
}

static work_item take_beside(run *r) {
  size_t id = r->beside[r->next_beside++];
  shares *s = r->requests[id].shares;
  work_item item = s->held[s->next++];
  s->queued = s->next < s->nheld;
  if (s->queued) line_up(r, id);
  return item;
}

/* The question goes on: what is not laid aside in it returns to the queue. */
static void take_back(run *r, const request *q) {
  shares *s = q->shares;
  size_t kept = 0;
  for (size_t i = s->next; i < s->nheld; ++i) {
    work_item item = s->held[i];
    if (laid_aside(q, rule_of(&item))) s->held[kept++] = item;
    else if (item.kind == TRY_VALUE || item.kind == TRY_PARAMETER)
      PUSH(r->proposals, r->nproposals, r->proposal_cap, item);
    else push_item(r, item);
  }
  s->next = 0;
  s->nheld = kept;
}

/* The question has stopped. */
static void forget_shares(run *r, request *q) {
  shares *s = q->shares;
  if (!s) return;
  while (s->next < s->nheld) discard_item(r, &s->held[s->next++]);
  free(s->held);
  free(s);
  q->shares = NULL;
}

/* One unit pays for so many questions and frames that are gone through. */
enum { SEEN_FOR_ONE_UNIT = 64 };

static void pay_for_look(run *r, size_t seen) {
  size_t cost = seen / SEEN_FOR_ONE_UNIT;
  r->looked = seen % SEEN_FOR_ONE_UNIT;
  r->work -= cost < r->work ? cost : r->work;
}

/* The question goes on, and with it those that are asked for it. */
static void go_on(run *r, size_t id) {
  id_stack todo = {0};
  size_t seen = r->looked;
  r->idle = false;
  PUSH(todo.items, todo.count, todo.cap, id);
  while (todo.count) {
    request *q = &r->requests[todo.items[--todo.count]];
    q->seen = r->look;
    if (q->shares) take_back(r, q);
    ++seen;
    for (const frame *f = q->own; f; f = f->after_own, ++seen) {
      request *asked = laid_aside(q, f->rule) ? NULL : not_ended(r, f);
      if (!asked || !rests(r, asked)) continue;
      asked->seen = r->look;
      PUSH(todo.items, todo.count, todo.cap, f->asked);
    }
  }
  free(todo.items);
  pay_for_look(r, seen);
}

/* The present inference of the question has used what it may. */
static void lay_aside(run *r, const limit *reached) {
  size_t id = reached->request;
  request *q = &r->requests[id];
  shares *s = shares_of(q);
  if (!s->next_try) s->next_try = reached->units;
  bool rested = rests(r, q);
  if (!r->look) r->counted = r->work;
  s->split = q->next_rule - 1;
  s->laid = q->tasks;
  q->tied = 0;
  start_next(r, id);
  if (rested) return;
  ++r->look;
  go_on(r, r->root);
}

/* The later inferences of the question have ended: the others go on. */
static void take_up(run *r, size_t id) {
  request *q = &r->requests[id];
  if (!q->shares || !q->shares->split) return;
  q->shares->split = q->shares->laid = q->tied = 0;
  for (const frame *f = q->own; f; f = f->after_own) q->tied += f->tied;
  if (!rests(r, q)) go_on(r, id);
}

/* Whether an inference has reached its limit. It has none any more when its question has ended or has begun another. */
static bool limit_reached(run *r) {
  for (; r->nlimits && r->work <= r->limits[0].at; take_limit(r)) {
    const limit *l = &r->limits[0];
    const request *q = &r->requests[l->request];
    if (q->open && !q->ended && q->opening == l->opening && q->next_rule == l->next) return true;
  }
  return false;
}

static void reach_limits(run *r) {
  while (limit_reached(r)) {
    limit reached = take_limit(r);
    lay_aside(r, &reached);
  }
}

/* The units since the last turn are those of what had it. */
static void count_turn(run *r) {
  size_t units = r->counted - r->work;
  r->used[r->aside] += units;
  r->shared += units;
  r->counted = r->work;
}

/* The stack cannot decide the question in the plain order, however many units it has. */
#define NO_TRY SIZE_MAX

/* The outermost question that can have a try, or SIZE_MAX if there is none. */
static size_t to_be_tried(run *r) {
  id_stack todo = {0};
  size_t found = SIZE_MAX, seen = r->looked;
  r->round += 2;
  mark(r, &todo, r->root, WANTED(r));
  for (size_t i = 0; i < todo.count && found == SIZE_MAX; ++i, ++seen) {
    const request *q = &r->requests[todo.items[i]];
    if (q->shares && q->shares->next_try && q->shares->next_try != NO_TRY) found = todo.items[i];
    for (const frame *f = q->own; f && found == SIZE_MAX; f = f->after_own, ++seen) {
      const request *asked = not_ended(r, f);
      if (asked && asked->round != WANTED(r)) mark(r, &todo, f->asked, WANTED(r));
    }
  }
  free(todo.items);
  pay_for_look(r, seen);
  return found;
}

static bool try_in_order(run *r, size_t id, size_t units, size_t *used);

/* One try in the plain order, if it is due. */
static bool try_outermost(run *r) {
  enum { UNITS_OF_OTHERS = 3 };
  if (!r->look) return false;
  count_turn(r);
  if (r->shared < r->try_due) return false;
  size_t id = to_be_tried(r);
  if (id == SIZE_MAX) {
    r->try_due = 2 * r->shared + 1;
    return false;
  }
  size_t units = r->requests[id].shares->next_try, used;
  bool possible = units < r->work && units < SIZE_MAX / (2 * UNITS_OF_OTHERS) - r->tried;
  r->try_due = possible ? UNITS_OF_OTHERS * (r->tried + units) : SIZE_MAX;
  if (r->shared < r->try_due) return false;
  bool longer = try_in_order(r, id, units, &used);
  r->tried += used;
  if (!r->requests[id].ended) r->requests[id].shares->next_try = longer ? 2 * units : NO_TRY;
  return true;
}

/* Whether the next turn is for what is laid aside. While nothing goes on, what is laid aside runs up no debt. */
static bool turn_beside(run *r) {
  if (!r->look) return false;
  if (r->now < r->npending || r->next_proposal < r->nproposals) r->idle = false;
  count_turn(r);
  if (r->idle && r->used[false] < r->used[true]) r->used[false] = r->used[true];
  r->aside = (r->idle || r->used[true] < r->used[false]) && waits_beside(r);
  return r->aside;
}
