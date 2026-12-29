/* Part of the scoped inference service. See tcalc_stack.inc.
 *
 * What a call of the stack leaves in the table of terms, and what the run forgets.
 *
 * While the stack answers a question all others wait. It starts no other run, and what they hold was there when the call
 * began. So all that it has made can go, but for what these need:
 * - the question that was asked, with its answers;
 * - the questions that it leaves to the queue, since it leaves each one once at most, and those that it has taken from
 *   there, with their answers;
 * - the assumptions of the contexts that it has made, since contexts stay and are found by the numbers of these terms;
 * - what contexts ask of the steps around them;
 * - while the call is open, the questions that are open, those that lean on one of them, those whose answers they go
 *   through, and each value (keep_stack).
 * The other questions have ended. They stay as well unless the call has made too much for its room (TcTermRoom). That is
 * looked at when the call ends (end_call), and each time that a question has ended while others are open (set_full).
 * Whoever keeps a note about a term is told by the table (TcTermReader).
 *
 * A question that is gone is as if nobody had asked it, by this law:
 * - Only a question that has ended can go, never one that is open or that somebody waits for. So each circle is met as
 *   before.
 * - No verdict changes. When a question ends, all that it has asked has ended too, or ends with it. So it has exactly the
 *   answers that are derived (kept_iff_derives, see tcalc_stack.inc), or one of them where the first one is enough. That is
 *   a fact about the question and the inferences, whatever becomes of the others. So no refusal rests on what is gone, and
 *   whoever asks again gets the same answers in the same order: neither the inferences nor the atoms nor the contexts
 *   change while a run goes on. Only a first answer that was found while a question further down was open (`passing`) can be
 *   another one then, and it is derived as well.
 * - The budget pays for each question once. The run gets back the units that the dropped questions have used, each time that
 *   they are dropped, so it can ask each of them again. In all that is at most as much as it was given, so it still ends.
 *   But for whose turn it is these units have been used (give_back): for the share of the stack, for the allowance of an
 *   inference, and for the turns of those that are laid aside. Else one that comes to no end would use them up, and the
 *   others would wait for so long. So an inference with an allowance pays for what it asks again, and another one can have
 *   its turn earlier. That can change what is found first and how many units it takes, but not what is derived.
 * - So the smallest budget that is enough can be another one than where all stays. Mostly it is smaller, since units come back
 *   for a question that nobody asks again. It can be larger as well: the stack can leave its questions at another place,
 *   and then what is under way there is done again. So one that is hardly enough can say `incomplete` here and not where
 *   all stays, or the other way round, and one that is a little larger need not say the same. The answers that the
 *   session has kept go as well (tcalc_kept.inc). To find one of these again takes as many units as in a session that has
 *   just begun.
 * - The work stays within a constant factor. That is units and bytes of terms (BYTES_OF_UNIT). What is done again is at
 *   most a quarter of all that was dropped and of what fills the room. When it is more, the room doubles until that holds.
 *   A call drops something only when the calls have filled half of the room with different terms, or when it has itself
 *   made as many since the last time as were needed then. So as long as they do, no more is done again than is done for
 *   the first time, and after that each question comes again once at most. Nobody can remember all that is gone, so a
 *   sample tells how much of it is done again (keep_sample). A collection takes time for each term of the table, and there
 *   is one only when a call has made more than a small share of them. A sequence of smaller calls can still fill
 *   the room with questions. Their local compaction visits only entries made by the call that just ended. */

/* A question stays with its answers. This stands beside its new number, which is smaller. */
#define WITH_ANSWERS BY_STACK

/* What stays of a call, at its end or while it goes on. */
typedef struct {
  run *r;
  uint32_t answered;           /* the question that was asked, if it has an answer or has none, or zero */
  size_t count;                /* the questions of the call */
  uint32_t *number;            /* the new number of each of them, or zero */
  uint32_t *answer;            /* the same of its answers */
  size_t made;                 /* the call has made so many bytes */
  size_t units, work;          /* the questions that go have used so many, and that was so much work */
  size_t share, passed;        /* one of the sample stands for so much of it, and so much has passed since the last one */
} call_end;

/* Keep the logical collection charge of two triple slots per question
 * independent of the physical index. Changing it can change which
 * search runs out of its allowance first. */
static size_t size_with(size_t terms, const answer_stack *s) {
  return terms + s->nquestions * (sizeof(stack_question) + 2 * sizeof(TcTripleEntry)) +
         s->nanswers * sizeof(stack_answer) + s->live_masks * sizeof(stack_mask_slot);
}

static size_t twice(size_t bytes) { return bytes > SIZE_MAX / 2 ? SIZE_MAX : 2 * bytes; }

/* The least size of the room. It doubles as long as too much is done again. */
static size_t room_at_least(TcTermRoom *room, size_t bytes) {
  if (bytes < room->bytes) bytes = room->bytes;
  while (room->again > (room->dropped + bytes / BYTES_OF_UNIT) / 4) room->bytes = bytes = twice(bytes);
  return bytes;
}

/* A collection takes some time for each term of the table. So there is one only when a call has made such a share of it. */
enum { SMALL_SHARE_OF_TABLE = 32 };

/* While the call is open it drops terms when it has made as much since the last time as was needed then, and at least four
 * times the least size of the room. What earlier calls have left without need does not count as needed: else a call could
 * hold the more the more they have left, then the next ones could leave more, and so on. */
static void set_full(run *r) {
  answer_stack *s = r->stack;
  TcTermRoom *room = r->views.room;
  s->full = SIZE_MAX;
  if (!room || r->keeps_steps) return;
  size_t size = size_with(s->size, s), more = size > room->behind ? size - room->behind : 0;
  if (more < size / SMALL_SHARE_OF_TABLE) more = size / SMALL_SHARE_OF_TABLE;
  more = room->bytes ? twice(twice(room_at_least(room, more / 4))) : 0;
  if (more < SIZE_MAX - size) s->full = size + more;
}

static void begin_call(run *r) {
  answer_stack *s = r->stack;
  s->size = tc_terms_size(r->terms);
  s->call = (call_start){.terms = tc_terms_mark(r->terms), .questions = s->nquestions, .answers = s->nanswers,
                         .contexts = r->contexts->count, .spent = units_spent(r),
                         .size = size_with(s->size, s)};
  set_full(r);
}

static bool keep_term(TcRetainer *kept, tr_term term) { return !term || tc_retain_term(kept, term); }

/* What the run needs of the call beside its questions. */
static bool keep_contexts(const run *r, size_t from, TcRetainer *kept) {
  const tc_contexts *t = r->contexts;
  for (size_t i = from; i < t->count; ++i) {
    const tc_context *c = &t->nodes[i]->value;
    const tc_assumption *last = &c->entries[c->count - 1];
    if (!keep_term(kept, last->input) || !keep_term(kept, last->output)) return false;
  }
  /* an older context can have been looked at for the first time */
  for (size_t i = 0; i < r->context_asks->capacity; ++i) {
    uint32_t asked = r->context_asks->slots[i].value;
    if (asked != NOTHING_FORMED && !keep_term(kept, asked)) return false;
  }
  return true;
}

static bool keep_question(call_end *e, size_t at, bool with_answers, TcRetainer *kept) {
  const answer_stack *s = e->r->stack;
  const stack_question *q = &s->questions[s->call.questions + at];
  e->number[at] = with_answers ? WITH_ANSWERS : 1;
  if (!kept) return true; /* only the question table is being compacted */
  if (!keep_term(kept, q->input)) return false;
  for (uint32_t a = with_answers ? q->first : 0; a; a = s->answers[a - 1].next)
    if (!keep_term(kept, s->answers[a - 1].output)) return false;
  return true;
}

/* A question with which the stack goes on stays with its answers. */
static bool keep_for_stack(call_end *e, uint32_t question, TcRetainer *kept) {
  size_t older = e->r->stack->call.questions;
  return question <= older || e->number[question - older - 1] || keep_question(e, question - older - 1, true, kept);
}

/* What the stack needs to go on: the questions that are open, those whose answers they read, and all values. */
static bool keep_stack(call_end *e, TcRetainer *kept) {
  const answer_stack *s = e->r->stack;
  for (size_t i = 0; i < s->nframes; ++i)
    if (!keep_for_stack(e, s->frames[i].question, kept) || !keep_for_stack(e, s->frames[i].asked, kept)) return false;
  for (size_t i = 0; i < s->nchoices; ++i) {
    const stack_choice *c = &s->choices[i];
    if (!keep_term(kept, c->pattern) || !keep_term(kept, c->value) ||
        !keep_for_stack(e, c->answer ? s->answers[c->answer - 1].question : 0, kept)) return false;
  }
  for (size_t i = 0; i < s->nvalues; ++i) if (!keep_term(kept, s->values[i])) return false;
  return true;
}

/* Some of the questions that go are remembered without their answers: one for each share of the work that all of them
 * have taken so far in this operation, and each one that has taken more than that. Their inputs may take little of what
 * the call has made. */
static bool keep_sample(call_end *e, TcRetainer *kept) {
  enum { SHARES = 64, SMALL_SAMPLE = 4096 };
  const stack_question *q = e->r->stack->questions + e->r->stack->call.questions;
  const TcTermRoom *room = e->r->views.room;
  for (size_t i = 0; i < e->count; ++i) {
    if (e->number[i] || !q[i].ended) continue;
    e->units += q[i].units;
    e->work += q[i].work;
  }
  e->share = (room->dropped + e->work) / SHARES + 1;
  e->passed = room->passed;
  if (!room->bytes) return true;
  size_t most = kept ? tc_retained_size(kept) + e->made / SHARES + SMALL_SAMPLE : 0;
  for (size_t i = 0; i < e->count && (!kept || tc_retained_size(kept) < most); ++i) {
    if (e->number[i] || !q[i].ended) continue;
    if (q[i].work < e->share) {
      if ((e->passed += q[i].work) < e->share) continue;
      e->passed -= e->share;
    }
    if (!keep_question(e, i, false, kept)) return false;
  }
  return true;
}

/* All roots of a collection at the end of a call that are not older than it. */
static bool keep_for_others(TcRetainer *kept, const void *data) {
  call_end *e = *(call_end *const *)data;
  const run *r = e->r;
  const call_start *start = &r->stack->call;
  const stack_question *q = r->stack->questions + start->questions;
  if (!keep_contexts(r, start->contexts, kept) || !keep_stack(e, kept)) return false;
  for (size_t i = 0; i < e->count; ++i) {
    bool left = !q[i].ended && !q[i].given_back, wanted = start->questions + i + 1 == e->answered || q[i].request;
    bool in_sample = q[i].given_back && q[i].work; /* of an earlier collection in this call */
    if ((left || wanted || in_sample) && !e->number[i] && !keep_question(e, i, wanted, kept)) return false;
  }
  return keep_sample(e, kept);
}

/* The new numbers. Zero stays zero, and what is older than the call has its own. */
static uint32_t moved_question(const call_end *e, uint32_t question) {
  size_t older = e->r->stack->call.questions;
  return question <= older ? question : e->number[question - older - 1] & ~WITH_ANSWERS;
}
static uint32_t moved_answer(const call_end *e, uint32_t answer) {
  size_t older = e->r->stack->call.answers;
  return answer <= older ? answer : e->answer[answer - older - 1];
}

/* The frames go on with the new numbers. The texts of their inferences are read again, since the collection has taken
 * back what was read of them. */
static void move_frames(const call_end *e) {
  run *r = e->r;
  answer_stack *s = r->stack;
  for (size_t i = 0; i < s->nframes; ++i) {
    stack_frame *f = &s->frames[i];
    f->question = moved_question(e, f->question);
    f->asked = moved_question(e, f->asked);
    if (f->rule) read_for_stack(r, f->rule - 1);
    for (size_t k = f->choices, end = i + 1 < s->nframes ? f[1].choices : s->nchoices; k < end; ++k) {
      stack_choice *c = &s->choices[k];
      c->scheme = goal_schemes(r, f->rule - 1, c->goal).output;
      c->answer = moved_answer(e, c->answer);
      c->next = moved_answer(e, c->next);
    }
  }
}

/* Questions and answers move up to those that stay. They get the next numbers, in their order, and the tables of the run
 * find them there. An answer comes behind those that its question has already. */
static void close_gaps(call_end *e) {
  run *r = e->r;
  answer_stack *s = r->stack;
  size_t from = s->call.questions, older = s->call.answers, answers = s->nanswers;
  s->nquestions = from;
  for (size_t i = 0; i < e->count; ++i) {
    stack_question q = s->questions[from + i];
    uint32_t judgment = judgment_key(q.judgment, q.by_inferences), before = (uint32_t)(from + i + 1) | BY_STACK, now = 0;
    if (e->number[i]) {
      if (q.ended && !(e->number[i] & WITH_ANSWERS)) {
        /* it is in the sample: if somebody asks it again, so much work counts (asked_again) */
        q.ended = false;
        q.given_back = true;
        if (q.work < e->share) q.work = in_32_bits(e->share);
      }
      if (q.first) q.first = q.last = 0; /* without answers it has a place, which stays */
      if (q.leaning) s->leaning[q.place] = (uint32_t)s->nquestions + 1;
      if (q.request && r->requests[q.request - 1].on_stack == from + i + 1) r->requests[q.request - 1].on_stack = (uint32_t)s->nquestions + 1;
      s->questions[s->nquestions++] = q;
      now = (uint32_t)s->nquestions | BY_STACK;
      e->number[i] = (uint32_t)s->nquestions | (e->number[i] & WITH_ANSWERS);
    } else release_question_mask(s, &q);
    /* a question that a try has given back can have been asked again: then that one stands there */
    cetta_mam_row_move(&r->known, (CettaMamRowKey){judgment, q.input, q.context}, before, now);
  }
  for (size_t i = older; i < answers; ++i)
    tc_triple_replace(&r->outputs, s->answers[i].question | BY_STACK, s->answers[i].output, ANYTHING, (uint32_t)i + 1, 0);
  s->nanswers = older;
  for (size_t i = older; i < answers; ++i) {
    stack_answer a = s->answers[i];
    uint32_t number = e->number[a.question - from - 1];
    if (!(number & WITH_ANSWERS)) continue;
    a.question = number & ~WITH_ANSWERS;
    a.next = 0;
    stack_question *q = &s->questions[a.question - 1];
    add_answer(r, q, a, (stack_proof){0});
    e->answer[i - older] = (uint32_t)s->nanswers;
    /* one that has ended gets no other answer */
    if (!q->ended && !tc_triple_put(&r->outputs, a.question | BY_STACK, a.output, ANYTHING, (uint32_t)s->nanswers))
      tc_out_of_memory();
  }
  move_frames(e);
}

/* The index lets go of its contexts with each collection (index_collected). Those of this run have kept their terms, so
 * the run and the next ones find there again what questions have for their contexts. */
static void share_contexts(run *r) {
  if (!r->index->contexts) r->index->contexts = tc_contexts_shared(r->contexts);
}

/* The run has so many units more. All that counts how many have been used counts them as before. */
static void give_back(run *r, size_t units) {
  r->work += units;
  r->stack->begun += units;
  if (r->stack->until) r->stack->until += units;
  for (size_t i = 0; i < r->stack->nframes; ++i) if (r->stack->frames[i].limit) r->stack->frames[i].limit += units;
  for (run *of = r; of; of = of->parent) {
    if (of->stack) of->stack->units += units;
    of->counted += units;
    for (size_t i = 0; i < of->nlimits; ++i) of->limits[i].at += units;
  }
}

/* How much of the room is still free at the end of a call, where the table has this size.
 *
 * As needed counts the whole table but for what earlier calls of the operation have left without need (`behind`). So it is
 * - the terms that are older than the operation, and those that the queue has made;
 * - what this call has made and what had to stay when it last dropped something;
 * - what had to stay of the calls that were dropped, and all of those that have made little (end_call).
 * That is measured here, at the end of each call and before anything of it is dropped. `needed` is the largest value in
 * this operation.
 *
 * The room is twice as large as that, and what calls leave without need has to fit into it. So a table is at most three
 * times as large as it has been without these leftovers at one time. And that is at most twice what had to stay, by
 * set_full. Four things are outside of these bounds: the least size of the room, a room that has doubled since too much
 * was done again, terms that are not dropped though they do not fit, since the collection gets no memory or the run has
 * got back all the units that it may, and a long row of calls that have made little. */
static size_t free_room(TcTermRoom *room, size_t size) {
  if (!room->bytes) return 0;
  if (size > room->behind && size - room->behind > room->needed) room->needed = size - room->behind;
  size_t bytes = room_at_least(room, twice(room->needed));
  return bytes > room->behind ? bytes - room->behind : 0;
}

/* Drops all that the call has made so far and that nobody needs. False if the table has no memory for that, or if the run
 * has got back all the units that it may: then all stays as it is. */
static bool drop_terms(run *r, uint32_t answered, size_t made) {
  answer_stack *s = r->stack;
  TcTermRoom *room = r->views.room;
  TcTerms *terms = tr_ctx_table(tr_state_ctx(r->snapshot));
  uint64_t used = units_spent(r) - s->call.spent + tc_formation_saves(terms);
  if (used > room->credit) return false;
  call_end e = {.r = r, .answered = answered, .made = made, .count = s->nquestions - s->call.questions};
  e.number = calloc(e.count + 1, sizeof *e.number);
  e.answer = calloc(s->nanswers - s->call.answers + 1, sizeof *e.answer);
  call_end *given = &e;
  bool dropped = e.number && e.answer && tc_terms_collect_new(terms, &s->call.terms, keep_for_others, &given);
  if (dropped) {
    close_gaps(&e);
    bf_free(&r->run_bframes);
    share_contexts(r);
    give_back(r, e.units);
    room->credit -= used;
    room->dropped += e.work;
    room->passed = e.passed;
    s->call.spent = units_spent(r);
    s->size = tc_terms_size(terms);
  }
  free(e.number);
  free(e.answer);
  return dropped;
}

/* A question has ended while others are open, and the table is full. */
static void drop_inside(run *r) {
  answer_stack *s = r->stack;
  drop_terms(r, 0, size_with(s->size, s) - s->call.size);
  set_full(r);
}

/* Short calls can leave many more questions than terms. Once the questions alone fill the room, let go of
 * inexpensive, completed ones in the suffix of each call. There is no traversal of the term table. The first
 * question supplies the return value. The queue names other questions by their requests. Retain both, with
 * their answers, and every open or sampled question. The prefix, contexts and all term numbers stay put.
 * As in drop_terms the sample measures repeated work and the credit bounds the total refund. */
static void drop_local_questions(run *r, uint32_t answered) {
  enum { SHORT_WORK = 8 };
  answer_stack *s = r->stack;
  TcTermRoom *room = r->views.room;
  size_t count = s->nquestions - s->call.questions;
  if (count < 2 || s->nframes || s->nchoices || s->nleaning || !room->credit) return;
  call_end e = {.r = r, .answered = answered, .count = count};
  e.number = calloc(count + 1, sizeof *e.number);
  e.answer = calloc(s->nanswers - s->call.answers + 1, sizeof *e.answer);
  if (e.number && e.answer) {
    for (size_t i = 0; i < count; ++i) {
      size_t at = s->call.questions + i;
      const stack_question *q = &s->questions[at];
      if (!q->ended || q->given_back || q->request || at + 1 == answered || q->work > SHORT_WORK)
        e.number[i] = WITH_ANSWERS;
    }
    if (keep_sample(&e, NULL) && e.work && e.units <= room->credit) {
      close_gaps(&e);
      give_back(r, e.units);
      room->credit -= e.units;
      room->dropped += e.work;
      room->passed = e.passed;
    }
  }
  free(e.number);
  free(e.answer);
}

/* The end of a call. What it leaves without need stays if it takes at most half of the room that is free. If it takes
 * more, a collection drops it. That takes some time for each term of the table, so what is left by a call stays in any
 * case if it has made a small share of them. A run whose steps somebody reads keeps them all, and one that has spent its
 * budget needs no room. */
static void end_call(run *r, uint32_t answered) {
  TcTermRoom *room = r->views.room;
  if (!room || r->keeps_steps || r->cut) return;
  const answer_stack *s = r->stack;
  size_t size = size_with(tc_terms_size(r->terms), s), made = size - s->call.size;
  bool small = room->bytes && made < size / SMALL_SHARE_OF_TABLE, stays = made <= free_room(room, size) / 2 || small;
  if (small) {
    if (size_with(0, s) > room->bytes) drop_local_questions(r, answered);
  } else if (stays || !drop_terms(r, answered, made)) room->behind += made;
}
