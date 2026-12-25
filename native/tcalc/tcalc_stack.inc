/* Part of the scoped inference service. See tcalc_inference.c.
 *
 * Questions that are answered on a stack.
 *
 * In the queue every question, every inference for it and every answer that is
 * received waits for its turn, so nothing keeps anything else from its turn.
 * Most questions do not need this: they are closed, the values of their
 * inferences are found by matching, and they end. Such a question is answered
 * depth first. Its inferences are taken in the order of the program, and the
 * question of a premise is answered before the inference goes on. A few words
 * are kept for each question and each answer. Where somebody reads the steps
 * of a derivation they are written when the queue takes an answer (step_of).
 *
 * The stack decides only what it can decide in this way. It leaves its
 * questions to the queue when it meets a question that is open, on the stack
 * itself or in the queue, when an inference needs more than matching, when the
 * try of one that has an allowance is over (try_limit), and when it has
 * used up its share (within_share). The queue begins with the outermost
 * one of them, and what has ended is known. So nothing is ever concluded from a
 * question that is open: no refusal rests on one. Each question is left to the
 * queue once at most, and the queue then does no less for it than the stack
 * had done.
 *
 * What has ended is answered as the inferences say, with nothing too much and
 * nothing missing. An answer is kept when an inference gives it from kept
 * answers, so it is derived. A question ends without `partial` and `doubt` when
 * each inference that agrees with it has been tried with all answers of the
 * questions that it asks, and these have ended in the same way. So the questions
 * without the two marks are a table that the inferences do not lead out of, and
 * such a table has every answer that is derived: kept_iff_derives, in
 * Mettapedia/GSLT/Compilation/Hosting/Premises/WellModedInferences.lean. The
 * theorem is about inferences whose unknowns have their values in time, as here
 * where matching finds them, and whose conditions do not change while the table
 * grows. An absence is such a condition, since what it asks can never come to
 * ask the judgment of the question (descends). */

/* In place of an inference: an assumption of the question, by its place. */
#define ASSUMED (UINT32_C(1) << 31)
/* The same, with a place that no assumption has: the answer is computed. */
#define COMPUTED UINT32_MAX

typedef struct {
  uint32_t judgment;
  tr_term input;
  uint32_t context;               /* the number of its assumptions */
  uint32_t names;                 /* it has the names below this one, and its inferences open the next ones */
  uint32_t first, last;           /* its answers, counted from one, or zero */
  uint32_t request;               /* the same question in the queue, counted from one, once it is there */
  bool ended;                     /* if not, it is on the stack or left to the queue */
  bool given_back;                /* or this: it is as if nobody had asked it */
  bool wants_first;
  bool by_inferences : 1, answered : 1, partial : 1, doubt : 1; /* as in a request */
} stack_question;

/* What an inference cites or reads at a goal: an answer with the names under which it is cited, or an atom. */
typedef union {
  struct { uint32_t answer; TcNumberSet names; } cited;
  tr_occ read;
} stack_use;

typedef struct {
  uint32_t question;
  tr_term output;
  uint32_t next : 31;      /* the next answer of the question, or zero */
  uint32_t on_absence : 1; /* as in its note */
} stack_answer;

/* How an answer was found, where its step can be read. */
typedef struct {
  uint32_t by;   /* the inference, counted from one, or ASSUMED with the assumption, counted from one, or COMPUTED */
  uint32_t uses; /* where its own begin, one for each premise and each read of the inference */
  uint32_t step; /* its number in the evidence, once it is there, or zero */
} stack_proof;

/* A question on the stack with the inference that is under way for it. */
typedef struct {
  uint32_t question;
  uint32_t rule;                /* the inference, counted from one, or zero */
  uint32_t goal;                /* the next one of the inference */
  uint32_t asked;               /* the question whose answers it waits for, or zero */
  TcNumberSet reached;          /* the names under which it reads them */
  const uint32_t *candidates;   /* the inferences that can agree with the question, counted from one (tcalc_conclusions.h) */
  uint32_t ncandidates, next;   /* how many, and how many have had their turn */
  size_t values, uses, choices; /* where its own begin */
  size_t units;                 /* it has used, without the questions that it has asked */
  size_t limit;                 /* with so many units left the try of its inference is over, or that of one further down */
  bool begun;                   /* its assumptions have answered it */
  bool formed;                  /* the text of the inference shows that it keeps the sorts */
} stack_frame;

/* A goal that can hold in another way: with the next answer, or with the next atom. */
typedef struct {
  uint32_t goal, scheme;       /* the scheme of what it expects */
  uint32_t answer, next;       /* the present answer and the one behind it, or zero */
  TcNumberSet reached;
  tr_term pattern, value;      /* what is looked for in the store, and the present answer or atom */
  tr_matches search;
  tr_occ read;
  size_t values, uses;         /* the values before the goal, and how many uses there were */
} stack_choice;

/* An inference as the stack reads it, found out once: the numbers of its schemes (tcalc_closed.h), of the input and the
 * output of a goal or of the two sides of an equation, and what its text says. */
typedef struct {
  uint32_t input, output;
} stack_schemes;

typedef struct {
  enum { NOT_READ, FOR_STACK, FOR_QUEUE } state;
  bool one_arity;      /* see TcClosedPlace */
  stack_schemes own;
  size_t goals;        /* where the schemes of its goals begin */
} stack_inference;

typedef struct stack_program {
  stack_inference *inferences;
  size_t count;
  stack_schemes *goals;
  size_t ngoals, goal_cap;
} stack_program;

typedef struct answer_stack {
  stack_question *questions;
  size_t nquestions, question_cap;
  stack_answer *answers;
  size_t nanswers, answer_cap;
  stack_proof *proofs; /* of these answers, if the run keeps steps, and else none */
  size_t nproofs, proof_cap;
  stack_use *uses; /* of the proofs */
  size_t nuses, use_cap;
  stack_frame *frames;
  size_t nframes, frame_cap;
  tr_term *values;
  size_t nvalues, value_cap;
  stack_use *found; /* of the inferences under way */
  size_t nfound, found_cap;
  stack_choice *choices;
  size_t nchoices, choice_cap;
  tc_assumption *made; /* what an inference assumes for a premise */
  size_t nmade, made_cap;
  uint32_t *todo;
  size_t ntodo, todo_cap;
  /* Units: as many were left when the stack was made, and when it began last. It has used `lost` for questions that it
   * has left. At `look` it finds out whether it can go on. */
  size_t units, begun, lost, look;
} answer_stack;

typedef enum {
  HOLDS,  /* the goal holds, and the inference goes on */
  MISSES, /* it does not go on in this way */
  WAITS,  /* another question comes first */
  ENDS,   /* the question has all the answers that it needs */
  STUCK   /* the stack does not decide it */
} stack_outcome;

static stack_outcome outcome_of(TcClosedAnswer answer) {
  return answer == TC_CLOSED_YES ? HOLDS : answer == TC_CLOSED_NO ? MISSES : STUCK;
}

static stack_frame *top_frame(answer_stack *s) { return &s->frames[s->nframes - 1]; }

static const tc_context *context_on_stack(const run *r, const stack_question *q) {
  return numbered_context(r->contexts, q->context);
}

/* The question as the queue has it. */
static request as_request(run *r, const stack_question *q) {
  const tc_context *context = context_on_stack(r, q);
  request made = {.judgment = q->judgment, .input = read_term(r->contexts, q->input), .context = context, .ctx = context->entries,
                  .nctx = context->count, .names = q->names, .by_inferences = q->by_inferences};
  record_names(r, &made);
  return made;
}

/* Whether the stack can take this inference, as far as its text says it. */
static bool stackable(run *r, size_t at) {
  const tc_call_rule *rule = &r->rules[at];
  if (rule->producer || rule->admission || rule->parameters > rule->locals || (rule->ngoals && !rule->goals) ||
      rule->judgment == r->views.computation) return false;
  for (uint32_t i = 0; rule->fresh_parents && i < rule->fresh; ++i) if (rule->fresh_parents[i] > i) return false;
  for (uint32_t i = 0; rule->local_depths && i < rule->locals; ++i) if (rule->local_depths[i] > rule->fresh) return false;
  for (size_t i = 0; i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    switch (g->kind) {
    case TC_CALL_PREMISE:
      if (r->views.deeper && r->views.deeper(r->views.data, at, i)) return false;
      /* fall through */
    case TC_CALL_ABSENT:
      if (g->as.call.judgment == r->views.computation || (g->as.call.nscope && !g->as.call.scope)) return false;
      for (size_t k = 0; k < g->as.call.nscope; ++k) {
        const tc_scope *change = &g->as.call.scope[k];
        if (change->kind == TC_SCOPE_WITH ? change->with.family != TC_CALL_BINDING && change->with.judgment == r->views.computation :
            change->kind != TC_SCOPE_RESET || (change->nfamilies && !change->families)) return false;
      }
      break;
    case TC_CALL_EMPTY:
      if (g->as.empty.nfamilies && !g->as.empty.families) return false;
      break;
    case TC_CALL_EQUATION:
    case TC_CALL_APART:
    case TC_CALL_READ: break;
    default: return false;
    }
  }
  return true;
}

static void free_stack_program(stack_program *p) {
  if (!p) return;
  free(p->inferences);
  free(p->goals);
  free(p);
}

/* What the stack reads of this inference. A collection of the table of terms has taken it back (closed_terms). */
static const stack_inference *read_for_stack(run *r, size_t at) {
  TcInferenceIndex *x = r->index;
  stack_program *p = x->stack;
  if (!p) {
    x->stack = p = resize(NULL, 1, sizeof *p);
    *p = (stack_program){0};
  }
  if (at >= p->count) {
    size_t count = p->count ? 2 * p->count : 64;
    while (count <= at) count *= 2;
    p->inferences = resize(p->inferences, count, sizeof *p->inferences);
    memset(p->inferences + p->count, 0, (count - p->count) * sizeof *p->inferences);
    p->count = count;
  }
  stack_inference *i = &p->inferences[at];
  if (i->state != NOT_READ) return i;
  const tc_call_rule *rule = &r->rules[at];
  i->state = stackable(r, at) ? FOR_STACK : FOR_QUEUE;
  if (i->state == FOR_QUEUE) return i;
  i->own = (stack_schemes){scheme_of(r, rule->input), scheme_of(r, rule->output)};
  i->goals = p->ngoals;
  for (size_t k = 0; k < rule->ngoals; ++k) {
    const tc_call_goal *g = &rule->goals[k];
    stack_schemes own = {0};
    if (g->kind == TC_CALL_PREMISE || g->kind == TC_CALL_ABSENT)
      own = (stack_schemes){scheme_of(r, g->as.call.input), g->as.call.output ? scheme_of(r, g->as.call.output) : 0};
    else if (g->kind == TC_CALL_READ) own.output = scheme_of(r, g->as.read.pattern);
    else if (g->kind != TC_CALL_EMPTY) own = (stack_schemes){scheme_of(r, g->as.equation.left), scheme_of(r, g->as.equation.right)};
    PUSH(p->goals, p->ngoals, p->goal_cap, own);
  }
  i->one_arity = one_arity(r, at, tr_state_ctx(r->snapshot));
  return i;
}

/* Room for so many values behind the others. */
static size_t room_for_values(answer_stack *s, size_t count) {
  size_t at = s->nvalues;
  while (count > s->value_cap - at) s->values = more_room(s->values, &s->value_cap, sizeof *s->values);
  s->nvalues = at + count;
  return at;
}

/* Where the schemes of the inference that is under way are read, with these values. */
static TcClosedPlace stack_place(const run *r, const stack_frame *f, size_t values) {
  const answer_stack *s = r->stack;
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  return (TcClosedPlace){.values = s->values + values, .first = s->questions[f->question - 1].names,
                         .opened = rule->fresh, .depths = rule->local_depths, .parents = rule->fresh_parents,
                         .one_arity = r->index->stack->inferences[f->rule - 1].one_arity, .names = r->contexts->names};
}

static stack_schemes own_schemes(const run *r, size_t rule) { return r->index->stack->inferences[rule].own; }

static stack_schemes goal_schemes(const run *r, size_t rule, size_t goal) {
  const stack_program *p = r->index->stack;
  return p->goals[p->inferences[rule].goals + goal];
}

static TcClosedAnswer fill_scheme(run *r, const TcClosedPlace *place, uint32_t scheme, tr_term *value) {
  uint32_t missing;
  return tc_closed_fill(r->closed, scheme, place, value, &missing);
}

/* A unit of the question on top. */
static bool pay_here(run *r) {
  if (!pay(r)) return false;
  ++top_frame(r->stack)->units;
  return true;
}

/* What the inference assumes for a premise, in the order of its changes. False where the stack does not decide it. */
static bool make_assumptions(run *r, const TcClosedPlace *place, const tc_scope *changes, size_t count) {
  answer_stack *s = r->stack;
  s->nmade = 0;
  for (size_t i = 0; i < count; ++i) {
    if (changes[i].kind != TC_SCOPE_WITH) continue;
    tc_assumption a = changes[i].with;
    operand_role result = a.family == TC_CALL_BINDING ? SORT_OPERAND : PLAIN_OPERAND;
    if (fill_at(r, place, changes[i].with.input, &a.input) != TC_CLOSED_YES ||
        fill_at(r, place, changes[i].with.output, &a.output) != TC_CLOSED_YES ||
        !sorts_written(r, result, TR_NONE, &a.output)) return false;
    PUSH(s->made, s->nmade, s->made_cap, a);
  }
  return true;
}

/* The context in which the judgment of a goal has to be absent, with what the inference has just assumed for it. What it
 * has taken back since is not there. */
static const tc_context *absence_context(run *r, const tc_context *own, const tc_call_goal *g) {
  return context_of_facts(r->contexts, changed_facts(r->contexts, own->facts, g->as.call.scope, g->as.call.nscope, r->stack->made));
}

/* The next inference whose conclusion agrees with the question of this frame. Its unknowns in the conclusion have their
 * values then, from `values` on. MISSES if there is none. The candidates are more than those that agree, and how many
 * more is a matter of the index, so nothing may depend on one that does not. */
static stack_outcome next_agreeing(run *r, stack_frame *f, size_t values) {
  answer_stack *s = r->stack;
  const stack_question *q = &s->questions[f->question - 1];
  const tc_context *context = context_on_stack(r, q);
  while (f->next < f->ncandidates) {
    f->rule = f->candidates[f->next++];
    const tc_call_rule *rule = &r->rules[f->rule - 1];
    if (ends_at_once(r, context, rule)) continue;
    const stack_inference *i = read_for_stack(r, f->rule - 1);
    if (i->state == FOR_QUEUE) {
      if (operations_differ(r, rule->input, read_term(r->contexts, q->input))) continue;
      return STUCK;
    }
    s->nvalues = values;
    room_for_values(s, rule->locals);
    for (uint32_t k = 0; k < rule->locals; ++k) s->values[values + k] = TR_NONE;
    TcClosedPlace place = stack_place(r, f, values);
    TcClosedAnswer agrees = tc_closed_match(r->closed, i->own.input, &place, q->input);
    if (agrees != TC_CLOSED_NO) return outcome_of(agrees);
  }
  f->rule = 0;
  return MISSES;
}

/* Whether an inference behind the present one can give an answer to the question of this frame as well. */
static stack_outcome another_agrees(run *r, const stack_frame *f) {
  answer_stack *s = r->stack;
  if (f->next == f->ncandidates) return MISSES;
  stack_frame at = *f;
  size_t before = s->nvalues;
  stack_outcome found = next_agreeing(r, &at, before);
  s->nvalues = before;
  return found;
}

/* An answer comes behind those that its question has. */
static void add_answer(run *r, stack_question *q, stack_answer made, stack_proof proof) {
  answer_stack *s = r->stack;
  PUSH(s->answers, s->nanswers, s->answer_cap, made);
  if (r->keeps_steps) PUSH(s->proofs, s->nproofs, s->proof_cap, proof);
  if (s->nanswers >= BY_STACK) tc_out_of_memory();
  uint32_t number = (uint32_t)s->nanswers;
  if (q->last) s->answers[q->last - 1].next = number & (BY_STACK - 1);
  else q->first = number;
  q->last = number;
}

/* Whether the answer that is found now rests on an absence: its inference asks for one, or an answer that it cites
 * rests on one. That can only be where the judgment depends on the whole context. */
static bool absence_on_stack(run *r, const stack_frame *f) {
  const answer_stack *s = r->stack;
  if (!f->rule || !dependency_of(r, s->questions[f->question - 1].judgment).whole) return false;
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  const stack_use *use = s->found + f->uses;
  for (size_t i = 0; i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    if (g->kind == TC_CALL_ABSENT || g->kind == TC_CALL_EMPTY) return true;
    if (g->kind == TC_CALL_PREMISE && s->answers[use->cited.answer - 1].on_absence) return true;
    use += g->kind == TC_CALL_PREMISE || g->kind == TC_CALL_READ;
  }
  return false;
}

/* Whether the question has an answer with this output. The first ones are compared one by one. If there are `many`, the
 * others are in the table. */
static bool has_output(const run *r, uint32_t question, tr_term output, bool *many) {
  const answer_stack *s = r->stack;
  uint32_t a = s->questions[question - 1].first, few = 0;
  for (; a && few < FEW_ANSWERS; a = s->answers[a - 1].next, ++few) if (s->answers[a - 1].output == output) return true;
  *many = few == FEW_ANSWERS;
  return *many && tc_triple_get(&r->outputs, question | BY_STACK, output, ANYTHING);
}

/* An answer to the question on top. ENDS if it is enough. */
static stack_outcome keep_answer(run *r, tr_term output, uint32_t by, bool more) {
  answer_stack *s = r->stack;
  const stack_frame *f = top_frame(s);
  stack_question *q = &s->questions[f->question - 1];
  bool many;
  if (has_output(r, f->question, output, &many)) return MISSES;
  if (s->nuses >= UINT32_MAX) tc_out_of_memory();
  add_answer(r, q, (stack_answer){.question = f->question, .output = output, .on_absence = absence_on_stack(r, f)},
             (stack_proof){.by = by, .uses = (uint32_t)s->nuses});
  if (many && !tc_triple_put(&r->outputs, f->question | BY_STACK, output, ANYTHING, (uint32_t)s->nanswers)) tc_out_of_memory();
  for (size_t i = f->uses; r->keeps_steps && i < s->nfound; ++i) PUSH(s->uses, s->nuses, s->use_cap, s->found[i]);
  bool nothing = r->views.nothing && output == r->views.nothing;
  if (!q->wants_first && !nothing) return MISSES;
  if (!nothing && !more && !q->doubt) {
    /* another one can come, from an inference that has not had its turn */
    stack_outcome other = pay_here(r) ? another_agrees(r, f) : STUCK;
    if (other == STUCK) return STUCK;
    more = other == HOLDS;
  }
  q->answered = true;
  q->partial = !nothing && (more || q->doubt);
  return ENDS;
}

/* The assumptions of a question answer it before its inferences do. */
static stack_outcome take_assumptions(run *r, const stack_question *of) {
  request q = {.judgment = of->judgment, .input = of->input, .context = context_on_stack(r, of)};
  q.ctx = q.context->entries;
  q.nctx = q.context->count;
  size_t count, *places = answering_places(r, &q, q.input, r->snapshot, &count);
  size_t agree = count ? count - 1 : 0; /* those from here on have the same output */
  while (agree && q.ctx[places[agree - 1]].output == q.ctx[places[count - 1]].output) --agree;
  stack_outcome found = MISSES;
  for (size_t i = 0; i < count && found == MISSES; ++i)
    found = keep_answer(r, q.ctx[places[i]].output, ASSUMED | (uint32_t)(places[i] + 1), i < agree);
  free(places);
  return found;
}

/* The machine answers the question on top, if it does. ENDS with its answer or with none, or in doubt at a limit. */
static stack_outcome compute_on_stack(run *r) {
  answer_stack *s = r->stack;
  stack_frame *f = top_frame(s);
  stack_question *q = &s->questions[f->question - 1];
  if (q->by_inferences || !computes_under(r, q->judgment, context_on_stack(r, q)->facts)) return MISSES;
  size_t before = r->work;
  tr_term output;
  tr_verdict found = r->views.computed(r->views.data, q->judgment, read_term(r->contexts, q->input), &r->work, &output);
  f->units += before - r->work;
  if (found == TR_NO_VERDICT) return MISSES;
  if (found == TR_BUDGET_EXHAUSTED) {
    note_limit(r);
    q->doubt = true;
    return r->cut ? STUCK : ENDS;
  }
  bool many;
  if (found != TR_ADMITTED || has_output(r, f->question, output, &many)) return ENDS;
  add_answer(r, q, (stack_answer){.question = f->question, .output = output}, (stack_proof){.by = COMPUTED});
  return ENDS;
}

static void end_question(answer_stack *s) {
  const stack_frame *f = &s->frames[--s->nframes];
  s->questions[f->question - 1].ended = true;
  s->nvalues = f->values;
  s->nfound = f->uses;
  s->nchoices = f->choices;
}

/* A question that nobody has asked comes on the stack. Its assumptions answer it when it is looked at first. */
static uint32_t begin_question(run *r, uint32_t judgment, tr_term input, const tc_context *context, uint32_t names,
                               bool by_inferences) {
  answer_stack *s = r->stack;
  stack_question q = {.judgment = judgment, .input = input, .context = context->number, .names = names,
                      .wants_first = r->views.first && r->views.first(r->views.data, judgment), .by_inferences = by_inferences};
  PUSH(s->questions, s->nquestions, s->question_cap, q);
  uint32_t id = (uint32_t)s->nquestions;
  if (s->nquestions >= BY_STACK ||
      !tc_triple_put(&r->known, judgment_key(judgment, by_inferences), input, context->number, id | BY_STACK)) tc_out_of_memory();
  stack_frame f = {.question = id, .values = s->nvalues, .uses = s->nfound, .choices = s->nchoices};
  f.candidates = tc_conclusions_for(rule_index(r)->conclusions, judgment, input, &f.ncandidates);
  PUSH(s->frames, s->nframes, s->frame_cap, f);
  return id;
}

/* A question that has ended in the queue. Zero for one that is open, or with an answer that waits for the sort of a
 * name. */
static uint32_t take_from_queue(run *r, uint32_t known) {
  answer_stack *s = r->stack;
  const request *q = &r->requests[known - 1];
  if (!q->ended) return 0;
  for (size_t i = 0; r->views.asks && i < q->nanswers; ++i)
    if (note_of(r, q->answers[i]).asks != r->views.asks_nothing) return 0;
  stack_question made = {.judgment = q->judgment, .input = q->input, .context = q->context->number, .names = q->names,
                         .request = known, .ended = true, .by_inferences = q->by_inferences,
                         .answered = q->answered, .partial = q->partial, .doubt = q->doubt};
  uint32_t id = (uint32_t)s->nquestions + 1;
  for (size_t i = 0; i < q->nanswers; ++i) {
    answer_note note = note_of(r, q->answers[i]);
    add_answer(r, &made, (stack_answer){.question = id, .output = note.output, .on_absence = note.on_absence},
               (stack_proof){.step = (uint32_t)q->answers[i]});
  }
  PUSH(s->questions, s->nquestions, s->question_cap, made);
  if (s->nquestions >= BY_STACK ||
      !tc_triple_put(&r->known, judgment_key(q->judgment, q->by_inferences), q->input, q->context->number, id | BY_STACK))
    tc_out_of_memory();
  return id;
}

/* Whether what a goal asks is formed, where the text of the inference does not show it. */
static bool goal_formed(run *r, const stack_frame *f, uint32_t judgment, tr_term input, const tc_context *context) {
  if (!r->views.asks || f->formed) return true;
  request q = {.judgment = judgment, .input = read_term(r->contexts, input), .context = context};
  record_names(r, &q);
  return question_formed(r, &q);
}

/* Whether something is expected of an answer that no computed one has, see `computes` in TcInputViews. The values of the
 * unknowns are those at this place, or else those of the frame in its world. An unknown without a value takes what comes. */
static bool expects_more(run *r, uint32_t judgment, tr_term expected, const TcClosedPlace *place, const frame *f) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  for (uint32_t i = 0; i < tr_term_arity(ctx, expected); ++i) {
    tr_term part = tr_term_arg(ctx, expected, i), value = part;
    if (!place) {
      value = open_term(r, f, part);
      if (!resolve_operand(r, f->world, &value)) return true;
    } else if (fill_at(r, place, part, &value) != TC_CLOSED_YES) value = part;
    tr_kind kind = tr_term_kind(ctx, value);
    if (kind != TR_LOCAL && kind != TR_VAR && !r->views.computes(r->views.data, judgment, value)) return true;
  }
  return false;
}

/* Ask the question of a premise. HOLDS if it has ended. */
static stack_outcome ask_on_stack(run *r, const tc_call_goal *g, uint32_t scheme) {
  answer_stack *s = r->stack;
  stack_frame *f = top_frame(s);
  const stack_question *from = &s->questions[f->question - 1];
  TcClosedPlace place = stack_place(r, f, f->values);
  tr_term input;
  if (fill_scheme(r, &place, scheme, &input) != TC_CLOSED_YES) return STUCK;
  TcNumberSet facts = context_on_stack(r, from)->facts;
  if (g->as.call.nscope) {
    if (!make_assumptions(r, &place, g->as.call.scope, g->as.call.nscope)) return STUCK;
    facts = changed_facts(r->contexts, facts, g->as.call.scope, g->as.call.nscope, s->made);
  }
  /* what is absent has to be absent with all that is assumed, which is more than what the judgment depends on */
  if (g->kind == TC_CALL_ABSENT && !goal_formed(r, f, g->as.call.judgment, input, context_of_facts(r->contexts, facts))) return STUCK;
  own_context own = own_question(r, g->as.call.judgment, &input, facts);
  if (own.count == UNORDERED_NAMES) return STUCK;
  f->reached = own.names;
  bool by_inferences = from->by_inferences ||
    (g->as.call.output && r->views.computes && r->views.computes(r->views.data, g->as.call.judgment, TR_NONE) &&
     expects_more(r, g->as.call.judgment, g->as.call.output, &place, NULL));
  uint32_t known = tc_triple_get(&r->known, judgment_key(g->as.call.judgment, by_inferences), input, own.context->number);
  if (known) {
    f->asked = known & BY_STACK ? known & ~BY_STACK : take_from_queue(r, known);
    if (!f->asked) return STUCK;
    if (s->questions[f->asked - 1].ended) return HOLDS;
    if (!s->questions[f->asked - 1].given_back) return STUCK;
  }
  if (!goal_formed(r, f, g->as.call.judgment, input, own.context)) return STUCK;
  f->asked = (uint32_t)s->nquestions + 1;
  begin_question(r, g->as.call.judgment, input, own.context, own.count, by_inferences);
  return WAITS;
}

/* The next answer or atom for a goal, whether it fits or not. An atom with unknowns needs a solver. */
static stack_outcome go_through(run *r, const tc_call_goal *g, stack_choice *c) {
  if (g->kind != TC_CALL_READ) {
    if (!(c->answer = c->next)) return MISSES;
    if (!pay_here(r)) return STUCK;
    const stack_answer *a = &r->stack->answers[c->answer - 1];
    c->next = a->next;
    c->value = renamed_closed(r->contexts, c->reached, a->output, true);
    return c->value ? HOLDS : STUCK;
  }
  uint32_t names, space;
  do {
    if (!(c->read = tr_next_match(r->snapshot, c->pattern, &c->search, &c->value))) return MISSES;
    if (!pay_here(r)) return STUCK;
  } while (!tr_occ_space(r->snapshot, c->read, &space) || space != g->as.read.space);
  return tr_term_closed_scope(tr_state_ctx(r->snapshot), c->value, &names) && !names ? HOLDS : STUCK;
}

/* Whether the present one agrees with these values. The unknowns behind the goal get theirs from it then. */
static stack_outcome fits(run *r, const stack_choice *c, size_t values) {
  TcClosedPlace place = stack_place(r, top_frame(r->stack), values);
  return outcome_of(tc_closed_match(r->closed, c->scheme, &place, c->value));
}

/* The next one that agrees with these values. */
static stack_outcome next_fitting(run *r, const tc_call_goal *g, stack_choice *c, size_t values) {
  stack_outcome found;
  while ((found = go_through(r, g, c)) == HOLDS && (found = fits(r, c, values)) == MISSES) {}
  return found;
}

static size_t copied_values(answer_stack *s, size_t from, uint32_t count) {
  size_t at = room_for_values(s, count);
  if (count) memcpy(s->values + at, s->values + from, count * sizeof *s->values);
  return at;
}

/* The goal holds with the present answer or atom. If another one fits as well the choice stays, with the values
 * before the goal. */
static stack_outcome hold_with(run *r, const tc_call_goal *g, stack_choice c, uint32_t locals) {
  answer_stack *s = r->stack;
  stack_use use = {.read = c.read};
  if (g->kind == TC_CALL_PREMISE) use = (stack_use){.cited = {c.answer, c.reached}};
  PUSH(s->found, s->nfound, s->found_cap, use);
  if (g->kind == TC_CALL_PREMISE && !c.next) {
    s->nvalues = c.values;
    return HOLDS;
  }
  size_t trial = copied_values(s, c.values, locals);
  stack_outcome other = next_fitting(r, g, &c, trial);
  s->nvalues = trial;
  if (other == HOLDS) PUSH(s->choices, s->nchoices, s->choice_cap, c);
  else s->nvalues = c.values;
  return other == STUCK ? STUCK : HOLDS;
}

static stack_outcome choose(run *r, const tc_call_goal *g, stack_choice c) {
  answer_stack *s = r->stack;
  const stack_frame *f = top_frame(s);
  uint32_t locals = r->rules[f->rule - 1].locals;
  size_t values = f->values;
  bool only = g->kind == TC_CALL_PREMISE && (!c.next || !s->answers[c.next - 1].next);
  c.goal = f->goal;
  c.uses = s->nfound;
  c.values = only ? s->nvalues : copied_values(s, values, locals);
  stack_outcome found = next_fitting(r, g, &c, values);
  if (found == HOLDS) return hold_with(r, g, c, locals);
  s->nvalues = c.values;
  return found;
}

/* The inference goes on from its last choice. MISSES if it has none: then the next inference has its turn. */
static stack_outcome other_way(run *r) {
  answer_stack *s = r->stack;
  stack_frame *f = top_frame(s);
  if (s->nchoices == f->choices) {
    f->rule = 0;
    return MISSES;
  }
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  stack_choice c = s->choices[--s->nchoices];
  s->nvalues = c.values + rule->locals;
  s->nfound = c.uses;
  if (rule->locals) memcpy(s->values + f->values, s->values + c.values, rule->locals * sizeof *s->values);
  f->goal = c.goal + 1;
  size_t values = f->values;
  stack_outcome found = fits(r, &c, values);
  return found == HOLDS ? hold_with(r, &rule->goals[c.goal], c, rule->locals) : STUCK;
}

/* Whether an answer is one that a premise asks to be absent. */
static stack_outcome refuted_by(run *r, const tc_call_goal *g, stack_choice c) {
  answer_stack *s = r->stack;
  const stack_frame *f = top_frame(s);
  size_t before = s->nvalues, own = f->values;
  uint32_t locals = r->rules[f->rule - 1].locals;
  stack_outcome found = MISSES;
  while (found == MISSES && (found = go_through(r, g, &c)) == HOLDS) {
    if (g->as.call.output == TR_NONE) break;
    s->nvalues = before;
    found = fits(r, &c, copied_values(s, own, locals));
  }
  s->nvalues = before;
  /* go_through ends with a miss as well */
  return found;
}

/* The arguments of a pattern that are known, with the unknowns in the other places. */
static tr_term known_pattern_of(run *r, const TcClosedPlace *place, tr_term pattern) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  uint32_t arity = tr_term_arity(ctx, pattern);
  tr_term few[16], *part = few;
  if (tr_term_kind(ctx, pattern) != TR_APP || !arity) return pattern;
  if (arity > sizeof few / sizeof *few) part = resize(NULL, arity, sizeof *part);
  for (uint32_t i = 0; i < arity; ++i) {
    tr_term argument = tr_term_arg(ctx, pattern, i), value;
    part[i] = fill_at(r, place, argument, &value) == TC_CLOSED_YES ? value : argument;
  }
  tr_term known = tr_app(ctx, tr_term_symbol(ctx, pattern), part);
  if (part != few) free(part);
  return known;
}

static stack_outcome take_goal(run *r, const tc_call_goal *g) {
  answer_stack *s = r->stack;
  stack_frame *f = top_frame(s);
  stack_question *q = &s->questions[f->question - 1];
  stack_schemes schemes = goal_schemes(r, f->rule - 1, f->goal);
  if (!f->asked && !pay_here(r)) return STUCK;
  switch (g->kind) {
  case TC_CALL_ABSENT:
    if (!f->asked && !descends(r, q->judgment, g->as.call.judgment)) {
      q->doubt = true;
      return r->cut ? STUCK : MISSES;
    }
    /* fall through */
  case TC_CALL_PREMISE: {
    if (!f->asked) {
      stack_outcome answered = ask_on_stack(r, g, schemes.input);
      if (answered != HOLDS) return answered;
      q = &s->questions[f->question - 1]; /* they can have moved */
    }
    const stack_question *asked = &s->questions[f->asked - 1];
    stack_choice c = {.scheme = schemes.output, .next = asked->first, .reached = f->reached};
    bool sure = !(asked->answered ? asked->partial : asked->doubt);
    f->asked = 0;
    if (g->kind == TC_CALL_PREMISE) {
      q->doubt |= !sure; /* another answer could have led elsewhere, or one is missing */
      return choose(r, g, c);
    }
    stack_outcome refuted = refuted_by(r, g, c);
    if (refuted != MISSES) return refuted == HOLDS ? MISSES : STUCK;
    if (!asked->partial && !asked->doubt) return HOLDS;
    q->doubt = true;
    return MISSES;
  }
  case TC_CALL_EMPTY: return lacks_families(r->contexts, context_on_stack(r, q), g) ? HOLDS : MISSES;
  default: break;
  }
  TcClosedPlace place = stack_place(r, f, f->values);
  if (g->kind == TC_CALL_READ) {
    tr_term pattern = known_pattern_of(r, &place, g->as.read.pattern);
    return pattern ? choose(r, g, (stack_choice){.scheme = schemes.output, .pattern = pattern}) : STUCK;
  }
  tr_term left, right;
  TcClosedAnswer left_known = fill_scheme(r, &place, schemes.input, &left), right_known = fill_scheme(r, &place, schemes.output, &right);
  if (g->kind == TC_CALL_EQUATION) {
    /* a side with unknowns takes them from the other one */
    if (left_known != TC_CLOSED_YES)
      return right_known == TC_CLOSED_YES ? outcome_of(tc_closed_match(r->closed, schemes.input, &place, right)) : STUCK;
    if (right_known != TC_CLOSED_YES) return outcome_of(tc_closed_match(r->closed, schemes.output, &place, left));
    return outcome_of(tc_closed_same(r->closed, left, right));
  }
  if (left_known != TC_CLOSED_YES || right_known != TC_CLOSED_YES) return STUCK;
  if (left == right) return MISSES;
  if (!(left = read_term(r->contexts, left)) || !(right = read_term(r->contexts, right))) return STUCK;
  tr_verdict stable = r->views.apart ? r->views.apart(r->views.data, left, right, &r->work) : TR_ADMITTED;
  if (stable == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (r->cut) return STUCK;
  q->doubt |= stable == TR_NO_VERDICT;
  return stable == TR_ADMITTED ? HOLDS : MISSES;
}

/* Questions on the stack are formed, so the text of an inference decides whether its step has to be looked at. */
static bool text_keeps_sorts(const run *r, size_t rule) {
  return !r->views.asks || (r->views.keeps_sorts && r->views.keeps_sorts(r->views.data, rule));
}

/* An inference with an allowance, which only one has that others stand behind where the first answer is enough, is used
 * up in the queue (tcalc_turns.inc): what it has begun goes on there later. Mostly it is decided long before. So it has a
 * try here, with a small part of the units. If that is not enough the queue begins with it as if there had been none.
 * What has been answered in the try is known then, so the allowance reaches further there, by this part at most. */
static size_t try_limit(const run *r, const stack_question *q) {
  enum { TRIED_PART = 8 };
  const answer_stack *s = r->stack;
  const stack_frame *f = &s->frames[s->nframes - 1];
  size_t outer = s->nframes > 1 ? f[-1].limit : 0;
  size_t units = q->wants_first && f->next < f->ncandidates && r->views.allowance ? r->views.allowance(r->views.data, f->rule - 1) : 0;
  if (!units) return outer;
  units = units / TRIED_PART;
  return units >= r->work ? outer : r->work - units > outer ? r->work - units : outer;
}

/* The try is over. The questions above the outermost inference that had one are given back. */
static void end_try(answer_stack *s) {
  size_t kept = 0;
  while (!s->frames[kept++].limit) {}
  for (size_t i = kept; i < s->nframes; ++i) {
    s->questions[s->frames[i].question - 1].given_back = true;
    s->lost += s->frames[i].units;
  }
  s->nframes = kept;
}

/* The next inference has its turn. ENDS if there is none, or if an assumption answers. */
static stack_outcome enter_on_stack(run *r) {
  answer_stack *s = r->stack;
  stack_frame *f = top_frame(s);
  const stack_question *q = &s->questions[f->question - 1];
  if (!f->begun) {
    f->begun = true;
    stack_outcome assumed = context_on_stack(r, q)->count ? take_assumptions(r, q) : MISSES;
    if (assumed != MISSES) return assumed;
    stack_outcome computed = compute_on_stack(r);
    if (computed != MISSES) return computed;
  }
  f->goal = 0;
  s->nfound = f->uses;
  stack_outcome agrees = next_agreeing(r, f, f->values);
  if (agrees != HOLDS) return agrees == MISSES ? ENDS : STUCK;
  if (!pay_here(r)) return STUCK;
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  if ((rule->check_parameters && !r->views.asks) || rule->fresh > UINT32_MAX - q->names) return STUCK;
  f->limit = try_limit(r, q);
  f->formed = text_keeps_sorts(r, f->rule - 1);
  return HOLDS;
}

/* The step to an answer, where the text of the inference does not show that it keeps the sorts. What it assumes for
 * its premises and what it asks to be absent is stated here for the first time. */
static stack_outcome check_on_stack(run *r, tr_term output) {
  answer_stack *s = r->stack;
  const stack_frame *f = top_frame(s);
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  request q = as_request(r, &s->questions[f->question - 1]);
  TcClosedPlace place = stack_place(r, f, f->values);
  tc_assumption *stated = NULL;
  size_t count = 0, cap = 0;
  bool known = true;
  for (size_t i = 0; known && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    if (g->kind != TC_CALL_PREMISE && g->kind != TC_CALL_ABSENT) continue;
    known = make_assumptions(r, &place, g->as.call.scope, g->as.call.nscope);
    if (known && g->kind == TC_CALL_ABSENT) {
      const tc_context *context = absence_context(r, q.context, g);
      for (size_t k = 0; k < context->count; ++k)
        if (!tc_numbers_has(r->contexts->numbers, q.context->facts, fact_number(r->contexts, &context->entries[k])))
          PUSH(stated, count, cap, context->entries[k]);
      tc_assumption question = {.judgment = g->as.call.judgment};
      known = fill_at(r, &place, g->as.call.input, &question.input) == TC_CLOSED_YES;
      PUSH(stated, count, cap, question);
    } else for (size_t k = 0; known && k < s->nmade; ++k) PUSH(stated, count, cap, s->made[k]);
  }
  tc_call_evidence step = {.rule = f->rule - 1, .judgment = q.judgment, .input = q.input,
                           .output = read_term(r->contexts, output)};
  rule_values values = {.items = place.values, .count = rule->check_parameters ? rule->parameters : 0};
  for (uint32_t i = 0; known && i < values.count; ++i)
    known = !place.values[i] || (place.values[i] = read_term(r->contexts, place.values[i])) != TR_NONE;
  size_t work = r->work;
  uint32_t asks = 0;
  tr_verdict status = known && q.input && step.output ? check_step(r, &q, &step, NULL, &values, stated, count, &work, &asks) : TR_NO_VERDICT;
  free(stated);
  if (work > r->work || status == TR_BUDGET_EXHAUSTED) {
    r->work = 0;
    r->cut = true;
    return STUCK;
  }
  r->work = work;
  if (status == TR_REFUSED) return MISSES;
  return status == TR_ADMITTED && asks == r->views.asks_nothing ? HOLDS : STUCK;
}

static stack_outcome conclude(run *r) {
  answer_stack *s = r->stack;
  const stack_frame *f = top_frame(s);
  const tc_call_rule *rule = &r->rules[f->rule - 1];
  TcClosedPlace place = stack_place(r, f, f->values);
  tr_term output;
  if (fill_scheme(r, &place, own_schemes(r, f->rule - 1).output, &output) != TC_CLOSED_YES) return STUCK;
  /* a name that the inference has opened has no meaning outside */
  if (rule->fresh && !tc_names_before(r->contexts->names, output, s->questions[f->question - 1].names)) return MISSES;
  for (uint32_t i = 0; rule->check_parameters && i < rule->parameters; ++i) if (!place.values[i]) return STUCK;
  if (!f->formed || !text_keeps_sorts(r, f->rule - 1)) {
    stack_outcome formed = check_on_stack(r, output);
    if (formed != HOLDS) return formed;
  }
  return keep_answer(r, output, f->rule, s->nchoices > f->choices);
}

/* Whether something else could have a turn now: an item in the queue, or another inference or choice for a question on
 * the stack that keeps all its answers. */
static bool others_wait(run *r) {
  answer_stack *s = r->stack;
  for (const run *outer = r; outer; outer = outer->parent) if (outer->sliced) return true;
  if (r->now < r->npending || r->next_proposal < r->nproposals || waits_beside(r)) return true;
  for (size_t i = 0; i < s->nframes; ++i) {
    const stack_frame *f = &s->frames[i];
    size_t choices = i + 1 < s->nframes ? f[1].choices : s->nchoices;
    if (!s->questions[f->question - 1].wants_first && (choices > f->choices || another_agrees(r, f) != MISSES)) return true;
  }
  return false;
}

/* Whether the stack can go on. What does not end must not keep others from their turn. So as long as others wait, the
 * units that go to questions which the stack then leaves are not more than what all else has used, but for a small
 * share at the beginning. Finding this out goes through the stack, and it is done again when its units have doubled.
 * A limit of an inference in the queue is not passed. */
static bool within_share(run *r) {
  enum { SMALL_SHARE = 1024 };
  answer_stack *s = r->stack;
  if (r->nlimits && r->work <= r->limits[0].at) return false;
  size_t own = s->begun - r->work, others = SMALL_SHARE + (s->units - s->begun - s->lost);
  size_t share = others > s->lost ? others - s->lost : 0, until = share;
  if (own >= share) {
    if (others_wait(r)) return false;
    until = 2 * own + 1;
  }
  s->look = s->begun > until ? s->begun - until : 0;
  if (r->nlimits && s->look < r->limits[0].at) s->look = r->limits[0].at;
  return true;
}

/* Answer the questions on the stack. False if the stack does not decide them, or if the run is over. */
static bool clear_stack(run *r) {
  answer_stack *s = r->stack;
  while (s->nframes) {
    stack_frame *f = top_frame(s);
    if (f->rule && f->limit && r->work <= f->limit) {
      end_try(s);
      return false;
    }
    if (regroups(r) || (r->work <= s->look && !within_share(r))) return false;
    stack_outcome now;
    if (!f->rule) now = enter_on_stack(r);
    else if (f->goal == r->rules[f->rule - 1].ngoals) now = conclude(r);
    else if ((now = take_goal(r, &r->rules[f->rule - 1].goals[f->goal])) == HOLDS) ++top_frame(s)->goal;
    if (now == MISSES) now = other_way(r);
    if (now == ENDS) end_question(s);
    if (now == STUCK) return false;
  }
  return true;
}

/* All that has ended is known from now on. What the questions on the stack have done themselves will be done again. */
static void leave_questions(run *r) {
  answer_stack *s = r->stack;
  for (size_t i = 0; i < s->nframes; ++i) s->lost += s->frames[i].units;
  s->nframes = s->nvalues = s->nfound = s->nchoices = 0;
}

/* Whether the stack compares terms as this run does, and keeps all that the run wants to know. A run that supplies
 * values does it for an unknown that nothing has given a value: there the stack is stuck. */
static bool stack_serves(const run *r) {
  return r->closed && r->own_names && !r->views.step_by_step && !r->limit &&
         !r->authority && !r->reader && !r->candidates.derivations && !r->candidates.formation.formed && !regroups(r) &&
         !r->views.written && !r->cut;
}

/* Answer a question of the queue that nobody has asked. Zero if it stays with the queue. */
static uint32_t answer_on_stack(run *r, request *q) {
  if (!stack_serves(r)) return 0;
  record_names(r, q);
  if (tc_numbers_gap(r->contexts->numbers, q->visible, 0) < q->names || (r->views.asks && !question_formed(r, q))) return 0;
  answer_stack *s = r->stack;
  if (!s) {
    r->stack = s = resize(NULL, 1, sizeof *s);
    *s = (answer_stack){.units = r->work};
  }
  if (s->lost > s->units - r->work - s->lost + 1024) return 0;
  bool undecided = r->undecided;
  s->begun = s->look = r->work;
  uint32_t id = begin_question(r, q->judgment, q->input, q->context, q->names, q->by_inferences);
  s->questions[id - 1].wants_first |= q->first;
  bool answered = clear_stack(r);
  if (!answered) leave_questions(r);
  r->undecided = undecided;
  return answered ? id : 0;
}

/* The end of the process where a step cannot be written as it was found. Nothing that it was found from has changed
 * since. So the table has no memory for its terms, or this is a fault of this program and says nothing about the
 * question. */
static _Noreturn void lost_step(run *r) {
  if (lacks_terms(r)) tc_out_of_memory();
  tc_internal_fault("an inference that has answered does not lead to its answer again");
}

/* The values that the inference of an answer had, found again from its question and from what it cites and reads. */
static void find_values_again(run *r, uint32_t answer, const TcClosedPlace *place) {
  answer_stack *s = r->stack;
  const stack_proof *p = &s->proofs[answer - 1];
  const tc_call_rule *rule = &r->rules[p->by - 1];
  const stack_use *use = s->uses + p->uses;
  uint32_t scheme = own_schemes(r, p->by - 1).input;
  bool same = tc_closed_match(r->closed, scheme, place, s->questions[s->answers[answer - 1].question - 1].input) == TC_CLOSED_YES;
  for (size_t i = 0; same && i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    tr_term value = TR_NONE;
    if (g->kind == TC_CALL_EQUATION) {
      same = equal_at(r, place, g->as.equation) == TC_CLOSED_YES;
      continue;
    }
    if (g->kind == TC_CALL_PREMISE)
      value = renamed_closed(r->contexts, use->cited.names, s->answers[use->cited.answer - 1].output, true);
    else if (g->kind != TC_CALL_READ) continue;
    else if (!tr_present(r->snapshot, use->read, &value)) value = TR_NONE;
    same = value && tc_closed_match(r->closed, goal_schemes(r, p->by - 1, i).output, place, value) == TC_CLOSED_YES;
    ++use;
  }
  if (!same) lost_step(r);
}

/* What the inference assumed for its premises, what it found to be absent, and the values of a line that it cites. */
static void write_goals(run *r, uint32_t answer, tc_call_evidence *step) {
  answer_stack *s = r->stack;
  uint32_t question = s->answers[answer - 1].question, by = s->proofs[answer - 1].by;
  const tc_call_rule *rule = &r->rules[by - 1];
  const stack_question *q = &s->questions[question - 1];
  bool line = by + r->views.lines > r->nrules && rule->check_parameters && rule->parameters, any = line;
  for (size_t i = 0; i < rule->ngoals; ++i)
    any |= rule->goals[i].kind == TC_CALL_ABSENT || (rule->goals[i].kind == TC_CALL_PREMISE && rule->goals[i].as.call.nscope);
  if (!any) return;
  size_t values = room_for_values(s, rule->locals), use_cap = 0, absence_cap = 0, parent = 0;
  for (uint32_t i = 0; i < rule->locals; ++i) s->values[values + i] = TR_NONE;
  stack_frame f = {.question = question, .rule = by};
  TcClosedPlace place = stack_place(r, &f, values);
  find_values_again(r, answer, &place);
  for (size_t i = 0; i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    if (g->kind != TC_CALL_PREMISE && g->kind != TC_CALL_ABSENT) continue;
    if (!make_assumptions(r, &place, g->as.call.scope, g->as.call.nscope)) lost_step(r);
    tc_assumption *kept = NULL;
    size_t count = s->nmade;
    const tc_assumption *from = s->made;
    tc_call_absence absent = {.goal = i, .judgment = g->as.call.judgment};
    if (g->kind == TC_CALL_ABSENT) {
      if (fill_at(r, &place, g->as.call.input, &absent.input) != TC_CLOSED_YES) lost_step(r);
      const tc_context *context = absence_context(r, context_on_stack(r, q), g);
      from = context->entries;
      count = context->count;
    }
    if (count) {
      kept = resize(NULL, count, sizeof *kept);
      memcpy(kept, from, count * sizeof *kept);
      PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, kept);
    }
    if (g->kind == TC_CALL_ABSENT) {
      absent.context = kept;
      absent.ncontext = count;
      PUSH(step->absences, step->nabsences, absence_cap, absent);
      continue;
    }
    if (count) PUSH(step->scope_uses, step->nscope_uses, use_cap, ((tc_call_scope_use){.parent = parent, .declarations = kept, .ndecls = count}));
    ++parent;
  }
  if (line) {
    step->nbindings = rule->parameters;
    step->bindings = resize(NULL, rule->parameters, sizeof *step->bindings);
    for (uint32_t i = 0; i < rule->parameters; ++i)
      step->bindings[i] = (tc_call_binding){i, read_term(r->contexts, s->values[values + i])};
  }
  s->nvalues = values;
}

/* The answer becomes a step of the evidence. What it cites is there. */
static void write_step(run *r, uint32_t answer) {
  answer_stack *s = r->stack;
  const stack_answer *a = &s->answers[answer - 1];
  const stack_proof *p = &s->proofs[answer - 1];
  const stack_question *q = &s->questions[a->question - 1];
  const tc_context *context = context_on_stack(r, q);
  tc_call_evidence step = {.input = read_term(r->contexts, q->input), .output = read_term(r->contexts, a->output), .judgment = q->judgment,
                           .context = context->entries, .ncontext = context->count};
  TcNumberSet *names = NULL;
  if (p->by == COMPUTED) {
    step.rule = TC_CALL_COMPUTED;
  } else if (p->by & ASSUMED) {
    size_t place = (p->by & ~ASSUMED) - 1;
    step.assumed = true;
    step.rule = TC_CALL_ASSUMED;
    step.family = context->entries[place].family;
    step.assumption = place + 1;
  } else {
    const tc_call_rule *rule = &r->rules[p->by - 1];
    const stack_use *use = s->uses + p->uses;
    step.rule = p->by - 1;
    step.first_name = q->names;
    step.nfresh = rule->fresh;
    step.parents = resize(NULL, rule->ngoals + 1, sizeof *step.parents);
    for (size_t i = 0; i < rule->ngoals; ++i) {
      if (rule->goals[i].kind == TC_CALL_PREMISE) {
        if (use->cited.names && !names) {
          names = resize(NULL, rule->ngoals + 1, sizeof *names);
          memset(names, 0, (rule->ngoals + 1) * sizeof *names);
        }
        if (names) names[step.nparents] = use->cited.names;
        step.parents[step.nparents++] = s->proofs[use++->cited.answer - 1].step;
      } else if (rule->goals[i].kind == TC_CALL_READ) {
        if (!step.reads) step.reads = resize(NULL, rule->ngoals + 1, sizeof *step.reads);
        step.reads[step.nreads++] = use++->read;
      }
    }
    write_goals(r, answer, &step);
  }
  s->proofs[answer - 1].step = (uint32_t)add_note(r, note_of(r, BY_STACK | (size_t)answer));
  add_step(r, step, context, names);
}

/* The number of an answer in the evidence. All that it rests on is written before it. */
static size_t step_of(run *r, uint32_t answer) {
  answer_stack *s = r->stack;
  s->ntodo = 0;
  PUSH(s->todo, s->ntodo, s->todo_cap, answer);
  while (s->ntodo) {
    size_t before = s->ntodo;
    uint32_t id = s->todo[before - 1];
    stack_proof p = s->proofs[id - 1];
    if (!p.step && !(p.by & ASSUMED)) {
      const tc_call_rule *rule = &r->rules[p.by - 1];
      const stack_use *use = s->uses + p.uses;
      for (size_t i = 0; i < rule->ngoals; ++i)
        use += rule->goals[i].kind == TC_CALL_PREMISE || rule->goals[i].kind == TC_CALL_READ;
      /* what the first premise cites is written first */
      for (size_t i = rule->ngoals; i-- > 0;) {
        if (rule->goals[i].kind != TC_CALL_PREMISE && rule->goals[i].kind != TC_CALL_READ) continue;
        --use;
        if (rule->goals[i].kind == TC_CALL_PREMISE && !s->proofs[use->cited.answer - 1].step)
          PUSH(s->todo, s->ntodo, s->todo_cap, use->cited.answer);
      }
    }
    if (s->ntodo > before) continue;
    --s->ntodo;
    if (!p.step) write_step(r, id);
  }
  return s->proofs[answer - 1].step;
}

/* The number under which the queue has an answer of the stack: that of its step, or its own where no steps are kept.
 * From now on a solver can look at it. */
static size_t number_in_queue(run *r, uint32_t answer) {
  stack_answer *a = &r->stack->answers[answer - 1];
  a->output = read_term(r->contexts, a->output);
  return r->keeps_steps ? step_of(r, answer) : BY_STACK | (size_t)answer;
}

static answer_note note_of(const run *r, size_t answer) {
  if (!(answer & BY_STACK)) return r->answers[answer - 1];
  const stack_answer *a = &r->stack->answers[(answer & ~(size_t)BY_STACK) - 1];
  return (answer_note){a->output, r->views.asks_nothing, r->stack->questions[a->question - 1].context, a->on_absence};
}

/* The number of a question on the stack if it has ended there, before or now. Else `known` gets its number in the
 * queue, or zero if it has none. */
static uint32_t ended_on_stack(run *r, request *q, uint32_t *known) {
  *known = tc_triple_get(&r->known, judgment_key(q->judgment, q->by_inferences), q->input, q->context->number);
  if (!*known) return answer_on_stack(r, q);
  if (!(*known & BY_STACK)) return 0;
  uint32_t id = *known & ~BY_STACK;
  *known = 0;
  if (r->stack->questions[id - 1].given_back) return answer_on_stack(r, q);
  return r->stack->questions[id - 1].ended ? id : 0;
}

/* The frame waits for the answers of a question that has ended on the stack. False if it has none. */
static bool await_ended(run *r, frame *f, uint32_t id) {
  const stack_question *q = &r->stack->questions[id - 1];
  if (!q->answered && q->doubt) r->undecided = true;
  if (!q->first) return false;
  f->asked = id;
  f->all_there = true;
  link_own(r, f);
  for (uint32_t a = q->first; a; a = r->stack->answers[a - 1].next) enqueue(r, f, number_in_queue(r, a));
  return true;
}

/* Whether the question of a waiting frame can have other answers than it gives, see `partial`. */
static bool others_possible(const run *r, const frame *f) {
  return f->all_there ? r->stack->questions[f->asked - 1].partial : r->requests[f->asked].partial;
}

/* The place in the queue of a question that the stack has answered. */
static size_t bring_to_queue(run *r, uint32_t id) {
  answer_stack *s = r->stack;
  const stack_question q = s->questions[id - 1];
  if (q.request) return q.request - 1;
  request made = as_request(r, &q);
  made.open = made.ended = true;
  made.answered = q.answered;
  made.partial = q.partial;
  made.doubt = q.doubt;
  made.first = q.wants_first;
  made.sorts = r->views.asks ? FORMED : NOT_LOOKED_AT;
  for (uint32_t a = q.first; a; a = s->answers[a - 1].next)
    PUSH(made.answers, made.nanswers, made.answer_cap, number_in_queue(r, a));
  PUSH(r->requests, r->nrequests, r->request_cap, made);
  if (r->nrequests >= BY_STACK) tc_out_of_memory();
  s->questions[id - 1].request = (uint32_t)r->nrequests;
  return r->nrequests - 1;
}

static void free_stack(answer_stack *s) {
  if (!s) return;
  free(s->questions);
  free(s->answers);
  free(s->proofs);
  free(s->uses);
  free(s->frames);
  free(s->values);
  free(s->found);
  free(s->choices);
  free(s->made);
  free(s->todo);
  free(s);
}
