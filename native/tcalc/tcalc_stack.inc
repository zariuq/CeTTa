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
 * questions to the queue when it meets a question that is open there, when an
 * inference needs more than matching, when the try of one that has an allowance
 * is over (try_limit), and when it has used up its share (within_share). The
 * queue begins with the outermost one of them, and what has ended is known. Each
 * question is left to the queue once at most, and the queue then does no less for
 * it than the stack had done. Beside that the stack tries some questions of the
 * queue once more (try_in_order).
 *
 * An inference can also ask a question that is open further down on the stack and
 * has no answer so far. It gets none now: an answer that is derived by way of
 * itself has a shorter derivation, too, which another inference gives. So the next
 * inference has its turn. If none gives an answer, its question leans on the open
 * one and has not ended yet, nor have those that ask it and find no answer either.
 * All of them end together with the open one, when no inference gives that one an
 * answer. If it gets one, those that have leaned on it are given back, and whoever
 * asks them again gets their answers from this one. So no refusal rests on a
 * question that is open.
 *
 * What has ended is answered as the inferences say, with nothing too much and
 * nothing missing. An answer is kept when an inference gives it from kept
 * answers, so it is derived. A question ends without `partial` and `doubt` when
 * each inference that agrees with it has been tried with all answers of the
 * questions that it asks, and these have ended in the same way, before it or
 * together with it. So the questions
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
/* To make so many bytes of terms is about as much work as one unit. */
#define BYTES_OF_UNIT 16

typedef struct {
  uint32_t judgment;
  tr_term input;
  uint32_t context;               /* the number of its assumptions */
  uint32_t names;                 /* it has the names below this one, and its inferences open the next ones */
  uint32_t first;                 /* its answers, counted from one, or zero */
  union {
    uint32_t last;                /* of them */
    uint32_t place;               /* without answers: where it is on the stack while it is open there, or in `leaning` */
  };
  uint32_t request;               /* the same question in the queue, counted from one, once it is there */
  bool ended;                     /* if not, it is on the stack or left to the queue */
  bool given_back;                /* or this: it is as if nobody had asked it (end_try, keep_sample) */
  bool wants_first;
  bool leaning : 1;               /* neither: it leans on one that is open on the stack */
  bool by_inferences : 1, answered : 1, partial : 1, doubt : 1; /* as in a request */
  bool passing : 1;               /* its answers are not kept: it rests on one of the queue, or on a first answer that
                                   * depends on which question was open */
  bool bf_fail : 1;               /* cannot record an exact context dependency */
  uint32_t units;                 /* it took so many, without those of other questions */
  uint32_t work;                  /* with its terms (BYTES_OF_UNIT), or it stands for so much work of others (keep_sample) */
  TcNumberSet used_plain;         /* exact plain facts used while solving this question */
  uint32_t mask;                  /* one-based index of its negative dependencies, zero if empty */
} stack_question;

/* What an inference cites or reads at a goal: an answer with the names under which it is cited, or an atom. The number of
 * the answer is only right as long as nothing is dropped, so what is asked later stands beside it. */
typedef union {
  struct { uint32_t answer : 31, on_absence : 1; TcNumberSet names; } cited;
  tr_occ read;
} stack_use;

typedef struct {
  uint32_t question : 31;  /* stack question numbers are strictly below BY_STACK */
  uint32_t has_used : 1;   /* used_plain is an exact positive dependency of this answer */
  tr_term output;
  uint32_t next : 31;      /* the next answer of the question, or zero */
  uint32_t on_absence : 1; /* as in its note */
  TcNumberSet used_plain;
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
  size_t leans_on;              /* the lowest frame whose question it needs, or NO_FRAME */
  size_t groups;                /* so many groups of `leaning` are older */
  bool begun;                   /* its assumptions have answered it */
  bool needed;                  /* an inference further up has asked its question, and got no answer */
  bool formed;                  /* the text of the inference shows that it keeps the sorts */
  TcNumberSet cur_used_plain;   /* plain facts cited by premises of the current rule attempt */
  bool cur_used_ok;
} stack_frame;

#define NO_FRAME SIZE_MAX

/* Questions that lean end together. */
typedef struct {
  size_t first;        /* its questions are those in `leaning` from here up to the next group */
  size_t on;           /* the lowest frame whose question they need */
  bool doubt, passing; /* one of them has this mark */
} stack_group;

/* A goal that can hold in another way: with the next answer, or with the next atom. */
typedef struct {
  uint32_t goal, scheme;       /* the scheme of what it expects */
  uint32_t answer, next;       /* the present answer and the one behind it, or zero */
  TcNumberSet reached;
  tr_term pattern, value;      /* what is looked for in the store, and the present answer or atom */
  tr_matches search;
  tr_occ read;
  size_t values, uses;         /* the values before the goal, and how many uses there were */
  TcNumberSet cur_used_plain;
  bool cur_used_ok;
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

/* What there was when the call began, or for the units: when it dropped something last. */
typedef struct {
  TcTermsMark terms;
  size_t questions, answers, contexts;
  size_t size;  /* in bytes */
  size_t spent; /* units */
} call_start;

/* Only questions that consult plain assumptions need a mask. Each such
 * question owns its slot until it leaves the stack or loses eligibility
 * for exact reuse. Kept answers copy the bits before the slot can move. */
typedef union {
  BFrameMask bits;
  uint32_t next;
} stack_mask_slot;

typedef struct answer_stack {
  stack_question *questions;
  size_t nquestions, question_cap;
  stack_mask_slot *masks;
  size_t nmasks, mask_cap, live_masks;
  uint32_t free_mask;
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
  uint32_t *leaning; /* the questions that lean, in the order in which they had their last inference */
  size_t nleaning, leaning_cap;
  stack_group *groups;
  size_t ngroups, group_cap;
  /* Units: as many were left when the stack was made and when it began last, both with those that came back since
   * (give_back). It has used `lost` for questions that it has left. When it has used `look` units since it began it finds
   * out whether it can go on. */
  size_t units, begun, lost, look;
  size_t until; /* a try in the plain order (try_in_order) is over with so many units left, or zero: this is none */
  size_t size;   /* the bytes of the table when a question ended last */
  call_start call;
  size_t full;   /* with so many bytes the call drops terms while it is open */
  uint64_t kept; /* see kept_for */
} answer_stack;

/* Only the owning row contains the key. Its number distinguishes
 * a suspended request from a stack question even as both arrays grow. */
static CettaMamRowKey question_row_key(const void *store, uint32_t number) {
  const run *r = store;
  if (number & BY_STACK) {
    const stack_question *q = &r->stack->questions[(number & ~BY_STACK) - 1];
    return (CettaMamRowKey){judgment_key(q->judgment, q->by_inferences), q->input, q->context};
  }
  const request *q = &r->requests[number - 1];
  return (CettaMamRowKey){judgment_key(q->judgment, q->by_inferences), q->goal ? q->goal : q->input, q->context->number};
}

static inline uint32_t question_number(const run *r, uint32_t judgment, tr_term input, uint32_t context) {
  return cetta_mam_row_get(&r->known, (CettaMamRowView){r, question_row_key},
                           (CettaMamRowKey){judgment, input, context});
}

static void index_question(run *r, uint32_t id) {
  if (!cetta_mam_row_put(&r->known, (CettaMamRowView){r, question_row_key},
                         question_row_key(r, id), id, tc_memory_refused)) tc_out_of_memory();
}

static uint32_t next_question_number(const answer_stack *s) {
  if (s->nquestions >= BY_STACK - 1) tc_out_of_memory();
  return (uint32_t)s->nquestions + 1;
}

static BFrameMask *question_mask(answer_stack *s, stack_question *q) {
  if (q->mask) return &s->masks[q->mask - 1].bits;
  if (s->free_mask) {
    q->mask = s->free_mask;
    s->free_mask = s->masks[q->mask - 1].next;
    s->masks[q->mask - 1].bits = (BFrameMask){0};
  } else {
    /* At most one slot per question. */
    PUSH(s->masks, s->nmasks, s->mask_cap, (stack_mask_slot){0});
    q->mask = (uint32_t)s->nmasks;
  }
  ++s->live_masks;
  return &s->masks[q->mask - 1].bits;
}

static void release_question_mask(answer_stack *s, stack_question *q) {
  if (!q->mask) return;
  s->masks[q->mask - 1].next = s->free_mask;
  s->free_mask = q->mask;
  q->mask = 0;
  --s->live_masks;
}

static void lose_exact_context(answer_stack *s, stack_question *q) {
  release_question_mask(s, q);
  q->bf_fail = true;
}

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

/* So many units the run has used since it has a stack. This never gets less. */
static size_t units_spent(const run *r) { return r->stack->units - r->work; }

/* Whether more than half of them, but for a few, were for questions that were left or given back. A try in the plain
 * order has a limit of its own. */
static bool wasteful(const run *r) {
  return !r->stack->until && r->stack->lost > units_spent(r) - r->stack->lost + 1024;
}

/* What has been spent since so many were left is of the question on top. */
static void count_units(run *r, size_t left) { top_frame(r->stack)->units += left - r->work; }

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
    case TC_CALL_CUTOFF:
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
    else if (g->kind != TC_CALL_EMPTY && g->kind != TC_CALL_CUTOFF)
      own = (stack_schemes){scheme_of(r, g->as.equation.left), scheme_of(r, g->as.equation.right)};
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
  return scoped_context(r->contexts, own, g->as.call.scope, g->as.call.nscope, r->stack->made);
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
    if (ends_at_once(r, context, rule, q->input)) {
      uint32_t aj = rule->goals[0].as.call.judgment;
      if (!q->bf_fail && bfm_may_have_plain(r, aj)) {
        stack_question *qm = &s->questions[f->question - 1];
        if (rule->goals[0].as.call.input == rule->input) bfm_add_pair(question_mask(s, qm), aj, q->input);
        else bfm_add_whole(question_mask(s, qm), aj);
      }
      continue;
    }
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
  if (q->first) s->answers[q->last - 1].next = number & (BY_STACK - 1);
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
    if (g->kind == TC_CALL_PREMISE && use->cited.on_absence) return true;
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
  TcNumberSet ans_uplain = 0;
  bool ans_uok = false;
  if (by & ASSUMED) {
    const tc_context *ctx = context_on_stack(r, q);
    uint32_t fn = fact_number(r->contexts, &ctx->entries[(by & ~ASSUMED) - 1]);
    ans_uplain = tc_numbers_has(r->contexts->numbers, ctx->plain_facts, fn)
                     ? tc_numbers_add(r->contexts->numbers, 0, fn) : 0;
    ans_uok = true;
    q->used_plain = tc_numbers_union(r->contexts->numbers, q->used_plain, ans_uplain);
  } else if (by != COMPUTED) {
    ans_uplain = f->cur_used_plain;
    ans_uok = f->cur_used_ok;
    if (ans_uok) q->used_plain = tc_numbers_union(r->contexts->numbers, q->used_plain, ans_uplain);
  }
  add_answer(r, q, (stack_answer){.question = f->question & ~BY_STACK, .output = output, .on_absence = absence_on_stack(r, f),
                                  .has_used = ans_uok, .used_plain = ans_uplain},
             (stack_proof){.by = by, .uses = (uint32_t)s->nuses});
  if (many && !tc_triple_put(&r->outputs, f->question | BY_STACK, output, ANYTHING, (uint32_t)s->nanswers)) tc_out_of_memory();
  for (size_t i = f->uses; r->keeps_steps && i < s->nfound; ++i) PUSH(s->uses, s->nuses, s->use_cap, s->found[i]);
  bool nothing = r->views.nothing && output == r->views.nothing;
  /* an inference that has got no answer could go on with this one */
  if (!q->wants_first && !nothing) return f->needed ? STUCK : MISSES;
  more |= f->leans_on != NO_FRAME;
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
  if (q->by_inferences || !computes_under(r, q->judgment, context_on_stack(r, q))) return MISSES;
  size_t left = r->work;
  tr_term output;
  tr_verdict found = r->views.computed(r->views.data, q->judgment, read_term(r->contexts, q->input), &r->work, &output);
  count_units(r, left);
  if (found == TR_NO_VERDICT) return MISSES;
  r->index->kept.computed = true;
  if (found == TR_BUDGET_EXHAUSTED) {
    note_limit(r);
    q->doubt = true;
    return r->cut ? STUCK : ENDS;
  }
  bool many;
  if (found != TR_ADMITTED || has_output(r, f->question, output, &many)) return ENDS;
  add_answer(r, q, (stack_answer){.question = f->question & ~BY_STACK, .output = output, .has_used = 1, .used_plain = 0},
             (stack_proof){.by = COMPUTED});
  return ENDS;
}

/* Whether this run takes and leaves answers. Another one over the same inferences can have begun since, with a store of
 * its own: then the answers are for that one. */
static bool keeps_answers(const run *r) { return r->stack->kept && r->stack->kept == r->index->kept.changes; }

static void number_question(run *r, uint32_t id);

static void bf_sync_gen(run *r) {
  uint64_t gen = r->contexts->plain_j_gen;
  if (r->bframes_gen != gen) {
    bf_free(&r->run_bframes);
    if (r->stack) {
      for (size_t i = 0; i < r->stack->nframes; ++i)
        lose_exact_context(r->stack, &r->stack->questions[r->stack->frames[i].question - 1]);
    }
    r->bframes_gen = gen;
  }
  if (keeps_answers(r) && r->index->kept.bframes_gen != gen) {
    bf_free(&r->index->kept.bframes);
    r->index->kept.bframes_gen = gen;
  }
}

static void bf_record_stack(run *r, const stack_question *q) {
  if (r->keeps_steps || r->whole || r->candidates.derivations || r->limit || r->cut || r->terms->failed ||
      judgment_depends_whole(r, q->judgment)) return;
  bf_sync_gen(r);
  const tc_context *ctx = context_on_stack(r, q);
  uint8_t how = kind_of_question(r, q->by_inferences);
  if (q->first == q->last && !q->bf_fail && !q->doubt && !q->partial) {
    BFrameEntry e = {.judgment = q->judgment, .input = q->input, .named_only = ctx->named_only,
                     .output = q->first ? r->stack->answers[q->first - 1].output : TR_NONE,
                     .used_plain = q->used_plain,
                     .how = how, .exact = true, .answered = q->answered, .partial = false};
    if (q->mask) e.asked = r->stack->masks[q->mask - 1].bits;
    bf_put(&r->run_bframes, 65536, e);
    if (keeps_answers(r) && !q->passing) bf_put(&r->index->kept.bframes, 16384, e);
    return;
  }
  if (q->answered && q->first && q->first == q->last) {
    const stack_answer *a = &r->stack->answers[q->first - 1];
    if (a->has_used && a->output != TR_NONE) {
      BFrameEntry e = {.judgment = q->judgment, .input = q->input, .named_only = ctx->named_only,
                       .output = a->output, .used_plain = a->used_plain,
                       .how = how, .exact = false, .answered = true, .partial = true};
      bf_put(&r->run_bframes, 65536, e);
    }
  }
}

static uint32_t bf_take(run *r, uint32_t judgment, tr_term input, const tc_context *ctx, uint32_t names,
                        bool by_inferences, bool wants_first) {
  if (r->keeps_steps || r->whole || r->candidates.derivations || r->limit ||
      judgment_depends_whole(r, judgment)) return 0;
  bf_sync_gen(r);
  uint8_t how = kind_of_question(r, by_inferences);
  bool exact = false;
  bool allow_l2 = wants_first && r->nrequests > 0 && (r->views.again || r->views.allowance);
  bool allow_nothing_l2 = r->views.nothing != TR_NONE && r->nrequests > 0;
  tr_term only_out = allow_l2 ? TR_NONE : r->views.nothing;
  const BFrameEntry *e = bf_find(r->contexts, &r->run_bframes, judgment, input, ctx, how,
                                 allow_l2 || allow_nothing_l2, only_out, &exact);
  if (!e && keeps_answers(r)) {
    e = bf_find(r->contexts, &r->index->kept.bframes, judgment, input, ctx, how, false, TR_NONE, &exact);
    if (e) r->relies = true;
  }
  if (!e) return 0;
  answer_stack *s = r->stack;
  bool is_nothing = r->views.nothing && e->output == r->views.nothing;
  stack_question q = {.judgment = judgment, .input = input, .context = ctx->number, .names = names, .ended = true,
                      .by_inferences = by_inferences, .wants_first = wants_first,
                      .answered = exact ? e->answered : true,
                      .partial = exact ? e->partial : !is_nothing,
                      .passing = !exact,
                      .used_plain = e->used_plain,
                      .bf_fail = !exact};
  if (exact && bfm_mask_nonempty(&e->asked)) *question_mask(s, &q) = e->asked;
  uint32_t id = next_question_number(s);
  if (e->output) add_answer(r, &q, (stack_answer){.question = id & ~BY_STACK, .output = e->output,
                                                  .has_used = 1, .used_plain = e->used_plain}, (stack_proof){0});
  PUSH(s->questions, s->nquestions, s->question_cap, q);
  number_question(r, id);
  return id;
}

/* What this question, which has ended, leaves for the next runs. */
static void leave_answer(run *r, const stack_question *q) {
  bf_record_stack(r, q);
  if (!keeps_answers(r) || q->passing || q->first != q->last || r->index->of[q->judgment].whole ||
      (q->answered ? q->partial && !r->views.first : q->doubt)) return;
  put_kept(&r->index->kept, (kept_answer){
    .judgment = q->judgment, .input = q->input, .context = q->context, .how = kind_of_question(r, q->by_inferences),
    .output = q->first ? r->stack->answers[q->first - 1].output : TR_NONE, .answered = q->answered, .partial = q->partial});
}

/* The question is found under its number from now on. One that is open in the queue and is tried here has its place there
 * all the same. */
static void number_question(run *r, uint32_t id) {
  answer_stack *s = r->stack;
  stack_question *q = &s->questions[id - 1];
  uint32_t key = judgment_key(q->judgment, q->by_inferences), known = 0;
  if (s->until) known = question_number(r, key, q->input, q->context);
  if (known && !(known & BY_STACK)) {
    q->request = known;
    r->requests[known - 1].on_stack = id;
  } else index_question(r, id | BY_STACK);
}

/* A question that nobody has asked in this run comes with the answer that is kept for it. Zero if there is none. */
static uint32_t take_kept(run *r, uint32_t judgment, tr_term input, uint32_t context, uint32_t names, bool by_inferences) {
  answer_stack *s = r->stack;
  const kept_answer *a = keeps_answers(r) ? find_kept(r, judgment, input, context, by_inferences) : NULL;
  if (!a) return 0;
  r->relies = true;
  stack_question q = {.judgment = judgment, .input = input, .context = context, .names = names, .ended = true,
                      .by_inferences = by_inferences, .answered = a->answered, .partial = a->partial, .bf_fail = true};
  uint32_t id = next_question_number(s);
  if (a->output) add_answer(r, &q, (stack_answer){.question = id & ~BY_STACK, .output = a->output}, (stack_proof){0});
  PUSH(s->questions, s->nquestions, s->question_cap, q);
  number_question(r, id);
  return id;
}

static uint32_t in_32_bits(size_t units) { return units < UINT32_MAX ? (uint32_t)units : UINT32_MAX; }

/* The group of a question that leans. */
static const stack_group *group_of(const answer_stack *s, const stack_question *q) {
  size_t low = 0, high = s->ngroups;
  while (high - low > 1) {
    size_t middle = low + (high - low) / 2;
    if (s->groups[middle].first <= q->place) low = middle;
    else high = middle;
  }
  return &s->groups[low];
}

/* The groups from this one on become one. */
static void join_groups(answer_stack *s, size_t from, size_t on, const stack_question *with) {
  stack_group *all = &s->groups[from];
  if (from == s->ngroups) {
    PUSH(s->groups, s->ngroups, s->group_cap, ((stack_group){.first = s->nleaning, .on = on}));
    all = &s->groups[from];
  }
  if (on < all->on) all->on = on;
  all->doubt |= with->doubt;
  all->passing |= with->passing;
  for (size_t i = from + 1; i < s->ngroups; ++i) {
    if (s->groups[i].on < all->on) all->on = s->groups[i].on;
    all->doubt |= s->groups[i].doubt;
    all->passing |= s->groups[i].passing;
  }
  s->ngroups = from + 1;
}

/* What the questions in the groups from this one on have leaned on has an answer, or stays undecided. They are given
 * back. */
static void let_go(answer_stack *s, size_t from) {
  if (from >= s->ngroups) return;
  for (size_t i = s->groups[from].first; i < s->nleaning; ++i) {
    stack_question *q = &s->questions[s->leaning[i] - 1];
    s->lost += q->units;
    q->leaning = false;
    q->given_back = true;
    q->place = q->units = q->work = 0;
  }
  s->nleaning = s->groups[from].first;
  s->ngroups = from;
}

/* The question of this frame has ended without an answer, and it needs no question further down. So the questions in its
 * groups have none either, unless one of them needs one further down. */
static void end_groups(run *r, const stack_frame *f, size_t own) {
  answer_stack *s = r->stack;
  if (f->groups == s->ngroups) return;
  join_groups(s, f->groups, own, &s->questions[f->question - 1]);
  const stack_group all = s->groups[f->groups];
  if (all.on < own) return;
  for (size_t i = all.first; i < s->nleaning; ++i) {
    stack_question *q = &s->questions[s->leaning[i] - 1];
    q->leaning = false;
    q->ended = true;
    q->place = 0;
    q->doubt |= all.doubt;
    q->passing |= all.passing;
    leave_answer(r, q);
  }
  s->nleaning = all.first;
  s->ngroups = f->groups;
}

/* The question on top has had all its turns, or an answer is enough. STUCK if it has answers and could get more from one
 * that it needs. */
static stack_outcome end_question(run *r) {
  answer_stack *s = r->stack;
  size_t own = s->nframes - 1;
  const stack_frame *f = &s->frames[own];
  stack_question *q = &s->questions[f->question - 1];
  bool leans = f->leans_on < own && !q->answered;
  if (leans && q->first) return STUCK;
  --s->nframes;
  if (leans) {
    q->leaning = true;
    join_groups(s, f->groups, f->leans_on, q);
    q->place = (uint32_t)s->nleaning;
    PUSH(s->leaning, s->nleaning, s->leaning_cap, f->question);
  } else {
    q->ended = true;
    q->passing |= q->partial && f->leans_on < own;
    if (q->first) let_go(s, f->groups);
    else {
      q->place = 0;
      end_groups(r, f, own);
    }
    leave_answer(r, q);
  }
  /* the terms that have been made since another question ended count for this one */
  size_t size = tc_terms_size(r->terms);
  q->units = in_32_bits(f->units);
  q->work = in_32_bits(f->units + (size - s->size) / BYTES_OF_UNIT);
  s->size = size;
  s->nvalues = f->values;
  s->nfound = f->uses;
  s->nchoices = f->choices;
  return HOLDS;
}

/* A question that nobody has asked comes on the stack. Its assumptions answer it when it is looked at first. */
static uint32_t begin_question(run *r, uint32_t judgment, tr_term input, const tc_context *context, uint32_t names,
                               bool by_inferences) {
  answer_stack *s = r->stack;
  bf_sync_gen(r);
  stack_question q = {.judgment = judgment, .input = input, .context = context->number, .names = names,
                      .wants_first = r->views.first && r->views.first(r->views.data, judgment), .by_inferences = by_inferences};
  uint32_t id = next_question_number(s);
  PUSH(s->questions, s->nquestions, s->question_cap, q);
  number_question(r, id);
  if (keeps_answers(r)) note_asked(r->index, judgment, input);
  s->questions[id - 1].place = (uint32_t)s->nframes;
  stack_frame f = {.question = id, .values = s->nvalues, .uses = s->nfound, .choices = s->nchoices, .leans_on = NO_FRAME,
                   .groups = s->ngroups};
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
                         .request = known, .ended = true, .by_inferences = q->by_inferences, .passing = true,
                         .answered = q->answered, .partial = q->partial, .doubt = q->doubt, .bf_fail = true};
  uint32_t id = next_question_number(s);
  for (size_t i = 0; i < q->nanswers; ++i) {
    answer_note note = note_of(r, q->answers[i]);
    add_answer(r, &made, (stack_answer){.question = id & ~BY_STACK, .output = note.output, .on_absence = note.on_absence,
                                        .has_used = note.has_used, .used_plain = note.used_plain},
               (stack_proof){.step = (uint32_t)q->answers[i]});
  }
  PUSH(s->questions, s->nquestions, s->question_cap, made);
  index_question(r, id | BY_STACK);
  return id;
}

/* What `known` says of a question, as the stack has it. In a try one that is open in the queue, or was left to it, is as if
 * nobody had asked it, until the try itself asks it. */
static uint32_t known_on_stack(const run *r, uint32_t known) {
  const answer_stack *s = r->stack;
  if (!s->until || !known) return known;
  if (!(known & BY_STACK)) {
    const request *q = &r->requests[known - 1];
    return q->ended ? known : q->on_stack ? q->on_stack | BY_STACK : 0;
  }
  uint32_t id = known & ~BY_STACK;
  const stack_question *q = &s->questions[id - 1];
  return q->ended || q->given_back || id > s->call.questions ? known : 0;
}

/* A question that was given back comes again. If it stands for some that a collection has dropped, their work counts. */
static void asked_again(run *r, uint32_t id) {
  stack_question *q = &r->stack->questions[id - 1];
  if (q->work) r->views.room->again += q->work;
  q->work = 0;
}

/* Whether what a goal asks is formed, where the text of the inference does not show it. */
static bool goal_formed(run *r, const stack_frame *f, uint32_t judgment, tr_term input, const tc_context *context) {
  if (!r->views.asks || f->formed) return true;
  request q = {.judgment = judgment, .input = read_term(r->contexts, input), .context = context};
  record_names(r, &q);
  size_t left = r->work;
  bool formed = question_formed(r, &q);
  count_units(r, left);
  return formed;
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

/* The frame needs an answer to a question that is open on the stack and has none. False if that is another case, or if
 * already half of all units have been used for questions that were given back or left. */
static bool lean_on(run *r, stack_frame *f, uint32_t open) {
  answer_stack *s = r->stack;
  const stack_question *q = &s->questions[open - 1];
  if (q->first || q->place >= s->nframes || s->frames[q->place].question != open || wasteful(r)) return false;
  s->frames[q->place].needed = true;
  if (q->place < f->leans_on) f->leans_on = q->place;
  return true;
}

/* Ask the question of a premise. HOLDS if it has ended, or if it leans. */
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
  uint32_t known = known_on_stack(r, question_number(r, judgment_key(g->as.call.judgment, by_inferences), input, own.context->number));
  if (known) {
    f->asked = known & BY_STACK ? known & ~BY_STACK : take_from_queue(r, known);
    if (!f->asked) return STUCK;
    const stack_question *asked = &s->questions[f->asked - 1];
    if (asked->ended || asked->leaning) return HOLDS;
    if (!asked->given_back) {
      if (g->kind == TC_CALL_ABSENT || !lean_on(r, f, f->asked)) return STUCK;
      f->asked = 0;
      return MISSES;
    }
    asked_again(r, f->asked);
  } else {
    bool wf = r->views.first && r->views.first(r->views.data, g->as.call.judgment);
    if (!goal_formed(r, f, g->as.call.judgment, input, own.context)) return STUCK;
    if ((f->asked = bf_take(r, g->as.call.judgment, input, own.context, own.count, by_inferences, wf))) return HOLDS;
    if ((f->asked = take_kept(r, g->as.call.judgment, input, own.context->number, own.count, by_inferences))) return HOLDS;
  }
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
  if (g->kind == TC_CALL_PREMISE) {
    const stack_answer *sa = &s->answers[c.answer - 1];
    use = (stack_use){.cited = {c.answer & ~BY_STACK, sa->on_absence, c.reached}};
    stack_frame *tf = top_frame(s);
    if (tf->cur_used_ok) {
      if (!sa->has_used) tf->cur_used_ok = false;
      else if (sa->used_plain) {
        const tc_context *pctx = context_on_stack(r, &s->questions[tf->question - 1]);
        const tc_context *cctx = context_on_stack(r, &s->questions[sa->question - 1]);
        TcNumberSet added = tc_numbers_without(r->contexts->numbers, cctx->plain_facts, pctx->plain_facts);
        TcNumberSet lifted = tc_numbers_without(r->contexts->numbers, sa->used_plain, added);
        tf->cur_used_plain = tc_numbers_union(r->contexts->numbers, tf->cur_used_plain, lifted);
      }
    }
  }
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
  c.cur_used_plain = f->cur_used_plain;
  c.cur_used_ok = f->cur_used_ok;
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
  f->cur_used_plain = c.cur_used_plain;
  f->cur_used_ok = c.cur_used_ok;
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
  case TC_CALL_CUTOFF:
    q->doubt = true;
    return MISSES;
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
    if (asked->leaning) {
      if (g->kind == TC_CALL_ABSENT) return STUCK;
      const stack_group *all = group_of(s, asked);
      if (all->on < f->leans_on) f->leans_on = all->on;
      q->doubt |= all->doubt;
      q->passing |= all->passing;
      f->asked = 0;
      return MISSES;
    }
    stack_choice c = {.scheme = schemes.output, .next = asked->first, .reached = f->reached};
    bool sure = !(asked->answered ? asked->partial : asked->doubt);
    q->passing |= asked->passing;
    if (asked->bf_fail) lose_exact_context(s, q);
    else if (!q->bf_fail) {
      const tc_context *pctx = context_on_stack(r, q), *cctx = context_on_stack(r, asked);
      TcNumberSet added = tc_numbers_without(r->contexts->numbers, cctx->plain_facts, pctx->plain_facts);
      TcNumberSet lifted = tc_numbers_without(r->contexts->numbers, asked->used_plain, added);
      q->used_plain = tc_numbers_union(r->contexts->numbers, q->used_plain, lifted);
      if (asked->mask) {
        /* Acquiring the destination can move the array containing the source. */
        BFrameMask *dst = question_mask(s, q);
        bfm_merge(dst, &s->masks[asked->mask - 1].bits);
      }
    }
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
    if (pattern && keeps_answers(r)) note_sought_atom(r->index, tr_state_ctx(r->snapshot), pattern);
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
  size_t before = r->work;
  tr_verdict stable = r->views.apart ? r->views.apart(r->views.data, left, right, &r->work) : TR_ADMITTED;
  count_units(r, before);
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
  if (s->until) return s->until;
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
  if (kept < s->nframes) let_go(s, s->frames[kept].groups);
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
  stack_question *q = &s->questions[f->question - 1];
  if (!f->begun) {
    f->begun = true;
    if (!q->bf_fail && bfm_may_have_plain(r, q->judgment)) bfm_add_pair(question_mask(s, q), q->judgment, q->input);
    stack_outcome assumed = context_on_stack(r, q)->count ? take_assumptions(r, q) : MISSES;
    if (assumed != MISSES) return assumed;
    stack_outcome computed = compute_on_stack(r);
    if (computed != MISSES) return computed;
  }
  f->goal = 0;
  s->nfound = f->uses;
  f->cur_used_plain = 0;
  f->cur_used_ok = true;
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
  size_t left = r->work, work = left;
  uint32_t asks = 0;
  tr_verdict status = known && q.input && step.output ? check_step(r, &q, &step, NULL, &values, stated, count, &work, &asks) : TR_NO_VERDICT;
  free(stated);
  if (work > r->work || status == TR_BUDGET_EXHAUSTED) {
    r->work = 0;
    r->cut = true;
    return STUCK;
  }
  r->work = work;
  count_units(r, left);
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

/* Whether an inference waits behind the one of this frame. If none is under way, the next one that agrees has its turn now,
 * and what waits is behind it. */
static bool another_waits(run *r, const stack_frame *f) {
  stack_frame at = *f;
  if (!at.rule) {
    size_t before = r->stack->nvalues;
    stack_outcome own = next_agreeing(r, &at, before);
    r->stack->nvalues = before;
    if (own != HOLDS) return own != MISSES;
  }
  return another_agrees(r, &at) != MISSES;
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
    if (!s->questions[f->question - 1].wants_first && (choices > f->choices || another_waits(r, f))) return true;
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
  if (limit_reached(r)) return false;
  size_t own = s->begun - r->work, others = SMALL_SHARE + (s->units - s->begun - s->lost);
  size_t share = others > s->lost ? others - s->lost : 0, until = share;
  if (own >= share) {
    if (others_wait(r)) return false;
    until = 2 * own + 1;
  }
  s->look = until;
  if (r->nlimits && s->look > s->begun - r->limits[0].at) s->look = s->begun - r->limits[0].at;
  return true;
}

#include "tcalc_stack_drops.inc"

/* Answer the questions on the stack. False if the stack does not decide them, or if the run is over. */
static bool clear_stack(run *r) {
  answer_stack *s = r->stack;
  while (s->nframes) {
    stack_frame *f = top_frame(s);
    if (f->rule && f->limit && r->work <= f->limit) {
      end_try(s);
      return false;
    }
    if (regroups(r) || (s->begun - r->work >= s->look && !within_share(r))) return false;
    stack_outcome now;
    if (!f->rule) now = enter_on_stack(r);
    else if (f->goal == r->rules[f->rule - 1].ngoals) now = conclude(r);
    else if ((now = take_goal(r, &r->rules[f->rule - 1].goals[f->goal])) == HOLDS) ++top_frame(s)->goal;
    if (now == MISSES) now = other_way(r);
    if (now == ENDS) {
      now = end_question(r);
      if (now == HOLDS && s->nframes && size_with(s->size, s) >= s->full) drop_inside(r);
    }
    if (now == STUCK) return false;
  }
  return true;
}

/* All that has ended is known from now on. What the questions on the stack have done themselves will be done again. */
static void leave_questions(run *r) {
  answer_stack *s = r->stack;
  let_go(s, 0);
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

/* Whether the stack can begin with a question of the queue. */
static bool stack_takes(run *r, request *q) {
  if (!stack_serves(r)) return false;
  record_names(r, q);
  if (tc_numbers_gap(r->contexts->numbers, q->visible, 0) < q->names || (r->views.asks && !question_formed(r, q))) return false;
  if (!r->stack) {
    r->stack = resize(NULL, 1, sizeof *r->stack);
    *r->stack = (answer_stack){.units = r->work, .kept = kept_for(r)};
  }
  return true;
}

/* Answer a question of the queue that nobody has asked. Zero if it stays with the queue. */
static uint32_t answer_on_stack(run *r, request *q) {
  if (!stack_takes(r, q)) return 0;
  answer_stack *s = r->stack;
  bool wf = q->first || (r->views.first && r->views.first(r->views.data, q->judgment));
  uint32_t bfh = bf_take(r, q->judgment, q->input, q->context, q->names, q->by_inferences, wf);
  if (bfh) return bfh;
  uint32_t kept = take_kept(r, q->judgment, q->input, q->context->number, q->names, q->by_inferences);
  if (kept) return kept;
  if (wasteful(r)) return 0;
  bool undecided = r->undecided;
  s->begun = r->work;
  s->look = 0;
  begin_call(r);
  uint32_t id = begin_question(r, q->judgment, q->input, q->context, q->names, q->by_inferences);
  s->questions[id - 1].wants_first |= q->first;
  bool answered = clear_stack(r);
  if (!answered) leave_questions(r);
  r->undecided = undecided;
  end_call(r, answered ? id : 0);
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
  read_for_stack(r, by - 1); /* again, if a collection has taken it back */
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

static answer_note open_note(const run *r, size_t answer);

static answer_note note_of(const run *r, size_t answer) {
  if (answer & OPEN_ANSWER) return open_note(r, answer);
  if (!(answer & BY_STACK)) return r->answers[answer - 1];
  const stack_answer *a = &r->stack->answers[(answer & ~(size_t)BY_STACK) - 1];
  return (answer_note){a->output, r->views.asks_nothing, r->stack->questions[a->question - 1].context, a->on_absence,
                       a->used_plain, a->has_used};
}

/* The number of a question on the stack if it has ended there, before or now. Else `known` gets its number in the
 * queue, or zero if it has none. */
static uint32_t ended_on_stack(run *r, request *q, uint32_t *known) {
  *known = question_number(r, judgment_key(q->judgment, q->by_inferences), q->input, q->context->number);
  if (!*known) return answer_on_stack(r, q);
  if (!(*known & BY_STACK)) return 0;
  uint32_t id = *known & ~BY_STACK;
  *known = 0;
  if (!r->stack->questions[id - 1].given_back) return r->stack->questions[id - 1].ended ? id : 0;
  asked_again(r, id);
  return answer_on_stack(r, q);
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

/* A question that is open in the queue has ended here. What waits for it there gets its answers, and what is under way for
 * it has no use any more. */
static void end_in_queue(run *r, uint32_t id) {
  const stack_question found = r->stack->questions[id - 1];
  request *q = &r->requests[found.request - 1];
  if (q->ended) return;
  q->answered = found.answered;
  q->partial = found.partial;
  q->doubt = found.doubt;
  q->ended = true;
  stop_work(r, q);
  for (uint32_t a = found.first; a; a = r->stack->answers[a - 1].next) {
    size_t answer = number_in_queue(r, a);
    if (answer_with(r, q, note_of(r, answer).output, r->views.asks_nothing)) continue;
    take_answer(r, q, answer);
    for (frame *f = q->waiting; f; f = f->after_there) enqueue(r, f, answer);
  }
  for (frame *f = q->waiting; f && !q->answered; f = f->after_there) r->requests[f->request].doubt |= q->doubt;
  dismiss(r, q);
}

/* These units are used, but not by what goes on in the queue, nor by what is laid aside there. So no allowance and no turn
 * counts them, nor the share of the stack. */
static void leave_out(run *r, size_t units) {
  for (run *of = r; of; of = of->parent) {
    if (of->stack) of->stack->units -= units;
    if (of->look) of->counted -= units;
    for (size_t i = 0; i < of->nlimits; ++i) of->limits[i].at -= units < of->limits[i].at ? units : of->limits[i].at;
  }
}

/* A question that is open in the queue is tried in the plain order: each inference has ended before the next one begins,
 * as if none had an allowance. After so many units the try is over. False if more units would not help either, since the
 * stack does not decide the question at all.
 *
 * The questions that are open in the queue are asked here as if nobody had asked them. So a circle is met here only where
 * one goes through the stack itself, and what ends has all its answers by the same law as ever. A question that has ended
 * in the try is known, whether the try itself comes to an end or not, and if it is open in the queue it ends there, too.
 * The others are given back. */
static bool try_in_order(run *r, size_t id, size_t units, size_t *used) {
  *used = 0;
  if (!stack_takes(r, &r->requests[id])) return false;
  const request *q = &r->requests[id];
  answer_stack *s = r->stack;
  size_t before = units_spent(r), lost = s->lost;
  bool undecided = r->undecided;
  begin_call(r);
  s->begun = r->work;
  s->look = SIZE_MAX;
  s->until = r->work - units;
  uint32_t own = begin_question(r, q->judgment, q->input, q->context, q->names, q->by_inferences);
  s->questions[own - 1].wants_first |= q->first;
  bool answered = clear_stack(r), longer = answered || r->work <= s->until;
  s->until = 0;
  for (size_t i = 0; i < s->nframes; ++i) s->questions[s->frames[i].question - 1].given_back = true;
  leave_questions(r);
  s->lost = lost;
  for (size_t i = s->call.questions; i < s->nquestions; ++i) {
    stack_question *of = &s->questions[i];
    if (!of->request) continue;
    r->requests[of->request - 1].on_stack = 0;
    if (of->given_back) of->request = 0;
  }
  r->undecided = undecided;
  end_call(r, answered ? own : 0);
  for (size_t i = s->call.questions; i < s->nquestions; ++i)
    if (s->questions[i].ended && s->questions[i].request) end_in_queue(r, (uint32_t)i + 1);
  *used = units_spent(r) - before;
  leave_out(r, *used);
  return longer;
}

static void free_stack(answer_stack *s) {
  if (!s) return;
  free(s->masks);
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
  free(s->leaning);
  free(s->groups);
  free(s);
}
