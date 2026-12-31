/* CeTTa's scoped inference tables. Frame and evidence algorithms adapted
 * from tcalc (reference/LICENSE). The tables are private to a request,
 * including its lexical context. Space and work belong to the caller. */
#include "../mam/cetta_mam_spine_order.h"
#include "tcalc_closed.h"
#include "tcalc_conclusions.h"
#include "tcalc_contexts.h"
#include "tcalc_formation.h"
#include "tcalc_frontier.h"
#include "tcalc_memory.h"
#include "tcalc_names.h"
#include "tcalc_pool.h"
#include "tcalc_premises.h"
#include "tcalc_records.h"
#include "tcalc_solver_internal.h"
#include "tcalc_term_memo.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* An inference on its way to an answer. */
struct run;

/* Dynamic frame reuse under canonical context factorization (named_only, plain_facts).
 * Law 1 (exact=true): complete decision reuse when used_plain <= C'.plain_facts and
 *   (C'.plain_facts \ used_plain) does not intersect asked (negative dependencies).
 * Law 2 (exact=false): monotone positive first-answer witness reuse (within a run,
 *   for monotonic wants_first subquestions) when used_plain <= C'.plain_facts; returns
 *   partial=(output != views.nothing) so consumers stay sound against false refusals. */
typedef struct {
  uint64_t bloom[4];   /* 256-bit 3-hash Bloom of nameless assumable (j, input) pairs */
  uint64_t whole_j[4]; /* judgments (j < 256) asked wholly (ends_at_once non-same-input) */
  bool whole_high;
} BFrameMask;

typedef struct {
  uint32_t judgment;
  tr_term input;
  uint32_t named_only;
  tr_term output;      /* TR_NONE if no answer (only valid when exact == true) */
  TcNumberSet used_plain;
  BFrameMask asked;
  uint8_t how;         /* kind_of_question */
  bool exact : 1;
  bool answered : 1;
  bool partial : 1;
} BFrameEntry;

enum { BFRAME_WAY = 4 };
typedef struct {
  BFrameEntry *slots;
  size_t mask;         /* num_buckets - 1 (power of 2) */
  size_t used;
  uint32_t rr;
} BFrameTable;

static void bf_free(BFrameTable *tb);
static void bf_put(BFrameTable *tb, size_t max_buckets, BFrameEntry e);
static uint8_t kind_of_question(const struct run *r, bool by_inferences);
static bool judgment_depends_whole(struct run *r, uint32_t judgment);

typedef struct frame {
  const struct run *home; /* the run of its question: a frame that waits for an absence is looked at from another one */
  size_t request, rule, next;
  uint32_t opening; /* of its question, see `request` */
  struct producer_source *subscriber;
  /* The locals are variables of the world. Without a world they are values,
   * see tcalc_frame_values.inc. */
  tr_state *world;
  tr_term *locals;
  tc_call_binding *bindings;
  size_t nbindings, binding_cap;
  uint32_t first_name, prefix;
  size_t *parents;
  size_t nparents, parent_cap;
  /* The names under which it cites them, NULL as long as it cites all as they
   * stand, and those of the question that it waits for (see own_context). */
  TcNumberSet *parent_names, reached;
  tc_call_scope_use *scope_uses, waiting_scope;
  size_t nscope_uses, scope_use_cap;
  tr_occ *reads;
  size_t nreads;
  tc_call_member_read *member_reads;
  size_t nmember_reads;
  tr_term *computations;
  tc_call_computation *computation_uses;
  size_t ncomputations;
  tc_call_absence *absences;
  size_t nabsences, absence_cap;
  /* At an EACH goal: the members (a tuple), the member asked next, and the member local's own
   * variable, put back when the goal ends. */
  tr_term each_list, each_collection;
  uint32_t each_at;
  tr_term each_saved;
  /* With unknowns, see tcalc_unknowns.inc: its variables that are those of the question it asks, as a tuple, what the
   * last answer leaves unknown, and by parent the same, NULL as long as no answer does. */
  tr_term sought, reply, *given;
  /* The goals that wait until their terms are known: the number of one, and the rest. And the goal to go on with after
   * such a one, counted from one, or zero. */
  tr_term later;
  size_t resume;
  size_t choice; /* one of its unknowns can have any value that does: a place in `choosing`, counted from one, or zero */
  /* While it waits: the question that it asks, how many of its answers are in
   * the queue for it, and its neighbours among the frames that wait there and
   * among those of its own question. */
  size_t asked, coming;
  bool all_there; /* the question has ended on the stack, and `asked` is its number there: all its answers are coming */
  struct frame *before_there, *after_there, *before_own, *after_own;
  bool formed;  /* the sorts of all that it has found follow from the text of its inference, see keeps_sorts */
  bool tied;    /* it waits in a knot, see untie */
  bool dropped; /* only items in the queue still know it */
  TcNumberSet used_plain;
  bool used_ok;
} frame;

typedef struct {
  /* What the question is. */
  uint32_t judgment;
  tr_term input;
  /* If it has unknowns, see tcalc_unknowns.inc: what it is asked under in place of the input, what is known of the
   * output, how many unknowns there are, and what names they can have if some cannot have all. */
  tr_term goal, expected;
  uint32_t unknowns;
  tr_term reach;
  const tc_context *context; /* the assumptions in scope */
  uint32_t names;            /* its names have smaller numbers */
  TcNumberSet visible;       /* these, without the names of the state */
  const tc_assumption *ctx;  /* the assumptions in the order in which its steps count them */
  size_t nctx;
  size_t *answers;
  size_t nanswers, answer_cap;
  frame *waiting, *last_waiting; /* those that wait for its answers, in the order in which they came */
  frame *own;                    /* its own frames that wait */
  size_t depth;
  /* What is under way for it: its frames, and its inferences in the queue that
   * have none yet. Of these, `tied` wait in a knot. All belong to one opening
   * of the question and go with it. */
  size_t tasks, tied;
  uint32_t opening;
  bool open;     /* its inferences have been entered, or are taken in turn */
  bool ended;    /* no other answer comes */
  bool answered; /* it has ended because its answer is enough */
  bool partial;  /* it has, and others could have come */
  bool doubt;    /* an inference ended undecided, so an answer can be missing */
  bool first;    /* its mode wants the first answer, with the inferences taken in turn */
  bool by_inferences; /* nothing is computed for it, see `computed` in TcInputViews */
  /* whether it has its sorts and asks nothing of the steps around it, as far as somebody wanted to know */
  enum { NOT_LOOKED_AT, FORMED, NOT_FORMED } sorts;
  size_t next_rule; /* the inference behind those that were entered, + 1, or 0 */
  uint64_t round;   /* a mark, see survey */
  uint32_t on_stack; /* its number there while it is tried in the plain order, or zero, see try_in_order */
  size_t seen;      /* the last look that found it, and what it has laid aside, see tcalc_turns.inc */
  struct shares *shares;
} request;

/* The number of a question or of an answer that the stack knows, see tcalc_stack.inc. */
#define BY_STACK (UINT32_C(1) << 31)
/* The number of an answer that has unknowns, see tcalc_unknowns.inc. */
#define OPEN_ANSWER (UINT32_C(1) << 30)

/* What stands for the judgment in the key of a question. The same one asked of the inferences alone is another question. */
static uint32_t judgment_key(uint32_t judgment, bool by_inferences) {
  return by_inferences ? judgment | UINT32_C(1) << 31 : judgment;
}

/* What the search itself needs to know of an answer. The rest of its step is for those who read the derivation. */
typedef struct {
  tr_term output;
  uint32_t asks;    /* what it asks of the steps around it, see TcInputViews */
  uint32_t context; /* the number of the assumptions of its question */
  bool on_absence;  /* its derivation asks that something is not assumed or not derivable */
  TcNumberSet used_plain;
  bool has_used;
} answer_note;

typedef struct {
  size_t height;
  bool held;
} answer_level;

/* Whether each local of an inference has one number of arguments, see one_arity. Zero: not yet found. */
typedef enum { ONE_ARITY = 1, SEVERAL_ARITIES } rule_arity;

/* What the questions of a judgment can depend on, themselves and through those that they can come to ask. */
typedef struct {
  TcNumberSet calls; /* the judgments that such a question can come to ask, with its own */
  bool whole;        /* it can depend on every part of its context */
  bool chooses;      /* it can come to an unknown that nothing gives a value */
  bool hidden;       /* a producer does not say what it asks */
  bool given;        /* a line that a session was given can answer it */
  bool changed;      /* those that ask it have not heard of all this */
  bool concluded;    /* some inference gives answers to such questions */
  bool produced;     /* and one of these is a producer */
  bool read_by_producer; /* a producer consumes concrete values and proof indices */
  bool grows_context; /* a recursive search may open further names or assumptions */
  bool asked;        /* such a question has been asked, as far as answers are kept (tcalc_kept.inc) */
  bool assumable;    /* some rule assumes a non-binding fact of this judgment */
  TcNumberSet askers; /* the judgments with an inference that asks this one */
  TcNumberSet used, among; /* see usable_judgments: sets of the table of contexts */
} judgment_dependency;

/* An answer for the next questions of a session. */
typedef struct {
  uint32_t judgment;
  tr_term input;  /* none: the place is free */
  uint32_t context;
  tr_term output; /* none: the question has no answer */
  uint8_t how;    /* see kind_of_question */
  bool answered, partial; /* as in a request */
} kept_answer;
enum { KEPT_PLACES = 1 << 16 };

/* See tcalc_kept.inc. What rests on an absence is not kept, since an inference that nobody has asked for can leave this
 * undecided; nor what rests on doubt; nor what rests on an answer of the queue, which does not note what it asks and
 * reads; nor two or more answers, since a place has one. */
typedef struct {
  kept_answer *places; /* one for each value of a hash: a later answer takes the place of an earlier one */
  uint64_t *inputs;    /* a bit for each term: whether a question with this input has been asked */
  size_t ninputs;      /* so many words */
  TcTermMemo sought;   /* what has been looked for in the store, by sought_key */
  bool everything;     /* an unknown has been looked for */
  bool computed;       /* some answer was computed */
  uint64_t changes;    /* how often something has come or gone */
  uint64_t edition;    /* of the views */
  tr_state_cut store;  /* as the last run has found it, with so many atoms and this one behind the others */
  size_t atoms;
  tr_occ last;
  tr_term last_atom;
  BFrameTable bframes;
  uint64_t bframes_gen;
} kept_answers;

/* See tcalc_dependencies.inc. */
struct TcInferenceIndex {
  TcTermReader reader;     /* first: the table of terms calls through it */
  TcTerms *terms;          /* this table, once a run has used the index */
  size_t count;            /* of the inferences that it has */
  size_t sought;           /* the last one of them that a question can look for stands before this place */
  TcNumbers *numbers;      /* the table of its sets */
  judgment_dependency *of; /* by judgment */
  size_t judgments, judgment_cap;
  uint32_t *changed; /* the judgments with this mark */
  size_t nchanged, changed_cap;
  TcConclusions *conclusions;    /* those that questions look for, under their places */
  TcTermMemo unseen;             /* by inference: the locals that its steps do not show, as a set, and one more */
  TcTermMemo before;             /* by inference and goal: the locals of determined_before, as a set, and one more */
  uint8_t *arity;                /* by inference, a rule_arity */
  size_t arities;
  TcClosed *closed;     /* what is known of closed terms and of the terms of the inferences */
  tc_contexts *contexts;  /* those of the runs over these inferences */
  struct owned_question *owned; /* the last ones that questions of these runs have, see context_of_question */
  struct stack_program *stack; /* the inferences as tcalc_stack.inc reads them */
  bool reads_proofs;    /* a producer asks questions, and can read the proofs of the answers */
  kept_answers kept;    /* what these runs have found */
};
static void free_stack_program(struct stack_program *);
static void forget_kept(TcInferenceIndex *);
static void meet_inference(TcInferenceIndex *, const TcTerms *, const tc_call_rule *);
static void let_go_of_contexts(TcInferenceIndex *);

typedef enum { ENTER_RULE, NEXT_VIEW, CONTINUE_RULE, RECEIVE_ANSWER, ADVANCE_PRODUCER, TRY_VALUE, TRY_PARAMETER, CHOOSE_VALUE } work_kind;

/* See tcalc_unknowns.inc. */
typedef struct open_answer open_answer;

/* A pattern of a frame and the value to be matched with it. The rest says
 * what the frame then remembers. */
typedef struct {
  tr_term pattern, value;
  uint32_t mode;       /* the judgment of the value */
  bool enters;         /* the conclusion of the rule meets the question */
  size_t answer;       /* the value answers the premise */
  tr_occ read;         /* the atom that is read, or the place of the member, from 1 */
  tr_term collection;  /* the collection of that member */
} match;

typedef struct {
  work_kind kind;
  frame *caller;
  /* Of an inference without a frame. */
  size_t request, rule;
  uint32_t opening;
  struct producer_source *source;
  match match;
  size_t start;
  size_t answer;
  tr_term variable;
  TcTerm domain;
  tr_term alternatives; /* exhaustive finite domain, if known */
  const TcArgumentCover *cover;
  bool apply_to_context;
  tr_term *tried;
  size_t ntried, tried_cap;
  void *cursor;
} work_item;

/* See tcalc_turns.inc. */
typedef struct shares {
  size_t split;     /* the inferences before this one are laid aside */
  size_t laid;      /* and so many tasks with them */
  work_item *held;  /* what had its turn while it was laid aside, or its question was, in this order from `next` on */
  size_t nheld, held_cap, next;
  bool queued;      /* the question is in the line of those with such a list */
  size_t next_try;  /* the units of its next try in the plain order, or NO_TRY, or zero: nothing has been laid aside yet */
} shares;

typedef struct {
  size_t at;            /* reached when so many units are left */
  size_t request, next; /* unless the question has begun this inference by then */
  size_t units;         /* the allowance */
  uint32_t opening;
} limit;

typedef struct {
  frame *caller;
  tr_term pattern;
  tr_term collection, members;
  tr_occ after;
  tr_matches search;
  void *cursor;
  bool active;
  bool grouped, whole; /* a collection in the pattern waits for an unknown, the pattern is one itself */
} read_choice;

typedef struct {
  tc_call_report report;
  TcDerivationScopes scopes;
} search_outcome;

/* An unknown that can have any value that does. So many frames each try one, and whether one has done. */
typedef struct {
  size_t frames;
  bool found;
} value_choice;
typedef struct { size_t *items, count, cap; } id_stack;

typedef struct run {
  const tr_state *snapshot;
  const TcTerms *terms; /* the table of its terms, see lacks_terms */
  const tr_firing_ext *authority;
  const tc_call_reader *reader;
  TcSkipOccurrences skip;
  TcInputViews views;
  const tc_call_rule *rules;
  const tc_call_provider *providers;
  size_t nproviders;
  size_t nrules, work;
  uint32_t root_level, next_name;
  uint32_t *opened_levels, nopened_levels; /* of names that are opened one inside the other */
  tc_query_candidates candidates;
  tc_candidate_at candidate_at;
  TcArgumentStream arguments;
  void *candidate_data;
  tr_term target;
  bool every_answer; /* of the outermost question */
  search_outcome *before; /* of a second search, what the first one has found: see `again` in TcInputViews */
  size_t units;           /* the work that it was given */
  bool relies;            /* on an answer that the index has kept, see tcalc_kept.inc */
  bool by_itself;         /* it takes no such answer, and leaves none */
  bool first_answer;      /* is enough for the outermost question of such a search */
  /* Of the present turn or step: something stayed undecided, or it went on
   * with one of several values, so that a miss refutes nothing. */
  bool undecided, chosen;
  bool cut;
  tr_reason bound; /* the limit that this run has met where no larger budget helps, see note_limit */
  size_t limit;
  bool boundary;
  answer_level *levels;
  answer_note *answers; /* all that the queue has found, or, in a replay, one for each step */
  size_t nanswers, answer_cap;
  bool keeps_steps; /* each answer has its step in the report, under the same number */
  /* The answers with unknowns, and what they have become with certain values. */
  open_answer *open;
  size_t nopen, open_cap;
  TcTripleMemo written;
  TcTermMemo ways; /* by the names and the context of a step that was written: a number for the table before */
  tr_term asked;   /* the input of the outermost question as it was given */
  size_t asked_cap;
  TcTermMemo shown; /* what was said of the unknowns of the outermost question */
  size_t *told;     /* the answers of the report that stand for some with unknowns: their steps */
  size_t ntold, told_cap;
  bool lacks_answers; /* see lack_answers */
  value_choice *choosing;
  size_t nchoosing, choosing_cap;
  bool enumerates; /* the values of `arguments` are tried wherever one is missing */
  /* Shared with the runs for absences: the contexts of the questions, what
   * they ask of the steps around them, by their numbers, and the index of the
   * inferences, which is the caller's or that of the outermost run. */
  tc_contexts *contexts;
  TcTermMemo *context_asks;
  TcInferenceIndex *index, own_index;
  TcClosed *closed; /* that of the index, or NULL where every frame needs a world */
  bool owns_contexts;
  bool own_names; /* the question of a premise gets names of its own */
  bool whole; /* the state does not compare terms as they are written, so a question can depend on its whole context */
  TcDerivationScopes scopes; /* of the answers */
  struct producer_source *sources;
  request *requests;
  size_t nrequests, request_cap;
  CettaMamRowIndex known; /* a queue or stack number for each question */
  TcTripleMemo outputs; /* the answers of a question behind its first ones, see answer_with */
  work_item *pending;
  size_t npending, pending_cap, now;
  work_item *proposals;
  size_t nproposals, proposal_cap, next_proposal, frontier;
  size_t turns, nwaiting;
  size_t surveyed, surveyed_size; /* the turn of the last survey, and what it had to look at */
  size_t *quiet; /* questions for which nothing is under way */
  size_t nquiet, quiet_cap;
  size_t *hushed; /* questions that have begun to wait, and those for which less is under way than before */
  size_t nhushed, hushed_cap;
  id_stack near; /* see near_knot */
  size_t *choices; /* those with an inference behind the present one, in the order of their opening */
  size_t nchoices, choice_cap;
  uint64_t round;
  size_t *orphans; /* questions for which nothing waits any more */
  size_t norphans, orphan_cap;
  bool doubtful_waiting; /* some question may be waited for only from a circle that nothing waits for */
  /* Of inferences with an allowance, see tcalc_turns.inc. */
  limit *limits;
  size_t nlimits, limit_cap;
  size_t look, looked;     /* how often it was found out what goes on, and what no unit has paid for */
  size_t *beside;          /* the questions with a list, in the order of their turns */
  size_t nbeside, beside_cap, next_beside;
  bool aside, idle;        /* what is laid aside has the turn, and nothing else goes on */
  size_t used[2], counted; /* the units of what goes on and of what is laid aside, as `counted` were left */
  size_t shared;           /* the units of both */
  size_t tried, try_due;   /* those of the tries in the plain order, and how large `shared` has to be for the next one */
  read_choice reading;
  tc_call_report result;
  size_t evidence_cap, context_cap, derivation_cap;
  /* An absence opens its own table over the caller's entry world. */
  struct run *parent, *probe;
  frame *waiting;
  size_t root, tested;
  struct { tr_term conclusion, question; } *places; /* that operations_differ still has to compare */
  size_t place_cap;
  struct answer_stack *stack; /* what it has answered without the queue, see tcalc_stack.inc */
  bool sliced;                /* the caller wants to go on with other work after so many turns */
  BFrameTable run_bframes;
  uint64_t bframes_gen;
} run;

static void *resize(void *p, size_t count, size_t size) {
  void *q = tc_memory(p, count, size);
  if (!q) tc_out_of_memory();
  return q;
}

static void *more_room(void *p, size_t *cap, size_t size) {
  void *q = tc_memory_more(p, cap, size);
  if (!q) tc_out_of_memory();
  return q;
}

/* A note for a later step, which can rely on it. */
static void remember(TcTermMemo *memo, uint64_t key, uint32_t value) {
  if (!tc_memo_put(memo, key, value)) tc_out_of_memory();
}

/* What is known of the answer with this number. */
static answer_note note_of(const run *r, size_t answer);

#define PUSH(array, count, cap, value) do { \
  if ((count) == (cap)) (array) = more_room((array), &(cap), sizeof *(array)); \
  (array)[(count)++] = (value); \
} while (0)

/* Whether the table lacks a term for want of memory. It does from then on, and nothing that is found on it says anything:
 * where a term could not be made, two that agree can have been taken for different ones. So the run ends, and neither an
 * answer nor a refusal nor an absence rests on what it has found since. */
static bool lacks_terms(run *r) {
  if (!r->terms->failed) return false;
  r->bound = TR_MEMORY;
  r->cut = true;
  return true;
}

/* One unit of work. There is none any more where memory is short. */
static bool pay(run *r) {
  bool enough = !tc_memory_short() && !r->terms->failed;
  if (!enough) r->bound = TR_MEMORY;
  if (!enough || !r->work) { r->cut = true; return false; }
  --r->work;
  return true;
}

/* A local below a later sibling sees a path, not an interval. Raise
 * the variable over exactly the names on its lexical path. The frame
 * still owns one variable, shared by every use and by receipt replay.
 * An ordinary initial path is represented directly by its level. */
static tr_term local_at(const tc_call_rule *rule, const frame *f, uint32_t slot) {
  if (slot >= rule->locals) return TR_NONE;
  tr_term value = f->locals[slot];
  uint32_t scope = rule->local_depths ? rule->local_depths[slot] : 0;
  if (scope <= f->prefix) return value;
  tr_ctx *ctx = tr_state_ctx(f->world);
  if (tr_term_kind(ctx, value) != TR_VAR) return value;
  uint32_t count = 0;
  for (uint32_t i = scope; i; i = rule->fresh_parents[i-1]) ++count;
  if (count == UINT32_MAX) return TR_NONE;
  tr_term small[8];
  tr_term *args = count <= 8 ? small : resize(NULL, count, sizeof *args);
  uint32_t at = count;
  for (uint32_t i = scope; i; i = rule->fresh_parents[i-1])
    args[--at] = tr_name(ctx, f->first_name + i - 1);
  tr_term applied = tr_apply(ctx, value, args, count);
  if (args != small) free(args);
  return applied;
}

/* What a part of a template becomes in a frame. False for a part with other
 * parts, which are asked first. */
static bool open_leaf(const run *r, const frame *f, tr_term t, tr_term *value) {
  *value = TR_NONE;
  if (t == TR_NONE) return true;
  tr_ctx *ctx = tr_state_ctx(f->world);
  uint32_t names;
  if (tr_term_closed_scope(ctx, t, &names)) {
    if (names <= tr_names(r->snapshot)) *value = t;
    return true;
  }
  const tc_call_rule *rule = &r->rules[f->rule];
  switch (tr_term_kind(ctx, t)) {
  case TR_VAR: return true;
  case TR_NAME: if (tr_term_index(ctx, t) < tr_names(r->snapshot)) *value = t; return true;
  case TR_LOCAL: *value = local_at(rule, f, tr_term_index(ctx, t)); return true;
  case TR_FRESH: {
    uint32_t i = tr_term_index(ctx, t);
    if (i < rule->fresh) *value = tr_name(ctx, f->first_name + i);
    return true;
  }
  case TR_LAM: return false;
  case TR_APP: if (tr_term_arity(ctx, t)) return false; break;
  default: break;
  }
  *value = t;
  return true;
}

typedef struct { tr_term part; uint32_t next; size_t values; } open_part;
enum { OPEN_PARTS = 16, OPEN_VALUES = 64 };   /* a template of usual size allocates nothing */

/* Rename a template's locals to fresh frame variables. Substitution, beta
 * reduction and binding levels are decided in the scoped frame. A line can be
 * a large template: beyond the usual size a part is opened once, however often
 * it occurs. */
static tr_term open_term(const run *r, const frame *f, tr_term t) {
  tr_term value;
  if (open_leaf(r, f, t, &value)) return value;
  tr_ctx *ctx = tr_state_ctx(f->world);
  open_part few[OPEN_PARTS], *parts = few;
  tr_term some[OPEN_VALUES], *values = some;
  size_t depth = 0, part_cap = OPEN_PARTS, nvalues = 0, value_cap = OPEN_VALUES, opened = 0;
  TcTermMemo known = {0};
  for (;;) {
    uint32_t arity = tr_term_arity(ctx, t);
    if (depth == part_cap) {
      open_part *more = resize(parts == few ? NULL : parts, part_cap *= 2, sizeof *parts);
      if (parts == few) memcpy(more, few, sizeof few);
      parts = more;
    }
    if (arity > value_cap - nvalues) {
      while (arity > value_cap - nvalues) value_cap *= 2;
      tr_term *more = resize(values == some ? NULL : values, value_cap, sizeof *values);
      if (values == some) memcpy(more, some, sizeof some);
      values = more;
    }
    parts[depth++] = (open_part){t, 0, nvalues};
    nvalues += arity;
    bool enter = false;
    while (depth && !enter) {
      open_part *at = &parts[depth - 1];
      if (at->next < tr_term_arity(ctx, at->part)) {
        t = tr_term_arg(ctx, at->part, at->next);
        if (open_leaf(r, f, t, &value) || (value = tc_memo_get(&known, t))) {
          if (value == TR_NONE) goto done;
          values[at->values + at->next++] = value;
        } else enter = true;
        continue;
      }
      value = tr_term_kind(ctx, at->part) == TR_LAM ? tr_lam(ctx, values[at->values]) :
              tr_app(ctx, tr_term_symbol(ctx, at->part), values + at->values);
      if (value == TR_NONE) goto done;
      if (++opened > OPEN_VALUES) remember(&known, at->part, value);
      nvalues = at->values;
      if (--depth) values[parts[depth - 1].values + parts[depth - 1].next++] = value;
    }
    if (!depth) break;
  }
done:
  free(known.slots);
  if (values != some) free(values);
  if (parts != few) free(parts);
  return value;
}

typedef struct {
  tr_term *items;
  size_t count, capacity;
} term_list;

/* The terms of an inference: those that are matched with something found or with each other, and those
 * that are filled with the values of its locals. The sorts of its parameters and of its fresh names are
 * of the second kind. */
static bool rule_terms(const run *r, size_t at, term_list *matched, term_list *filled) {
#define TERM(list, term) PUSH((list)->items, (list)->count, (list)->capacity, term)
  const tc_call_rule *rule = &r->rules[at];
  if (rule->ngoals && !rule->goals) return false;
  if (rule->check_parameters) {
    for (uint32_t i = 0; i < rule->parameters; ++i) TERM(filled, TR_NONE);
    if (!r->views.parameter_sorts || !r->views.parameter_sorts(r->views.data, at, filled->items)) return false;
  }
  TERM(matched, rule->input);
  TERM(filled, rule->output);
  for (size_t i = 0; i < rule->ngoals; ++i) {
    const tc_call_goal *g = &rule->goals[i];
    const tc_scope *scope = NULL;
    size_t nscope = 0;
    switch (g->kind) {
    case TC_CALL_PREMISE:
    case TC_CALL_ABSENT:
      TERM(filled, g->as.call.input);
      TERM(matched, g->as.call.output);
      scope = g->as.call.scope;
      nscope = g->as.call.nscope;
      break;
    case TC_CALL_EACH:
      TERM(filled, g->as.each.collection);
      TERM(filled, g->as.each.input);
      TERM(matched, g->as.each.output);
      scope = g->as.each.scope;
      nscope = g->as.each.nscope;
      break;
    case TC_CALL_EQUATION:
      TERM(matched, g->as.equation.left);
      TERM(matched, g->as.equation.right);
      break;
    case TC_CALL_APART:
      TERM(filled, g->as.equation.left);
      TERM(filled, g->as.equation.right);
      break;
    case TC_CALL_GUARD:
      TERM(filled, g->as.test.guard.a);
      TERM(filled, g->as.test.guard.b);
      break;
    case TC_CALL_READ: TERM(matched, g->as.read.pattern); break;
    case TC_CALL_READ_MEMBER:
      TERM(matched, g->as.member.pattern);
      TERM(filled, g->as.member.collection);
      break;
    case TC_CALL_TERM_KIND: TERM(filled, g->as.shape.term); break;
    case TC_CALL_COMPUTE:
      TERM(filled, g->as.compute.input);
      TERM(matched, g->as.compute.output);
      break;
    case TC_CALL_EMPTY:
    case TC_CALL_CUTOFF: break;
    }
    for (size_t k = 0; scope && k < nscope; ++k) {
      if (scope[k].kind != TC_SCOPE_WITH) continue;
      TERM(filled, scope[k].with.input);
      TERM(filled, scope[k].with.output);
    }
  }
  return true;
#undef TERM
}

/* Whether each local has one number of arguments wherever its value is found, and no fewer anywhere else
 * in the inference. The value taken, a function of that many parameters, then solves every later match
 * that another value solves, and the inference asks the same questions and gives the same answer. The
 * premises and the atoms of a command are those of the value taken, as in a rule of the store. */
static bool one_arity(const run *r, size_t rule, tr_ctx *ctx) {
  term_list terms = {0}, filled = {0};
  bool one = rule_terms(r, rule, &terms, &filled), command = r->rules[rule].admission;
  size_t matched = terms.count;
  for (size_t i = 0; one && !command && i < filled.count; ++i)
    PUSH(terms.items, terms.count, terms.capacity, filled.items[i]);
  one = one && tr_terms_one_arity(ctx, terms.items, matched, terms.count);
  free(terms.items);
  free(filled.items);
  return one;
}

/* A term that nests too deeply and a number with too many digits leave this way of the search undecided, and the others
 * go on. */
static bool leaves_others(tr_reason met) { return met == TR_NESTING || met == TR_NUMBER; }

/* Something has met a limit, one of its own that no budget changes, or that of the budget. A term that takes too many
 * steps ends the run, as the end of the budget does, because its steps are not counted. */
static void note_limit(run *r) {
  r->bound = tr_ctx_limit(tr_state_ctx(r->snapshot));
  if (leaves_others(r->bound)) r->undecided = true;
  else r->cut = true;
}

/* Whether a decision of the solver is positive. */
static bool admitted(run *r, tr_verdict verdict) {
  if (verdict == TR_NO_VERDICT) r->undecided = true;
  if (verdict == TR_BUDGET_EXHAUSTED) note_limit(r);
  return verdict == TR_ADMITTED;
}

/* The verdict of a run that has found neither an answer nor that there is none: the limit that it has met, which the
 * context keeps by its name, or nothing. A second search that has used its units has decided nothing. */
static tr_verdict unsettled(const run *r) {
  if (!r->cut && !r->bound) return TR_NO_VERDICT;
  bool budget = !r->bound || (r->cut && leaves_others(r->bound));
  if (budget && r->before) return TR_NO_VERDICT;
  tr_ctx_set_limit(tr_state_ctx(r->snapshot), budget ? TR_BUDGET : r->bound);
  return TR_BUDGET_EXHAUSTED;
}

static bool admit(run *r, frame *f, const tr_firing *step, const tr_firing_ext *ext,
                  tr_result *receipt) {
  tr_firing_ext policy = ext ? *ext : (tr_firing_ext){0};
  if (r->authority) {
    policy.rights = r->authority->rights;
    policy.rights_env = r->authority->rights_env;
  }
  tr_result own = {0};
  if (!receipt) receipt = &own;
  tr_verdict verdict = tr_fire_ext(f->world, step, &policy, receipt);
  /* A later premise may give the unknowns of a copied value other terms than closed ones. */
  if (receipt->copied && verdict == TR_ADMITTED) verdict = TR_NO_VERDICT;
  if (verdict == TR_ADMITTED && receipt->chosen && !r->chosen)
    r->chosen = !one_arity(r, f->rule, tr_state_ctx(f->world));
  return admitted(r, verdict);
}

/* A rigid mismatch discharges an equation without any frame effect.
 * Identity in one term pool reflects structural equality only for the
 * visible closed values of the free algebra. A successful tell still
 * belongs to the frame owner, which commits a new revision. */
static bool free_comparison(const tr_state *world) {
  return tr_state_backend(world) == TR_BACKEND_C &&
         !tr_state_has_theory(world) && !tr_state_pair_eta(world) && !tr_state_eta(world) &&
         !tr_state_rational(world) && !tr_state_bubble_count(world) && !tr_diseq_raw_count(world);
}

static bool closed_rigid(const tr_state *world, tr_term term) {
  tr_ctx *ctx = tr_state_ctx(world);
  uint32_t names;
  return tr_term_is_rigid(ctx, term) && tr_term_closed_scope(ctx, term, &names) && names <= tr_names(world);
}

/* At identical constructors the first differing child suffices if both
 * sides of that child are rigid. Stop at an open operand. In particular
 * neither an unresolved application nor a text capture is a constructor. */
static bool refuted_equation(const tr_state *world, tr_term a, tr_term b) {
  if (a == b) return false;
  tr_ctx *ctx = tr_state_ctx(world);
  if (!a || !b || a > tr_ctx_terms(ctx) || b > tr_ctx_terms(ctx)) return false;
  if (closed_rigid(world, a) && closed_rigid(world, b)) return free_comparison(world);
  if (tr_term_kind(ctx, a) != TR_APP || tr_term_kind(ctx, b) != TR_APP ||
      tr_term_symbol(ctx, a) != tr_term_symbol(ctx, b)) return false;
  const char *name = tr_symbol_name(ctx, tr_term_symbol(ctx, a));
  if (!strcmp(name, "@apply") || !strcmp(name, "@text")) return false;
  uint32_t count = tr_term_arity(ctx, a);
  for (uint32_t i = 0; i < count; ++i) {
    tr_term x = tr_term_arg(ctx, a, i), y = tr_term_arg(ctx, b, i);
    if (!closed_rigid(world, x) || !closed_rigid(world, y)) return false;
    if (x != y) return free_comparison(world);
  }
  return false;
}

static bool tell_equation(run *r, frame *f, tr_term lhs, tr_term rhs) {
  if (lhs == TR_NONE || rhs == TR_NONE) { r->undecided = true; return false; }
  tr_eq eq = {lhs, rhs};
  tr_firing step = {.tells = &eq, .ntells = 1};
  return admit(r, f, &step, NULL, NULL);
}

static bool equalize(run *r, frame *f, tr_term lhs, tr_term rhs) {
  if (lhs == rhs && lhs && closed_rigid(f->world, lhs)) return true;
  return !refuted_equation(f->world, lhs, rhs) && tell_equation(r, f, lhs, rhs);
}

static bool resolve_operand(run *r, const tr_state *state, tr_term *term) {
  tr_ctx *ctx = tr_state_ctx(state);
  if (*term != TR_NONE && *term <= tr_ctx_terms(ctx)) {
    if (!tr_term_is_rigid(ctx, *term) || tr_state_pair_eta(state) || tr_state_has_theory(state)) {
      tr_term value = TR_NONE;
      tr_verdict verdict = tr_resolve_checked(state, *term, &value);
      if (!admitted(r, verdict)) return false;
      *term = value;
    }
    if (*term != TR_NONE) return true;
  }
  r->undecided = true;
  return false;
}

/* A call key contains written-out terms. Never table a partial resolution. */
static bool resolve_closed(run *r, const tr_state *state, tr_term *term, uint32_t *names) {
  if (!resolve_operand(r, state, term)) return false;
  if (tr_term_closed_scope(tr_state_ctx(state), *term, names) && *names <= tr_names(state)) return true;
  r->undecided = true;
  return false;
}

static bool settled(run *r, tr_verdict result) {
  if (result == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (result == TR_NO_VERDICT) r->undecided = true;
  return result == TR_ADMITTED;
}

static bool value_of(run *r, tr_term *term) {
  return !r->views.value_of || settled(r, r->views.value_of(r->views.data, term, &r->work));
}

/* Whether a term can lose its canonical form where the frame instantiates it. */
static bool regroups(const run *r) { return r->views.regroups && *r->views.regroups; }

static bool computed_claim(const run *r, uint32_t mode) {
  return r->views.value_of && mode == r->views.computation;
}

/* The call owns its notion of value. Preserve written operands of
 * prove, including when ordinary modes also have collection patterns. */
static bool canonical_value(run *r, uint32_t mode, tr_term *value) {
  return !regroups(r) || computed_claim(r, mode) || value_of(r, value);
}

/* The value of a premise's operand. */
static bool resolve_value(run *r, const tr_state *state, tr_term *term, uint32_t *names) {
  return resolve_closed(r, state, term, names) && canonical_value(r, UINT32_MAX, term);
}

static tr_term known_parts(run *r, tr_ctx *ctx, TcTermMemo *done, tr_term term) {
  if (!tr_term_has_var(ctx, term)) return canonical_value(r, UINT32_MAX, &term) ? term : TR_NONE;
  uint32_t arity = tr_term_arity(ctx, term);
  tr_term known = arity ? tc_memo_get(done, term) : term;
  if (known || !pay(r)) return known;
  tr_term small[8];
  tr_term *parts = arity <= 8 ? small : resize(NULL, arity, sizeof *parts);
  bool ok = true;
  for (uint32_t i = 0; ok && i < arity; ++i)
    ok = (parts[i] = known_parts(r, ctx, done, tr_term_arg(ctx, term, i))) != TR_NONE;
  if (ok) known = tr_term_kind(ctx, term) == TR_LAM ? tr_lam(ctx, parts[0]) : tr_app(ctx, tr_term_symbol(ctx, term), parts);
  if (parts != small) free(parts);
  if (known) remember(done, term, known);
  return known;
}

/* A pattern with what the frame knows about it: each part without unknowns
 * is a value. Which members of a collection an unknown stands for is open,
 * so this collection stays as it is written. */
static bool known_pattern(run *r, const tr_state *state, uint32_t mode, tr_term *pattern) {
  if (!regroups(r)) return true;
  if (!resolve_operand(r, state, pattern)) return false;
  if (computed_claim(r, mode)) return true;
  TcTermMemo done = {0};
  *pattern = known_parts(r, tr_state_ctx(state), &done, *pattern);
  free(done.slots);
  return *pattern != TR_NONE;
}

/* Whether a value can match this pattern in several ways. */
static bool grouped(run *r, tr_term pattern, bool *whole) {
  *whole = false;
  return regroups(r) && tr_term_has_var(tr_state_ctx(r->snapshot), pattern) &&
         settled(r, r->views.grouped(r->views.data, pattern, whole, &r->work));
}

static void close_producer(const tc_call_producer *producer, void *cursor) {
  if (cursor && producer->close) producer->close(cursor);
}

#include "tcalc_questions.inc"
#include "tcalc_turns.inc"

static bool same_assumption(const tc_assumption *a, const tc_assumption *b) {
  return a->family == b->family && a->judgment == b->judgment && a->input == b->input && a->output == b->output;
}

static uint64_t mix_key(uint64_t key) {
  key = (key ^ (key >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
  key = (key ^ (key >> 27)) * UINT64_C(0x94d049bb133111eb);
  return key ^ (key >> 31);
}

static uint64_t hash_assumption(uint64_t key, const tc_assumption *a) {
  key = mix_key(key ^ ((uint64_t)a->family << 32 | a->judgment));
  return mix_key(key ^ ((uint64_t)a->input << 32 | a->output));
}

/* Application symbols have a fixed arity in this view. The order of
 * two abstractions is the order of their bodies. Do not mix the two
 * frames, even if a symbol happens to have number zero. */
static uint64_t premise_frame(const void *view, uint32_t term, uint32_t *child) {
  const tr_ctx *ctx = view;
  tr_kind kind = tr_term_kind(ctx, term);
  if (kind == TR_LAM) {
    *child = tr_term_arg(ctx, term, 0);
    return 1;
  }
  if (kind != TR_APP || tr_term_arity(ctx, term) != 1) return 0;
  *child = tr_term_arg(ctx, term, 0);
  return UINT64_C(2) + tr_term_symbol(ctx, term);
}

static int premise_order(const tr_ctx *ctx, CettaMamSpines *memo, tr_term a, tr_term b) {
  cetta_mam_cancel_spines(memo, ctx, premise_frame, &a, &b);
  return tc_term_cmp(ctx, a, b);
}

static int assumption_order(const tr_ctx *ctx, CettaMamSpines *memo,
                            const tc_assumption *a, const tc_assumption *b) {
  if (a->family != b->family) return a->family < b->family ? -1 : 1;
  if (a->judgment != b->judgment) return a->judgment < b->judgment ? -1 : 1;
  int inputs = premise_order(ctx, memo, a->input, b->input);
  return inputs ? inputs : premise_order(ctx, memo, a->output, b->output);
}

static int assumption_cmp(const tr_ctx *ctx, const tc_assumption *a, const tc_assumption *b) {
  return assumption_order(ctx, NULL, a, b);
}

/* The place of an assumption in a list of n assumptions in this order. False if it is not there: it would go there. */
static bool find_assumption(const tr_ctx *ctx, CettaMamSpines *memo, const tc_assumption *c,
                            size_t n, const tc_assumption *a, size_t *place) {
  size_t low = 0, high = n;
  /* the last place first: a derivation mostly goes on to larger terms */
  while (low < high) {
    size_t middle = high == n ? n - 1 : low + (high - low) / 2;
    int order = assumption_order(ctx, memo, a, &c[middle]);
    if (!order) { *place = middle; return true; }
    if (order < 0) high = middle; else low = middle + 1;
  }
  *place = low;
  return false;
}

/* Put a list in this order, each assumption once, and count them. */
static size_t canon_context(const tr_ctx *ctx, tc_assumption *c, size_t n) {
  CettaMamSpines memo = {.count = n};
  size_t kept = 0, place;
  for (size_t i = 0; i < n; ++i) {
    tc_assumption a = c[i];
    if (find_assumption(ctx, &memo, c, kept, &a, &place)) continue;
    memmove(c + place + 1, c + place, (kept - place) * sizeof *c);
    c[place] = a;
    ++kept;
  }
  free(memo.slots);
  return kept;
}

/* The names a context needs; false if one of its terms is open. */
static bool context_names(tr_ctx *ctx, const tc_assumption *c, size_t n, uint32_t *names) {
  if (n && !c) return false;
  for (size_t i = 0; i < n; ++i) {
    uint32_t a, b;
    if (!tr_term_closed_scope(ctx, c[i].input, &a) || !tr_term_closed_scope(ctx, c[i].output, &b)) return false;
    if (a > *names) *names = a;
    if (b > *names) *names = b;
  }
  return true;
}

#include "tcalc_contexts.inc"

/* Those of the names that are not names of the state. */
static TcNumberSet opened_names(const run *r, TcNumberSet names) {
  uint32_t base = tr_names(r->snapshot);
  TcNumbers *n = r->contexts->numbers;
  return base ? tc_numbers_without(n, names, tc_numbers_below(n, names, base)) : names;
}

/* Find the names of a question. */
static void record_names(const run *r, request *q) {
  TcNumbers *n = r->contexts->numbers;
  TcNumberSet names = tc_numbers_union(n, q->context->names, tc_names_of(r->contexts->names, q->input));
  names = tc_numbers_union(n, names, q->visible); /* those that its unknowns can have */
  uint32_t count = tc_numbers_count(n, names), end = count ? tc_numbers_at(n, names, count - 1) + 1 : 0;
  if (q->names < end) q->names = end;
  if (q->names < tr_names(r->snapshot)) q->names = tr_names(r->snapshot);
  q->visible = opened_names(r, names);
}

/* The names that a part of an inference can have, beside those of the state:
 * the names of its question, and those that it has opened. */
typedef struct {
  TcNumberSet visible;
  uint32_t first, fresh;
} name_scope;

static bool names_visible(const run *r, tr_term term, name_scope scope) {
  if (!term) return false;
  TcNumbers *n = r->contexts->numbers;
  uint32_t base = tr_names(r->snapshot), known = tc_numbers_gap(n, scope.visible, base);
  if (known == scope.first) known += scope.fresh;
  /* most questions have the names 0, 1, 2, ... and nothing else is opened */
  if (tr_term_names(tr_state_ctx(r->snapshot), term) <= known) return true;
  TcNumberSet others = tc_numbers_without(n, tc_names_of(r->contexts->names, term), scope.visible);
  uint32_t shown = tc_numbers_rank(n, others, base);
  if (scope.fresh) shown += tc_numbers_rank(n, others, scope.first + scope.fresh) - tc_numbers_rank(n, others, scope.first);
  return shown == tc_numbers_count(n, others);
}

static const request *question_of(const frame *f) { return &f->home->requests[f->request]; }

static bool term_visible(const run *r, const frame *f, tr_term term, bool include_fresh) {
  return names_visible(r, term, (name_scope){question_of(f)->visible, f->first_name,
                                             include_fresh ? r->rules[f->rule].fresh : 0});
}

#include "tcalc_frame_values.inc"

/* Whether two assumptions about different terms never speak of the same. */
static bool compares_as_written(const tr_state *state) {
  return !tr_state_eta(state) && !tr_state_pair_eta(state) && !tr_state_has_theory(state) &&
         !tr_state_bubble_count(state);
}

/* Use active equality to match an assumption. Keep the written binder
 * shape in the table key because a rule can observe it. */
static bool assume_matches(run *r, const tr_state *state, tr_state **comparison, tr_term a, tr_term b) {
  if (a == b) return true;
  if (compares_as_written(state)) return false;
  if (!*comparison) *comparison = tr_state_fork_frame(state);
  tr_guard guard = {.kind = TR_G_EQUAL, .a = a, .b = b};
  tr_firing compare = {.guards = &guard, .nguards = 1};
  return admitted(r, tr_admits(*comparison, &compare, NULL));
}

/* The values of the parameters of an inference that have sorts. */
typedef struct {
  tr_term few[16], *items;
  uint32_t count;
} rule_values;

static void free_values(rule_values *values) {
  if (values->items != values->few) free(values->items);
}

/* In place of a number, which is that of a term: no step in this context is formed. */
#define NOTHING_FORMED UINT32_MAX

/* What a context asks of the steps around it, found once for each context of
 * a run: what its outer list asks and what its last assumption does. */
static tr_verdict asked_by_context(run *r, const tc_context *context, size_t *work, uint32_t *asks) {
  const tc_context *known = context;
  uint32_t found;
  while (!(found = tc_memo_get(r->context_asks, known->number)) && known->count) known = known->outer;
  for (; !found || known != context;) {
    if (found == NOTHING_FORMED) return TR_REFUSED;
    if (found) known = outer_at(context, known->count + 1);
    TcFormationStep step = {.context = known, .numbers = r->contexts->numbers, .visible = known->names,
                            .outside = tr_names(r->snapshot)};
    if (known->count) {
      step.asked = &found;
      step.stated = &known->entries[known->count - 1];
      step.nasked = step.nstated = 1;
    }
    uint32_t number = 0;
    tr_verdict status = r->views.asks(r->views.data, &step, work, &number);
    if (status == TR_REFUSED) number = NOTHING_FORMED;
    else if (!number) return status == TR_ADMITTED ? TR_NO_VERDICT : status;
    remember(r->context_asks, known->number, number);
    found = number;
  }
  *asks = found;
  return found == NOTHING_FORMED ? TR_REFUSED : TR_ADMITTED;
}

/* Check the formation of a step whose premises have been checked. `names` are
 * the names under which it cites them, or NULL. `unseen` are the statements of
 * the inference that no step has, without an output where nothing is said
 * about it. What the step asks of those around it goes to `*asks`. */
static tr_verdict check_step(run *r, const request *q, const tc_call_evidence *step, const TcNumberSet *names,
                             const rule_values *values, const tc_assumption *unseen, size_t nunseen, size_t *work,
                             uint32_t *asks) {
  uint32_t few_numbers[16], *asked = few_numbers;
  tc_assumption few_facts[4], *stated = few_facts;
  if (step->nparents >= 16) asked = resize(NULL, step->nparents + 1, sizeof *asked);
  if (nunseen >= 4) stated = resize(NULL, nunseen + 1, sizeof *stated);
  tr_verdict status = asked_by_context(r, q->context, work, &asked[0]);
  for (size_t i = 0; i < step->nparents && status == TR_ADMITTED; ++i) {
    uint32_t cited = note_of(r, step->parents[i]).asks;
    asked[i + 1] = names && names[i] ? tc_names_placed(r->contexts->names, names[i], cited) : cited;
    if (!asked[i + 1]) status = TR_NO_VERDICT;
  }
  if (status == TR_ADMITTED) {
    if (nunseen) memcpy(stated, unseen, nunseen * sizeof *stated);
    stated[nunseen] = (tc_assumption){.judgment = step->judgment, .input = step->input, .output = step->output};
    /* an assumption that is cited as it stands is known from the context */
    const tc_assumption *cited = step->assumed ? &q->ctx[step->assumption - 1] : NULL;
    bool known = cited && cited->input == step->input && cited->output == step->output;
    TcFormationStep part = {.context = q->context, .numbers = r->contexts->numbers, .visible = q->visible,
      .outside = tr_names(r->snapshot), .asked = asked, .nasked = step->nparents + 1,
      .stated = stated, .nstated = nunseen + !known};
    if (values && values->count) {
      part.rule = step->rule;
      part.values = values->items;
      part.nvalues = values->count;
    }
    status = r->views.asks(r->views.data, &part, work, asks);
  }
  if (asked != few_numbers) free(asked);
  if (stated != few_facts) free(stated);
  return status;
}

/* What an inference assumes for a premise and the cited step does not have. With a statement go the bindings made for
 * the same premise, although the step can have them: the names in the statement have their sorts from them. */
static void tell_unseen(tc_contexts *t, TcNumberSet names, TcNumberSet cited, const tc_assumption *made, size_t count,
                        tc_assumption **unseen, size_t *nunseen, size_t *cap) {
  size_t before = *nunseen;
  for (int binding = 0; binding < 2; ++binding) {
    bool all = *nunseen > before;
    for (size_t i = 0; i < count; ++i) {
      if ((made[i].family == TC_CALL_BINDING) != binding) continue;
      uint32_t fact = all ? 0 : renamed_fact(t, names, fact_number(t, &made[i]), false);
      if (!fact || !tc_numbers_has(t->numbers, cited, fact)) PUSH(*unseen, *nunseen, *cap, made[i]);
    }
  }
}

/* The statements of an inference that no step has: an assumption that it made
 * for a premise and that the cited step does not have, what it asks to be
 * absent, and what it assumes for that. */
static tc_assumption *unseen_statements(const run *r, const request *q, const tc_call_evidence *step,
                                        const TcNumberSet *names, size_t *count) {
  tc_contexts *t = r->contexts;
  tc_assumption *facts = NULL;
  size_t n = 0, cap = 0;
  for (size_t i = 0; i < step->nscope_uses; ++i) {
    const tc_call_scope_use *use = &step->scope_uses[i];
    const tc_context *cited = numbered_context(t, note_of(r, step->parents[use->parent]).context);
    tell_unseen(t, names ? names[use->parent] : 0, cited->facts, use->declarations, use->ndecls, &facts, &n, &cap);
  }
  for (size_t i = 0; i < step->nabsences; ++i) {
    const tc_call_absence *absent = &step->absences[i];
    for (size_t j = 0; j < absent->ncontext; ++j)
      if (!tc_numbers_has(t->numbers, q->context->facts, fact_number(t, &absent->context[j])))
        PUSH(facts, n, cap, absent->context[j]);
    tc_assumption question = {.judgment = absent->judgment, .input = absent->input, .output = TR_NONE};
    PUSH(facts, n, cap, question);
  }
  *count = n;
  return facts;
}

/* Whether an answer can stand in a derivation, and what it then asks. One
 * that waits for the sort of a name is kept for a caller who knows it. The
 * outermost question has no caller, and a closed one no names. */
static bool answer_formed(run *r, const request *q, const tc_call_evidence *proof, const TcNumberSet *names,
                          const rule_values *values, bool known, uint32_t *asks) {
  const tc_call_formation *formation = &r->candidates.formation;
  size_t work = r->work;
  tr_verdict status = formation->formed ? formation->formed(proof, &work, formation->data) : TR_ADMITTED;
  if (known) *asks = r->views.asks_nothing;
  else if (status == TR_ADMITTED && r->views.asks) {
    size_t count;
    tc_assumption *unseen = unseen_statements(r, q, proof, names, &count);
    status = check_step(r, q, proof, names, values, unseen, count, &work, asks);
    free(unseen);
  }
  if (work > r->work || status == TR_BUDGET_EXHAUSTED) {
    r->work = 0;
    r->cut = true;
    return false;
  }
  r->work = work;
  if (status == TR_ADMITTED || (status == TR_NO_VERDICT && *asks && q->visible && q != &r->requests[r->root]))
    return true;
  if (status != TR_REFUSED) r->undecided = true;
  return false;
}

static size_t proof_height(const run *r, const tc_call_evidence *proof) {
  size_t height = 0;
  for (size_t i = 0; i < proof->nparents; ++i) {
    size_t h = r->levels[proof->parents[i] - 1].height;
    if (height < h) height = h;
  }
  return height + 1;
}

/* Whether the question needs no other answer than this one. One that waits for
 * the sort of a name does not serve every caller. */
static bool answers_fully(const run *r, const request *q, tr_term output, uint32_t asks) {
  if (q == &r->requests[r->root]) {
    if (r->every_answer || r->candidates.rank) return false;
    if (q->first) return true;
    if (r->candidates.derivations) return false;
    if (r->target) return output == r->target;
  } else if (r->views.asks && asks != (q->sorts == FORMED ? r->views.asks_nothing : tc_memo_get(r->context_asks, q->context->number)))
    return false;
  return q->first || (r->views.nothing && output == r->views.nothing);
}

/* Whether the question has its sorts, its names stand for terms, and nothing in
 * it or in its context waits for a sort that only the steps around it know. */
static bool question_formed(run *r, request *q) {
  if (q->sorts != NOT_LOOKED_AT) return q->sorts == FORMED;
  uint32_t around, asks;
  q->sorts = NOT_FORMED;
  if (!q->context->sorts_of_terms || asked_by_context(r, q->context, &r->work, &around) != TR_ADMITTED) return false;
  tc_assumption asked = {.judgment = q->judgment, .input = q->input, .output = TR_NONE};
  TcFormationStep step = {.context = q->context, .numbers = r->contexts->numbers, .visible = q->visible,
    .outside = tr_names(r->snapshot), .asked = &around, .nasked = 1, .stated = &asked, .nstated = 1};
  if (r->views.asks(r->views.data, &step, &r->work, &asks) != TR_ADMITTED || asks != r->views.asks_nothing) return false;
  q->sorts = FORMED;
  return true;
}

/* Whether a step by this inference to an answer for the question has its
 * sorts, so far as the question and the text of the inference decide it. */
static bool keeps_sorts(run *r, size_t rule, request *q) {
  return r->views.keeps_sorts && r->views.keeps_sorts(r->views.data, rule) && question_formed(r, q);
}

/* Whether the inference of this step asks that something is not assumed or not derivable. */
static bool asks_absence(const run *r, const tc_call_evidence *step) {
  if (step->assumed || step->produced || step->rule == TC_CALL_COMPUTED) return false;
  const tc_call_rule *rule = &r->rules[step->rule];
  for (size_t i = 0; i < rule->ngoals; ++i)
    if (rule->goals[i].kind == TC_CALL_ABSENT || rule->goals[i].kind == TC_CALL_EMPTY) return true;
  return false;
}

/* Whether this step rests on an absence. */
static bool on_absence(const run *r, const tc_call_evidence *step) {
  bool rests = asks_absence(r, step);
  for (size_t i = 0; !rests && i < step->nparents; ++i) rests = note_of(r, step->parents[i]).on_absence;
  return rests;
}

static void free_step(const tc_call_evidence *step) {
  free(step->parents);
  free(step->bindings);
  free(step->scope_uses);
  free(step->reads);
  free(step->member_reads);
  free(step->computations);
  free(step->computation_uses);
  free(step->absences);
}

/* An answer comes to the others, and gets its number. */
static size_t add_note(run *r, answer_note note) {
  PUSH(r->answers, r->nanswers, r->answer_cap, note);
  if (r->nanswers >= OPEN_ANSWER) tc_out_of_memory();
  return r->nanswers;
}

/* A step comes to the report, in this context and with the names under which
 * it cites its parents. Ownership of its arrays passes to the run. */
static void add_step(run *r, tc_call_evidence proof, const tc_context *context, TcNumberSet *names) {
  size_t capacity = r->evidence_cap;
  PUSH(r->result.evidence, r->result.nevidence, r->evidence_cap, proof);
  if (r->evidence_cap != capacity) {
    r->scopes.contexts = resize((void *)r->scopes.contexts, r->evidence_cap, sizeof *r->scopes.contexts);
    r->scopes.names = resize(r->scopes.names, r->evidence_cap, sizeof *r->scopes.names);
  }
  r->scopes.contexts[r->result.nevidence - 1] = context;
  r->scopes.names[r->result.nevidence - 1] = names;
  r->scopes.count = r->result.nevidence;
}

/* The step of an answer that is not among those of the report, or only for itself: see `only_answers`. */
static void leave_step(run *r, const request *q, tc_call_evidence proof, TcNumberSet *names) {
  free(names);
  if (r->waiting || q != &r->requests[r->root]) {
    free_step(&proof);
    return;
  }
  free(proof.parents);
  free(proof.scope_uses);
  proof.parents = NULL;
  proof.scope_uses = NULL;
  proof.nparents = proof.nscope_uses = 0;
  add_step(r, proof, q->context, NULL);
}

/* So many answers of a question are compared one by one with another one. Those behind them are found in a table. */
enum { FEW_ANSWERS = 8 };

/* What an answer asks, where it does not matter. */
#define ANYTHING UINT32_MAX

static uint32_t number_of_request(const run *r, const request *q) { return (uint32_t)(q - r->requests) + 1; }

/* An answer of the question that has this output and asks this, or zero. */
static size_t answer_with(const run *r, const request *q, tr_term output, uint32_t asks) {
  size_t few = q->nanswers < FEW_ANSWERS ? q->nanswers : FEW_ANSWERS;
  for (size_t i = 0; i < few; ++i) {
    answer_note other = note_of(r, q->answers[i]);
    if (other.output == output && (asks == ANYTHING || other.asks == asks)) return q->answers[i];
  }
  return few < q->nanswers ? tc_triple_get(&r->outputs, number_of_request(r, q), output, asks) : 0;
}

static void take_answer(run *r, request *q, size_t answer) {
  PUSH(q->answers, q->nanswers, q->answer_cap, answer);
  if (q->nanswers <= FEW_ANSWERS) return;
  answer_note made = note_of(r, answer);
  uint32_t asks[] = {made.asks, ANYTHING};
  for (size_t i = 0; i < 2; ++i)
    if (!tc_triple_put(&r->outputs, number_of_request(r, q), made.output, asks[i], (uint32_t)answer)) tc_out_of_memory();
}

/* Ownership of the arrays of the proof passes to the run on success. `known`:
 * the step has its sorts and asks nothing. */
static bool record_answer(run *r, request *q, tc_call_evidence proof, TcNumberSet *names, const rule_values *values,
                          bool known, TcNumberSet used_plain, bool used_ok) {
  uint32_t asks = 0;
  if (lacks_terms(r) || !answer_formed(r, q, &proof, names, values, known, &asks)) return false;
  size_t same = answer_with(r, q, proof.output, asks);
  if (same && !r->keeps_steps) {
    free(names);
    free_step(&proof);
    return true;
  }
  size_t answer = add_note(r, (answer_note){proof.output, asks, q->context->number, on_absence(r, &proof), used_plain, used_ok});
  if (used_ok && !r->keeps_steps && !r->whole && !r->candidates.derivations && !r->limit &&
      !r->cut && !r->terms->failed && asks == r->views.asks_nothing &&
      !judgment_depends_whole(r, q->judgment) && proof.output != TR_NONE) {
    bf_put(&r->run_bframes, 65536, (BFrameEntry){
      .judgment = q->judgment, .input = q->input, .named_only = q->context->named_only,
      .output = proof.output, .used_plain = used_plain, .how = kind_of_question(r, q->by_inferences),
      .exact = false, .answered = true, .partial = true});
  }
  size_t capacity = r->evidence_cap;
  if (r->keeps_steps) add_step(r, proof, q->context, names);
  else leave_step(r, q, proof, names);
  if (r->candidates.derivations && r->evidence_cap != capacity)
    r->result.representative = resize(r->result.representative, r->evidence_cap, sizeof(size_t));
  if (r->limit) {
    if (r->evidence_cap != capacity)
      r->levels = resize(r->levels, r->evidence_cap, sizeof *r->levels);
    size_t height = proof_height(r, &proof);
    r->levels[answer - 1] = (answer_level){height, height >= r->limit};
  }
  if (r->candidates.derivations) {
    r->result.representative[answer - 1] = same ? same : answer;
    if (q == &r->requests[r->root])
      PUSH(r->result.answers, r->result.nanswers, r->derivation_cap, answer);
  }
  if (same) return true;
  take_answer(r, q, answer);
  bool enough = answers_fully(r, q, proof.output, asks);
  if (enough) {
    /* Another output can come from an inference that is left, from one that
     * is under way beside the one that ends here, and from a producer. */
    q->partial = q->first && proof.output != r->views.nothing &&
                 (q->next_rule || q->tasks > 1 || proof.produced || q->doubt || r->undecided || r->chosen);
    q->answered = q->ended = true;
    stop_work(r, q);
  }
  for (frame *f = q->waiting; f; f = f->after_there) enqueue(r, f, answer);
  if (enough) dismiss(r, q);
  return true;
}

/* An operation that a solution can change, or one that reads a text. */
static bool special_operation(const tr_ctx *ctx, uint32_t symbol) {
  return tr_own_operation(tr_symbol_name(ctx, symbol));
}

/* The same of the name of an operation in the table. */
static bool plain_operation(const TcTerms *terms, TcTerm name) {
  size_t length;
  const char *bytes = tc_bytes(terms, name, &length);
  return !tr_own_name(bytes, length);
}

static bool simple_value(const tr_ctx *ctx, tr_term t) {
  tr_kind form = tr_term_kind(ctx, t);
  return form == TR_STRING || form == TR_NAME || form == TR_CODE || form == TR_BIGNAT;
}

/* A text, a number, a name of the context, or a value of an ordinary operation. With other values of the unknowns
 * it is still this text, number or name, or a value of this operation. */
static bool settled_form(const tr_ctx *ctx, tr_term t) {
  return simple_value(ctx, t) || (tr_term_kind(ctx, t) == TR_APP && !special_operation(ctx, tr_term_symbol(ctx, t)));
}

/* So many places of a conclusion are compared with a question. Terms that agree there count as terms that can be equal. */
enum { COMPARED_PLACES = 65536 };

/* Two places with different operations or simple values: no values of the unknowns make the terms equal. This is so
 * where terms are only compared, not computed (free_comparison). Equal closed parts are one term: nothing in them is
 * compared, and two closed terms are told apart on one way down. */
static bool operations_differ(run *r, tr_term conclusion, tr_term question) {
  const tr_ctx *ctx = tr_state_ctx(r->snapshot);
  size_t waiting = 0, left = COMPARED_PLACES;
  for (;;) {
    if (conclusion != question && settled_form(ctx, conclusion) && settled_form(ctx, question)) {
      if (tr_term_kind(ctx, conclusion) != TR_APP || tr_term_kind(ctx, question) != TR_APP) return true;
      uint32_t n = tr_term_arity(ctx, conclusion);
      if (tr_term_symbol(ctx, conclusion) != tr_term_symbol(ctx, question) || n != tr_term_arity(ctx, question)) return true;
      if (!--left) return false;
      if (waiting + n > r->place_cap) {
        r->place_cap = 2 * (waiting + n);
        r->places = resize(r->places, r->place_cap, sizeof *r->places);
      }
      while (n--) {
        r->places[waiting].conclusion = tr_term_arg(ctx, conclusion, n);
        r->places[waiting++].question = tr_term_arg(ctx, question, n);
      }
    }
    if (!waiting) return false;
    conclusion = r->places[--waiting].conclusion;
    question = r->places[waiting].question;
  }
}

#include "tcalc_dependencies.inc"
#include "tcalc_kept.inc"

static bool judgment_depends_whole(run *r, uint32_t judgment) {
  return dependency_of(r, judgment).whole;
}

static inline bool bfm_may_have_plain(const run *r, uint32_t j) {
  if (j < r->index->judgments && r->index->of[j].assumable) return true;
  const tc_contexts *t = r->contexts;
  if (j < 256) return (t->plain_j_mask[j >> 6] >> (j & 63)) & 1;
  return t->plain_j_high;
}

static inline void bfm_add_pair(BFrameMask *m, uint32_t j, tr_term in) {
  uint64_t h = ((uint64_t)j * UINT64_C(0x9e3779b97f4a7c15)) ^ ((uint64_t)in * UINT64_C(0xbf58476d1ce4e5b9));
  h ^= h >> 30;
  h *= UINT64_C(0x94d049bb133111eb);
  h ^= h >> 31;
  uint32_t b1 = (uint32_t)(h & 255u), b2 = (uint32_t)((h >> 8) & 255u), b3 = (uint32_t)((h >> 16) & 255u);
  m->bloom[b1 >> 6] |= UINT64_C(1) << (b1 & 63);
  m->bloom[b2 >> 6] |= UINT64_C(1) << (b2 & 63);
  m->bloom[b3 >> 6] |= UINT64_C(1) << (b3 & 63);
}

static inline bool bfm_has_pair(const BFrameMask *m, uint32_t j, tr_term in) {
  if (j < 256 ? ((m->whole_j[j >> 6] >> (j & 63)) & 1) : m->whole_high) return true;
  uint64_t h = ((uint64_t)j * UINT64_C(0x9e3779b97f4a7c15)) ^ ((uint64_t)in * UINT64_C(0xbf58476d1ce4e5b9));
  h ^= h >> 30;
  h *= UINT64_C(0x94d049bb133111eb);
  h ^= h >> 31;
  uint32_t b1 = (uint32_t)(h & 255u), b2 = (uint32_t)((h >> 8) & 255u), b3 = (uint32_t)((h >> 16) & 255u);
  return ((m->bloom[b1 >> 6] >> (b1 & 63)) & 1) &&
         ((m->bloom[b2 >> 6] >> (b2 & 63)) & 1) &&
         ((m->bloom[b3 >> 6] >> (b3 & 63)) & 1);
}

static inline void bfm_add_whole(BFrameMask *m, uint32_t j) {
  if (j < 256) m->whole_j[j >> 6] |= UINT64_C(1) << (j & 63);
  else m->whole_high = true;
}

static inline void bfm_merge(BFrameMask *dst, const BFrameMask *src) {
  for (int i = 0; i < 4; ++i) {
    dst->bloom[i] |= src->bloom[i];
    dst->whole_j[i] |= src->whole_j[i];
  }
  dst->whole_high |= src->whole_high;
}

static inline bool bfm_mask_nonempty(const BFrameMask *m) {
  return (m->bloom[0] | m->bloom[1] | m->bloom[2] | m->bloom[3] |
          m->whole_j[0] | m->whole_j[1] | m->whole_j[2] | m->whole_j[3]) != 0 || m->whole_high;
}

static bool bfm_ctx_matches_exact(const tc_contexts *t, const tc_context *ctx, const BFrameEntry *e) {
  if (!tc_numbers_within(t->numbers, e->used_plain, ctx->plain_facts)) return false;
  if (ctx->plain_facts == e->used_plain || !bfm_mask_nonempty(&e->asked)) return true;
  /* A read of the extra facts need not intern a set in the context table. */
  for (TcNumbersWalk w = tc_numbers_walk(ctx->plain_facts); tc_numbers_step(t->numbers, &w);) {
    for (; w.bits; w.bits &= w.bits - 1) {
      uint32_t fid = w.word * 64 + tc_low_bit(w.bits);
      if (e->used_plain && tc_numbers_has(t->numbers, e->used_plain, fid)) continue;
      const tc_assumption *a = numbered_context(t, fid)->entries;
      if (bfm_has_pair(&e->asked, a->judgment, a->input)) return false;
    }
  }
  return true;
}

static inline size_t bf_bucket(const BFrameTable *tb, uint32_t j, tr_term in, uint32_t nc, uint8_t how) {
  uint32_t mixed = (in * UINT32_C(0x9e3779b1) ^ j << 4 ^ (how & 7u)) * UINT32_C(0x85ebca77) ^ nc * UINT32_C(0xc2b2ae3d);
  return ((size_t)(mixed ^ (mixed >> 15)) & tb->mask) * BFRAME_WAY;
}

static bool bf_init(BFrameTable *tb, size_t buckets) {
  if (tb->slots) return true;
  tb->slots = tc_memory_zero(buckets * BFRAME_WAY, sizeof *tb->slots);
  if (!tb->slots) return false;
  tb->mask = buckets - 1;
  tb->used = 0;
  return true;
}

static void bf_free(BFrameTable *tb) {
  free(tb->slots);
  *tb = (BFrameTable){0};
}

static void bf_insert_raw(BFrameTable *tb, BFrameEntry e) {
  size_t base = bf_bucket(tb, e.judgment, e.input, e.named_only, e.how);
  size_t free_i = BFRAME_WAY, non_exact_i = BFRAME_WAY;
  for (size_t i = 0; i < BFRAME_WAY; ++i) {
    BFrameEntry *s = &tb->slots[base + i];
    if (!s->input) {
      if (free_i == BFRAME_WAY) free_i = i;
      continue;
    }
    if (s->judgment == e.judgment && s->input == e.input && s->named_only == e.named_only &&
        (s->how & 7u) == (e.how & 7u) && s->used_plain == e.used_plain) {
      if (e.exact || !s->exact) *s = e;
      return;
    }
    if (!s->exact && non_exact_i == BFRAME_WAY) non_exact_i = i;
  }
  if (free_i < BFRAME_WAY) {
    tb->slots[base + free_i] = e;
    tb->used++;
    return;
  }
  size_t victim = (non_exact_i < BFRAME_WAY && e.exact) ? non_exact_i : (tb->rr++ & (BFRAME_WAY - 1));
  tb->slots[base + victim] = e;
}

static void bf_put(BFrameTable *tb, size_t max_buckets, BFrameEntry e) {
  if (!tb->slots) {
    size_t start = max_buckets < 64 ? max_buckets : 64;
    if (!bf_init(tb, start)) return;
  } else if (tb->used >= (tb->mask + 1) * 2 && (tb->mask + 1) < max_buckets) {
    size_t new_b = (tb->mask + 1) * 2;
    if (new_b > max_buckets) new_b = max_buckets;
    BFrameTable grown = {0};
    if (bf_init(&grown, new_b)) {
      size_t old_n = (tb->mask + 1) * BFRAME_WAY;
      for (size_t i = 0; i < old_n; ++i)
        if (tb->slots[i].input) bf_insert_raw(&grown, tb->slots[i]);
      free(tb->slots);
      *tb = grown;
    }
  }
  bf_insert_raw(tb, e);
}

static const BFrameEntry *bf_find(const tc_contexts *t, const BFrameTable *tb, uint32_t j, tr_term in,
                                  const tc_context *ctx, uint8_t how, bool allow_law2, tr_term only_output,
                                  bool *matched_exact) {
  if (!tb->slots) return NULL;
  size_t base = bf_bucket(tb, j, in, ctx->named_only, how);
  const BFrameEntry *law2 = NULL;
  for (size_t i = 0; i < BFRAME_WAY; ++i) {
    const BFrameEntry *s = &tb->slots[base + i];
    if (s->input != in || s->judgment != j || s->named_only != ctx->named_only || (s->how & 7u) != (how & 7u)) continue;
    if (s->exact && bfm_ctx_matches_exact(t, ctx, s)) {
      *matched_exact = true;
      return s;
    }
    if (allow_law2 && !law2 && s->output != TR_NONE &&
        (!only_output || s->output == only_output) &&
        tc_numbers_within(t->numbers, s->used_plain, ctx->plain_facts))
      law2 = s;
  }
  if (law2) {
    *matched_exact = false;
    return law2;
  }
  return NULL;
}

/* Whether terms with different operations at one place are different. */
static bool only_compares(const run *r) {
  return free_comparison(r->snapshot) && !regroups(r);
}

/* The first inference behind this place that can answer a question, in the
 * order of the program. Places count from one, and zero is before all of them
 * and behind the last. */
static size_t next_rule(run *r, uint32_t judgment, tr_term input, const tc_context *context, size_t after) {
  const TcInferenceIndex *x = rule_index(r);
  if (!only_compares(r)) input = TR_NONE;
  while ((after = tc_conclusions_next(x->conclusions, judgment, input, after))) {
    const tc_call_rule *rule = &r->rules[after - 1];
    if ((!input || !operations_differ(r, rule->input, input)) && !ends_at_once(r, context, rule, TR_NONE)) return after;
  }
  return 0;
}

/* Locate an exact assumption in `c[0..n)`. Try canonical `context_fact_cmp`
 * binary search first (O(log n) for contexts built by `context_of_facts`), then
 * fall back to an exact scan for contexts in scope-introduction or caller order. */
static bool find_context_assumption(const tr_ctx *ctx, const tc_assumption *c, size_t n,
                                    const tc_assumption *a, size_t *place) {
  size_t low = 0, high = n;
  while (low < high) {
    size_t middle = high == n ? n - 1 : low + (high - low) / 2;
    int order = context_fact_cmp(ctx, NULL, a, &c[middle]);
    if (!order) { *place = middle; return true; }
    if (order < 0) high = middle; else low = middle + 1;
  }
  for (size_t i = 0; i < n; ++i)
    if (same_assumption(&c[i], a) || !assumption_cmp(ctx, &c[i], a)) {
      *place = i;
      return true;
    }
  return false;
}

/* The places of the assumptions about the judgment of a question that can
 * answer it, in the order of their terms. An assumption speaks of values, and
 * `value` is that of the input. The caller frees the list. */
static size_t *answering_places(const run *r, const request *q, tr_term value, const tr_state *state,
                                size_t *count) {
  tc_contexts *t = r->contexts;
  tr_ctx *ctx = tr_state_ctx(state);
  size_t *places = NULL, n = 0, cap = 0, place;
  *count = 0;
  if (!tc_numbers_has(t->numbers, q->context->judgments, q->judgment)) return NULL;
  if (compares_as_written(state)) {
    index_facts(t);
    TcNumberSet facts = tc_numbers_common(t->numbers, q->context->facts,
                                          tc_memo_get(&t->answering, question_key(q->judgment, value)));
    for (uint32_t i = 0, k = tc_numbers_count(t->numbers, facts); i < k; ++i) {
      uint32_t number = tc_numbers_at(t->numbers, facts, i);
      const tc_assumption *entry = numbered_context(t, number)->entries;
      bool found = r->own_names
          ? find_context_assumption(ctx, q->ctx, q->nctx, entry, &place)
          : find_assumption(ctx, NULL, q->ctx, q->nctx, entry, &place);
      if (!found) continue;
      PUSH(places, n, cap, place);
    }
  } else {
    for (size_t i = 0; i < q->nctx; ++i)
      if (q->ctx[i].judgment == q->judgment) PUSH(places, n, cap, i);
  }
  for (size_t i = 1; i < n; ++i) {
    size_t at = i;
    place = places[i];
    for (; at && assumption_cmp(ctx, &q->ctx[place], &q->ctx[places[at - 1]]) < 0; --at) places[at] = places[at - 1];
    places[at] = place;
  }
  *count = n;
  return places;
}

/* Whether the question is answered without an inference, or found to have no answer. The answer is the only one, so it
 * does not matter how the inference that asks has come here. */
static bool compute_answer(run *r, request *q) {
  if (q->by_inferences || !computes_under(r, q->judgment, q->context)) return false;
  tr_term output;
  tr_verdict found = r->views.computed(r->views.data, q->judgment, q->input, &r->work, &output);
  if (found == TR_NO_VERDICT) return false;
  if (found == TR_BUDGET_EXHAUSTED) note_limit(r);
  q->next_rule = 0;
  bool chosen = r->chosen;
  if (found == TR_ADMITTED && (r->candidates.derivations || !answer_with(r, q, output, ANYTHING))) {
    r->chosen = false;
    record_answer(r, q, (tc_call_evidence){.rule = TC_CALL_COMPUTED, .input = q->input, .output = output, .context = q->ctx,
                                           .ncontext = q->nctx, .judgment = q->judgment}, NULL, NULL, q->sorts == FORMED, 0, true);
    r->chosen = chosen;
  }
  return true;
}

static void answer_by_assumptions(run *r, size_t id);

/* Open a question, or open it once more after it was stopped. A boundary
 * question already has its callers when a shallower route brings it within the
 * observed height. The assumptions come before the inferences. */
static void open_request(run *r, size_t id, const tr_state *state) {
  request *at = &r->requests[id];
  const tc_assumption *own = at->ctx;
  bool outside = r->undecided;
  r->undecided = false;
  at->open = true;
  at->next_rule = next_rule(r, at->judgment, at->input, at->context, 0);
  tr_state *comparison = NULL;
  tr_term value = at->input; /* a claim is written as its proof counts its places */
  size_t nplaces = 0, *places = NULL;
  if (at->goal) {
    answer_by_assumptions(r, id);
    at = &r->requests[id];
  } else {
    if (at->nctx && computed_claim(r, at->judgment)) value_of(r, &value);
    places = answering_places(r, at, value, state, &nplaces);
  }
  for (size_t p = 0; p < nplaces && !r->cut && !at->ended; ++p) {
    size_t i = places[p];
    if (!assume_matches(r, state, &comparison, own[i].input, value)) continue;
    if (!r->candidates.derivations && answer_with(r, at, own[i].output, ANYTHING)) continue;
    tc_call_evidence proof = {.rule = TC_CALL_ASSUMED, .input = at->input, .output = own[i].output,
      .assumed = true, .context = own, .ncontext = at->nctx, .judgment = at->judgment, .family = own[i].family,
      .assumption = i + 1};
    uint32_t fn = fact_number(r->contexts, &own[i]);
    TcNumberSet uplain = tc_numbers_has(r->contexts->numbers, at->context->plain_facts, fn)
                             ? tc_numbers_add(r->contexts->numbers, 0, fn) : 0;
    record_answer(r, at, proof, NULL, NULL, at->sorts == FORMED, uplain, true);
    for (size_t l = p + 1; at->ended && at->first && !at->partial && l < nplaces; ++l) {
      size_t j = places[l];
      at->partial = own[j].output != own[i].output && assume_matches(r, state, &comparison, own[j].input, value);
    }
  }
  free(places);
  tr_state_free(comparison);
  if (!at->ended && (at->goal || !compute_answer(r, at)) && start_next(r, id)) {
    if (!at->first) while (start_next(r, id)) {}
    else if (at->next_rule) PUSH(r->choices, r->nchoices, r->choice_cap, id);
  }
  at->ended |= !at->tasks && !r->limit;
  at->doubt |= r->undecided;
  r->undecided = outside;
}

/* A question that was stopped goes on when it is asked again. */
static size_t known_request(run *r, size_t id, const tr_state *state) {
  const request *q = &r->requests[id];
  if (!q->open && !q->ended && !r->limit) open_request(r, id, state);
  return id;
}

/* What an operand is to the calculus. It reads the sort of a fresh name and
 * the annotation of a question to its computation itself. */
typedef enum { PLAIN_OPERAND, SORT_OPERAND, QUESTION_OPERAND } operand_role;

static operand_role input_role(const run *r, uint32_t judgment) {
  return judgment == r->views.computation ? QUESTION_OPERAND : PLAIN_OPERAND;
}

static bool sorts_written(run *r, operand_role role, tr_term pattern, tr_term *value) {
  if (role == PLAIN_OPERAND || !r->views.sorts) return true;
  tr_verdict result = r->views.sorts(r->views.data, role == QUESTION_OPERAND, pattern, value);
  if (result == TR_NO_VERDICT) r->undecided = true;
  return result == TR_ADMITTED;
}

#include "tcalc_stack.inc"

/* A question that is not in the queue takes its place in the table. */
static size_t add_request(run *r, request q, size_t depth) {
  q.ctx = q.context->entries;
  q.nctx = q.context->count;
  if (!r->own_names && q.nctx) {
    /* a derivation that is printed has them in the order of their terms */
    tc_assumption *own = resize(NULL, q.nctx, sizeof *own);
    memcpy(own, q.ctx, q.nctx * sizeof *own);
    canon_context(tr_state_ctx(r->snapshot), own, q.nctx);
    q.ctx = own;
    PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, own);
  }
  q.depth = depth;
  q.first |= !q.goal && r->views.first && r->views.first(r->views.data, q.judgment);
  record_names(r, &q);
  size_t id = r->nrequests;
  PUSH(r->requests, r->nrequests, r->request_cap, q);
  if (r->nrequests >= BY_STACK) tc_out_of_memory();
  index_question(r, (uint32_t)r->nrequests);
  return id;
}

static size_t open_new_request(run *r, const tr_state *state, request q, size_t depth) {
  size_t id = add_request(r, q, depth);
  if (r->limit && depth >= r->limit) r->boundary = true;
  else open_request(r, id, state);
  return id;
}

/* A call is its judgment, its input and the assumptions in scope: an answer
 * found under one context is not one under another (Contexts.lean,
 * ScopedControls.unkeyed_memo_unsound). Of the context only counts which
 * assumptions it has. Depth determines when a question opens. It is never part
 * of the key. */
static size_t request_at(run *r, const tr_state *state, request q, size_t depth) {
  uint32_t known, ended = ended_on_stack(r, &q, &known);
  if (ended) return bring_to_queue(r, ended);
  return known ? known_request(r, known - 1, state) : open_new_request(r, state, q, depth);
}

/* A proof of height h has children of height < h. Bound both directions:
 * expanding an unseen question consumes an edge from the root, and
 * sending a new answer to a parent adds an edge above its proof.
 *
 * A shared question can later be reached by a shorter route. A shared
 * answer can later have a shorter proof. At a quiet frontier relax these
 * two bounds on the existing edges. Only crossing the boundary starts
 * work, once per question or answer. All alternative proofs are retained
 * for the independent choice at each citation. */
static bool refine_frontier(run *r) {
  bool changed = false;
  r->boundary = false;
  for (size_t i = 0; i < r->result.nevidence; ++i) {
    if (!pay(r)) return false;
    size_t height = proof_height(r, &r->result.evidence[i]);
    answer_level *best = &r->levels[r->result.representative[i] - 1];
    if (height < best->height) {
      best->height = height;
      changed = true;
    }
  }
  for (size_t i = 0; i < r->nrequests; ++i) {
    request *q = &r->requests[i];
    if (!q->waiting) continue;
    size_t before = q->depth;
    for (const frame *f = q->waiting; f; f = f->after_there) {
      if (!pay(r)) return false;
      size_t depth = 1 + r->requests[f->request].depth;
      if (depth < q->depth) q->depth = depth;
    }
    if (q->depth >= r->limit) r->boundary = true;
    if (q->depth < before) {
      changed = true;
      if (before >= r->limit) open_request(r, i, comparing_state(r, q->waiting));
    }
    for (size_t j = 0; j < q->nanswers; ++j) {
      if (!pay(r)) return false;
      size_t id = q->answers[j];
      answer_level *level = &r->levels[id - 1];
      if (!level->held) continue;
      if (level->height >= r->limit) { r->boundary = true; continue; }
      level->held = false;
      for (frame *f = q->waiting; f; f = f->after_there) enqueue(r, f, id);
      changed = true;
    }
  }
  if (!changed && r->boundary) r->requests[r->root].doubt = true;
  return changed;
}

static bool resolved_local(run *r, frame *f, uint32_t i, tr_term *out) {
  if (!f->world && !on_a_branch(r, f, i)) {
    *out = f->locals[i];
    return *out != TR_NONE;
  }
  if (!open_world(r, f)) return false;
  tr_term value;
  uint32_t names;
  if (!admitted(r, tr_resolve_checked(f->world, f->locals[i], &value))) return false;
  if (!value || !tr_term_closed_scope(tr_state_ctx(f->world), value, &names) ||
      names > tr_names(f->world) || !term_visible(r, f, value, true)) return false;
  *out = value;
  return true;
}

/* The parameters of the inference with their values. False if one of them is
 * not determined, or if they are not of their sorts. That is checked with
 * the rest of the step where the run has a view for it. */
static bool parameters_formed(run *r, frame *f, rule_values *values) {
  const tc_call_rule *rule = &r->rules[f->rule];
  values->items = values->few;
  values->count = 0;
  if (!rule->check_parameters) return true;
  uint32_t n = rule->parameters;
  if (!n || n > rule->locals) { r->undecided = true; return false; }
  if (n > sizeof values->few / sizeof *values->few) values->items = resize(NULL, n, sizeof *values->items);
  values->count = n;
  for (uint32_t i = 0; i < n; ++i) {
    if (!resolved_local(r, f, i, &values->items[i])) { r->undecided = true; return false; }
    if (!canonical_value(r, UINT32_MAX, &values->items[i])) return false;
  }
  tr_verdict result = TR_ADMITTED;
  if (!r->views.asks) {
    const request *q = &r->requests[f->request];
    size_t work = r->work;
    result = rule->check_parameters(rule->parameter_data, f->rule, q->ctx, q->nctx, values->items, n, &work);
    if (work > r->work) result = TR_NO_VERDICT;
    else r->work = work;
  }
  return settled(r, result);
}

static bool close_parents(run *r, frame *f);
static void give_away_arrays(frame *f);

/* The question has this answer. False if that is none. */
static bool publish(run *r, frame *f, tr_term output) {
  request *q = &r->requests[f->request];
  uint32_t names;
  if (!tr_term_closed_scope(tr_state_ctx(r->snapshot), output, &names)) { r->undecided = true; return false; }
  if (names > q->names || !term_visible(r, f, output, false)) return false;
  for (size_t i = 0; f->world && i < f->nbindings; ++i)
    if (!resolve_closed(r, f->world, &f->bindings[i].value, &names)) return false;
  for (size_t i = 0; f->world && i < f->nabsences; ++i)
    if (!resolve_closed(r, f->world, &f->absences[i].input, &names)) return false;
  bool formed = f->formed && keeps_sorts(r, f->rule, &r->requests[f->request]);
  for (uint32_t i = 0; formed && i < r->rules[f->rule].parameters; ++i) formed = f->locals[i] != TR_NONE;
  rule_values values = {.items = values.few};
  if ((!formed && !parameters_formed(r, f, &values)) || !close_parents(r, f)) {
    free_values(&values);
    return false;
  }
  q = &r->requests[f->request];

  tc_call_evidence proof = {.rule = f->rule, .input = q->input, .output = output,
    .parents = f->parents, .nparents = f->nparents, .reads = f->reads, .nreads = f->nreads,
    .computations = f->computations, .ncomputations = f->ncomputations, .context = q->ctx, .ncontext = q->nctx,
    .judgment = q->judgment, .first_name = f->first_name, .nfresh = r->rules[f->rule].fresh,
    .scope_uses = f->scope_uses, .nscope_uses = f->nscope_uses, .computation_uses = f->computation_uses,
    .absences = f->absences, .nabsences = f->nabsences,
    .member_reads = f->member_reads, .nmember_reads = f->nmember_reads,
    .bindings = f->bindings, .nbindings = f->nbindings};
  if (f->rule + r->views.lines >= r->nrules && values.count) {
    /* a line is cited with the values of all its names */
    free(proof.bindings);
    proof.nbindings = values.count;
    proof.bindings = resize(NULL, values.count, sizeof *proof.bindings);
    for (uint32_t i = 0; i < values.count; ++i) proof.bindings[i] = (tc_call_binding){i, values.items[i]};
    f->bindings = proof.bindings;
    f->nbindings = f->binding_cap = proof.nbindings;
  }
  bool recorded = record_answer(r, q, proof, f->parent_names, &values, formed, f->used_plain,
                                f->used_ok && !r->rules[f->rule].producer);
  free_values(&values);
  if (recorded) give_away_arrays(f);
  return recorded;
}

/* The arrays of the frame belong to the run. */
static void give_away_arrays(frame *f) {
  f->bindings = NULL;
  f->parents = NULL;
  f->parent_names = NULL;
  f->scope_uses = NULL;
  f->reads = NULL;
  f->member_reads = NULL;
  f->computations = NULL;
  f->computation_uses = NULL;
  f->absences = NULL;
}

static bool producer_rule(const tc_call_rule *rule) {
  return rule->producer && rule->producer->next && rule->producer->close &&
         (!rule->producer->ncalls || rule->producer->calls) &&
         !rule->locals && !rule->parameters && !rule->check_parameters && !rule->fresh && !rule->input && !rule->output &&
         !rule->ngoals && !rule->admission && !rule->ntakes && !rule->nmap_makes;
}

static bool record_end(run *r, size_t asked, tc_call_evidence proof, tr_term claim);

#include "tcalc_subqueries.inc"

/* Run the provider of the operation `name` on the input, a value: its own value, with the computation's
 * witness recorded in the frame. False when it gives none. */
static bool provide(run *r, frame *f, const char *name, tr_term input, tr_term *out) {
  const tc_call_provider *provider = NULL;
  for (size_t i = 0; i < r->nproviders; ++i) {
    if (!r->providers[i].name || !name || strcmp(r->providers[i].name, name)) continue;
    if (provider) { r->undecided = true; return false; }
    provider = &r->providers[i];
  }
  uint32_t names;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (!provider || !provider->run || !term_visible(r, f, input, true)) {
    r->undecided = true;
    return false;
  }
  tr_term value = TR_NONE, witness = TR_NONE;
  size_t remaining = r->work;
  tr_verdict verdict = provider->run(comparing_state(r, f), input, &value, &witness, &remaining, r->authority,
                                     provider->data);
  if (remaining > r->work) { r->undecided = true; return false; }
  r->work = remaining;
  if (!settled(r, verdict) || (value && !value_of(r, &value))) return false;
  if (!tr_term_closed_scope(ctx, value, &names) || !term_visible(r, f, value, true) ||
      !tr_term_closed_scope(ctx, witness, &names) || !term_visible(r, f, witness, true)) {
    r->undecided = true;
    return false;
  }
  if (!f->computation_uses)
    f->computation_uses = resize(NULL, r->rules[f->rule].ngoals + 1, sizeof *f->computation_uses);
  f->computation_uses[f->ncomputations] = (tc_call_computation){
    f->next, (size_t)(provider - r->providers), input, value};
  f->computations[f->ncomputations++] = witness;
  *out = value;
  return true;
}

/* The members of the collection as a tuple (TCalcSpec.Sets.members): a variadic term's arguments
 * and a spine's elements walked here, a set's canonical members from the "set-of" provider.
 * TR_NONE when it has no members of the carrier's shape (the goal is refused), or when the run
 * cannot decide them (undecided is set). */
static tr_term carrier_members(run *r, frame *f, const tc_carrier *c, tr_term coll) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  /* a set's canonical term, walked as the variadic term it is */
  const tc_carrier canonical = {TC_CARRIER_ARGS, "set", NULL};
  if (c->kind == TC_CARRIER_SET) {
    tr_term value = TR_NONE;
    if (!provide(r, f, "set-of", tr_app(ctx, tr_symbol(ctx, "arguments", 1), &coll), &value)) return TR_NONE;
    /* the provider gives (arguments S), S the canonical set: a value of another shape is the provider's
     * fault, not the carrier's, and the run has no verdict */
    if (tr_term_kind(ctx, value) != TR_APP || tr_term_arity(ctx, value) != 1 ||
        strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, value)), "arguments")) {
      r->undecided = true;
      return TR_NONE;
    }
    coll = tr_term_arg(ctx, value, 0);
    if (tr_term_kind(ctx, coll) != TR_APP || strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, coll)), "set")) {
      r->undecided = true;
      return TR_NONE;
    }
    c = &canonical;
  }
  if (c->kind == TC_CARRIER_ARGS) {
    if (!c->head) { r->undecided = true; return TR_NONE; }
    bool written = tr_term_kind(ctx, coll) == TR_APP && !strcmp(tr_symbol_name(ctx, tr_term_symbol(ctx, coll)), c->head);
    uint32_t n = written ? tr_term_arity(ctx, coll) : 0;
    if (!written && !(r->views.alone && settled(r, r->views.alone(r->views.data, c->head, coll, &n)))) return TR_NONE;
    tr_term *ms = resize(NULL, (size_t)n + 1, sizeof *ms);
    for (uint32_t i = 0; i < n; ++i) ms[i] = written ? tr_term_arg(ctx, coll, i) : coll;
    tr_term out = tr_app(ctx, tr_symbol(ctx, "arguments", n), ms);
    free(ms);
    return out;
  }
  if (c->kind != TC_CARRIER_SPINE || !c->head || !c->nil) { r->undecided = true; return TR_NONE; }
  /* a spine is walked a unit of work per element, so a long spine that ends wrong is bounded too */
  tr_term *ms = NULL;
  size_t n = 0, cap = 0;
  for (;;) {
    if (!pay(r)) { free(ms); return TR_NONE; }
    bool app = tr_term_kind(ctx, coll) == TR_APP;
    const char *h = app ? tr_symbol_name(ctx, tr_term_symbol(ctx, coll)) : NULL;
    uint32_t arity = app ? tr_term_arity(ctx, coll) : 0;
    if (app && arity == 0 && !strcmp(h, c->nil)) break;
    if (!app || arity != 2 || strcmp(h, c->head) || n == UINT32_MAX) { free(ms); return TR_NONE; }
    PUSH(ms, n, cap, tr_term_arg(ctx, coll, 0));
    coll = tr_term_arg(ctx, coll, 1);
  }
  tr_term out = tr_app(ctx, tr_symbol(ctx, "arguments", (uint32_t)n), ms);
  free(ms);
  return out;
}

/* All parts of a request are scoped operands, including the values
 * placed in local assumptions. Solve against a checked operand when
 * available, then re-open the original template before comparison. */
static bool same_value(run *r, tr_term a, tr_term b) {
  return a == b || (value_of(r, &a) && value_of(r, &b) && a == b);
}

/* Follow a pattern into a written term as far as the pattern has unknowns.
 * The written form decides which part of a collection an unknown takes, and
 * the unknown takes the value of that part. */
static tr_term written_parts(run *r, tr_ctx *ctx, tr_term pattern, tr_term written) {
  uint32_t arity = tr_term_arity(ctx, written), names;
  if (pattern == written || !arity || !pay(r)) return written;
  if (tr_term_closed_scope(ctx, pattern, &names)) return same_value(r, pattern, written) ? pattern : written;
  tr_kind kind = tr_term_kind(ctx, written);
  if (tr_term_kind(ctx, pattern) != kind || tr_term_arity(ctx, pattern) != arity ||
      (kind == TR_APP && tr_term_symbol(ctx, pattern) != tr_term_symbol(ctx, written))) {
    tr_term value = written;
    return value_of(r, &value) ? value : written;
  }
  if (kind == TR_LAM)
    return tr_lam(ctx, written_parts(r, ctx, tr_term_arg(ctx, pattern, 0), tr_term_arg(ctx, written, 0)));
  tr_term *parts = resize(NULL, arity, sizeof *parts);
  for (uint32_t i = 0; i < arity; ++i)
    parts[i] = written_parts(r, ctx, tr_term_arg(ctx, pattern, i), tr_term_arg(ctx, written, i));
  tr_term result = tr_app(ctx, tr_term_symbol(ctx, written), parts);
  free(parts);
  return result;
}

/* The step that an inference cites for a premise, with its input and output
 * under the names of the inference. Those of its context are under `names`. */
typedef struct {
  tc_call_evidence step;
  const tc_context *context;
  TcNumberSet names;
} citation;

/* A context is a set. Its order cannot identify the declarations in a
 * rule. Only a sole surviving fact of the right family is unambiguous. */
static const tc_assumption *cited_fact(run *r, const citation *child, const tc_scope *changes, size_t i, size_t count) {
  const tc_assumption *pattern = &changes[i].with;
  for (size_t j = i + 1; j < count; ++j) {
    if (changes[j].kind != TC_SCOPE_RESET) continue;
    if (changes[j].nfamilies && !changes[j].families) return NULL;
    for (size_t k = 0; k < changes[j].nfamilies; ++k)
      if (!pay(r) || changes[j].families[k] == pattern->family) return NULL;
  }
  tc_contexts *t = r->contexts;
  index_facts(t);
  TcNumberSet facts = tc_numbers_common(t->numbers, child->context->facts, pattern->family == TC_CALL_BINDING ?
                                        t->bindings : tc_memo_get(&t->of_family, pattern->family));
  if (tc_numbers_count(t->numbers, facts) != 1) return NULL;
  const tc_assumption *found = numbered_context(t, tc_numbers_at(t->numbers, facts, 0))->entries;
  return found->judgment == pattern->judgment ? found : NULL;
}

/* The place of an operand in the premise that a step cites: its input, or
 * with changes of its context the input or the output of the one at `at`. */
typedef struct {
  const citation *child;
  const tc_scope *changes;
  size_t at, count;
  bool output;
} cited_place;

static tr_term cited_operand(run *r, cited_place place) {
  if (!place.child) return TR_NONE;
  if (!place.changes) return place.child->step.input;
  const tc_assumption *fact = cited_fact(r, place.child, place.changes, place.at, place.count);
  return !fact ? TR_NONE :
    renamed_term(r->contexts, place.child->names, place.output ? fact->output : fact->input, true);
}

static bool premise_operand(run *r, frame *f, uint32_t mode, operand_role role, tr_term pattern, cited_place place,
                            tr_term *missing, tr_term *value, uint32_t *names) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  tr_term cited = TR_NONE;
  TcClosedAnswer known = fill_values(r, f, pattern, value);
  if (known == TC_CLOSED_OPEN && !f->world && place.child && role == PLAIN_OPERAND && !r->views.written) {
    /* the operand of the step gives what is missing */
    cited = cited_operand(r, place);
    if (cited && !term_visible(r, f, cited, true)) return false;
    if (cited) known = match_values(r, f, pattern, cited);
    *value = cited;
  }
  known = or_world(r, f, known);
  if (known == TC_CLOSED_NO) return false;
  if (known == TC_CLOSED_YES) *names = tr_term_names(ctx, *value);
  else {
    *value = open_term(r, f, pattern);
    if (!resolve_operand(r, f->world, value)) return false;
    if (!tr_term_closed_scope(ctx, *value, names)) {
      if (!cited) cited = cited_operand(r, place);
      if (!cited) {
        if (missing) *missing = *value;
        r->undecided = true;
        return false;
      }
      if (!sorts_written(r, role, *value, &cited) || !term_visible(r, f, cited, true) ||
          !equalize(r, f, *value, r->views.written ? written_parts(r, ctx, *value, cited) : cited)) return false;
      *value = open_term(r, f, pattern);
      if (!resolve_closed(r, f->world, value, names)) return false;
    }
  }
  if (!canonical_value(r, mode, value) || !sorts_written(r, role, TR_NONE, value)) return false;
  if (*names > inference_names(r, f) || !term_visible(r, f, *value, true)) {
    r->undecided = true;
    return false;
  }
  return true;
}

/* The assumptions that the (with ...) changes of a premise add to the context of the caller, in their order. */
static bool premise_changes(run *r, frame *f, const citation *cited, tr_term *missing,
                            const tc_scope *changes, size_t count, tc_assumption *added, size_t *nadded) {
  uint32_t names;
  *nadded = 0;
  for (size_t i = 0; i < count; ++i) {
    const tc_scope *change = &changes[i];
    if (change->kind != TC_SCOPE_WITH) {
      if (change->kind == TC_SCOPE_RESET && (!change->nfamilies || change->families)) continue;
      /* a change of no kind changes nothing that can be read */
      r->undecided = true;
      return false;
    }
    tc_assumption a = change->with;
    operand_role given = a.family == TC_CALL_BINDING ? PLAIN_OPERAND : input_role(r, a.judgment);
    operand_role result = a.family == TC_CALL_BINDING ? SORT_OPERAND : PLAIN_OPERAND;
    /* An unresolved local and a definite mismatch with the cited context
     * stay different here. */
    if (!premise_operand(r, f, a.judgment, given, change->with.input, (cited_place){cited, changes, i, count, false},
                         missing, &a.input, &names) ||
        !premise_operand(r, f, a.judgment, result, change->with.output, (cited_place){cited, changes, i, count, true},
                         missing, &a.output, &names) ||
        (computed_claim(r, a.judgment) && !value_of(r, &a.input))) return false;
    added[(*nadded)++] = a;
  }
  return true;
}

/* The question of a premise: its input, and these assumptions. */
static bool premise_question(run *r, frame *f, uint32_t judgment, tr_term input_template,
                             const citation *cited, tr_term *missing,
                             const tc_scope *changes, size_t count,
                             tr_term *input, tc_assumption *added, size_t *nadded) {
  uint32_t names;
  return premise_operand(r, f, judgment, input_role(r, judgment), input_template, (cited_place){.child = cited},
                         missing, input, &names) &&
         premise_changes(r, f, cited, missing, changes, count, added, nadded);
}

/* Room for the changes of a premise, which are few. */
enum { FEW_CHANGES = 8 };

static bool changes_given(run *r, const tc_scope *changes, size_t count) {
  if (!count || changes) return true;
  r->undecided = true;
  return false;
}

/* The question of a premise. If the caller gives a place for the names under
 * which its answers are read, it gets names of its own. */
static bool open_premise(run *r, frame *f, uint32_t judgment, tr_term input_template, tr_term *missing,
                         const tc_scope *changes, size_t count, request *child, TcNumberSet *reached,
                         tc_assumption **declarations, size_t *ndecls) {
  if (!changes_given(r, changes, count)) return false;
  tc_contexts *t = r->contexts;
  tc_assumption *added = count ? resize(NULL, count, sizeof *added) : NULL;
  size_t nadded;
  *child = (request){.judgment = judgment};
  if (!premise_question(r, f, judgment, input_template, NULL, missing, changes, count, &child->input, added, &nadded)) {
    free(added);
    return false;
  }
  TcNumberSet facts = changed_facts(t, r->requests[f->request].context->facts, changes, count, added);
  if (reached) {
    own_context own = own_question(r, judgment, &child->input, facts);
    child->input = read_term(t, child->input);
    child->context = own.context;
    *reached = own.names;
  } else child->context = r->own_names
      ? scoped_context(t, r->requests[f->request].context, changes, count, added)
      : context_of_facts(t, facts);
  if (!declarations || !nadded) {
    free(added);
    added = NULL;
  }
  if (declarations) {
    *declarations = added;
    *ndecls = nadded;
  }
  return true;
}

/* Select one unresolved local of this operand. Traversal is iterative
 * and charged, including edges of a shared subterm. */
typedef struct { tr_term value, parent; uint32_t field; } open_field;

static open_field missing_field(run *r, const frame *f, tr_term operand) {
  tr_ctx *ctx = tr_state_ctx(f->world);
  open_field *todo = NULL, found = {0};
  size_t count = 0, capacity = 0;
  PUSH(todo, count, capacity, ((open_field){.value = operand}));
  while (count && pay(r)) {
    open_field part = todo[--count];
    tr_term t = part.value;
    if (tr_term_kind(ctx, t) == TR_VAR) {
      uint32_t v = tr_term_index(ctx, t);
      if (v >= tr_vars(r->snapshot) && v < tr_vars(f->world) && !tr_bound(f->world, v)) {
        found = part;
        break;
      }
    } else if (!tr_term_is_rigid(ctx, t)) {
      for (uint32_t i = tr_term_arity(ctx, t); i && pay(r); --i)
        PUSH(todo, count, capacity, ((open_field){tr_term_arg(ctx, t, i - 1), t, i - 1}));
    }
  }
  free(todo);
  return found;
}

static tr_term missing_variable(run *r, const frame *f, tr_term operand) {
  return missing_field(r, f, operand).value;
}

/* An explicit instance can close a pattern before it is matched. What it
 * knows is then compared with the value. */
static bool match_value(run *r, frame *f, uint32_t mode, tr_term pattern, tr_term value) {
  TcClosedAnswer matched = or_world(r, f, match_values(r, f, pattern, value));
  if (matched != TC_CLOSED_OPEN) return matched == TC_CLOSED_YES;
  tr_term known = open_term(r, f, pattern);
  return known_pattern(r, f->world, mode, &known) && equalize(r, f, known, value);
}

/* The pattern of a premise in a derivation. What it reads, computes or
 * equates does not show which members an unknown takes: one choice can
 * miss while another one holds. */
static bool replayed_pattern(run *r, const frame *f, tr_term *pattern) {
  bool whole;
  *pattern = open_term(r, f, *pattern);
  if (!known_pattern(r, f->world, UINT32_MAX, pattern)) return false;
  if (grouped(r, *pattern, &whole)) r->chosen = true;
  return true;
}

static bool match_replayed(run *r, frame *f, tr_term pattern, tr_term value) {
  TcClosedAnswer matched = or_world(r, f, match_values(r, f, pattern, value));
  if (matched != TC_CLOSED_OPEN) return matched == TC_CLOSED_YES;
  return replayed_pattern(r, f, &pattern) && equalize(r, f, pattern, value);
}

/* The same for a term of a derivation. The claims of proofs stand in a rule
 * as they are written there. */
static bool match_stated(run *r, frame *f, uint32_t mode, tr_term pattern, tr_term stated) {
  if (!r->views.written) {
    if (mode < r->views.computation) return match_replayed(r, f, pattern, stated);
    if (match_values(r, f, pattern, stated) == TC_CLOSED_YES) return true;
  }
  /* two claims that are written in different ways can have one value */
  if (!open_world(r, f)) return false;
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term open = open_term(r, f, pattern);
  uint32_t names;
  if (!resolve_operand(r, f->world, &open)) return false;
  if (!tr_term_closed_scope(ctx, open, &names))
    return equalize(r, f, open, r->views.written ? written_parts(r, ctx, open, stated) : stated);
  return open == stated || (value_of(r, &open) && value_of(r, &stated) && equalize(r, f, open, stated));
}

static bool match_conclusion(run *r, frame *f) {
  return match_value(r, f, r->rules[f->rule].judgment, r->rules[f->rule].input, r->requests[f->request].input);
}

/* A closed abstraction may describe a value in the request's scope.
 * The argument vector is exactly the visible incoming names. Neither
 * the names of sibling frames nor those opened by this rule occur. */
static tr_term apply_to_context(run *r, const frame *f, tr_term value) {
  const TcNumbers *n = r->contexts->numbers;
  TcNumberSet visible = r->requests[f->request].visible;
  tr_ctx *ctx = tr_state_ctx(f->world);
  for (uint32_t i = 0; i < tc_numbers_count(n, visible); ++i) {
    if (!pay(r) || tr_term_kind(ctx, value) != TR_LAM) return TR_NONE;
    tr_term argument = tr_name(ctx, tc_numbers_at(n, visible, i));
    value = tr_beta_reduce(ctx, value, &argument, 1);
    if (!value) return TR_NONE;
  }
  return value;
}

/* A premise may be asked for the value of one of its inputs. Its
 * variables precede the rule's locals and have no local binding slot. */
static uint32_t choice_local(const run *r, const frame *f, tr_term variable) {
  uint32_t index = tr_term_index(tr_state_ctx(f->world), variable);
  uint32_t first = first_local(r, f);
  return index < first ? UINT32_MAX : index - first;
}

/* A finite suggestion is visited before the grammar stream. A gap at
 * a single index consumes one turn, with later indices still pending. */
static bool candidate(run *r, work_item *choice, size_t hints, tr_term *value) {
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  size_t index = choice->answer;
  if (choice->cover) {
    size_t work = r->work;
    tr_verdict status = choice->cover->member(choice->cover, ctx, index, &work, value);
    if (work > r->work || status == TR_BUDGET_EXHAUSTED) {
      r->cut = true;
      r->work = 0;
      return false;
    }
    r->work = work;
    uint32_t names;
    return status == TR_ADMITTED && *value && *value <= tr_ctx_terms(ctx) &&
           tr_term_closed_scope(ctx, *value, &names) && !names;
  }
  if (index < hints) {
    *value = tr_term_arg(ctx, r->candidates.values, (uint32_t)index);
    return true;
  }
  if (!enumerating(r) || index == SIZE_MAX || (r->candidates.rank && index - hints >= r->candidates.rank)) return false;
  size_t work = r->work;
  tr_verdict supplied;
  if (r->arguments.at) {
    const frame *caller = choice->caller;
    const tc_call_rule *rule = &r->rules[caller->rule];
    uint32_t local = choice_local(r, caller, choice->variable);
    /* Both an unresolved premise and a non-pattern conclusion can
     * request a field. Its prefix belongs to this suspended frame. */
    supplied = TR_ADMITTED;
    if (index == hints && !choice->apply_to_context && rule->check_parameters &&
        local < rule->parameters && caller->locals[local] == choice->variable)
      supplied = r->arguments.domain(r->candidate_data, caller->rule, caller->world,
                                     caller->locals, local, &work, &choice->domain);
    if (supplied == TR_ADMITTED)
      supplied = r->arguments.at(r->candidate_data, index - hints, choice->domain,
                                 r->requests[caller->request].visible != 0, &work, value);
  } else supplied = r->candidate_at(index - hints, &work, value, r->candidate_data);
  if (work > r->work || supplied == TR_BUDGET_EXHAUSTED) {
    r->cut = true;
    r->work = 0;
    return false;
  }
  r->work = work;
  if (supplied == TR_REFUSED) { *value = TR_NONE; return true; }
  uint32_t names;
  if (supplied != TR_ADMITTED || !*value || *value > tr_ctx_terms(ctx) ||
      !tr_term_closed_scope(ctx, *value, &names) || names) return false;
  for (uint32_t i = 0; i < hints; ++i) {
    if (!pay(r)) return false;
    if (tr_term_arg(ctx, r->candidates.values, i) == *value) {
      *value = TR_NONE;
      break;
    }
  }
  return true;
}

/* Keep the search for arguments separate from the consequences of
 * existing answers. After each finite wave of ordinary work, advance
 * one stream, then put its continuation behind the other streams. */
static void propose_later(run *r, work_item choice) {
  if (enumerating(r)) {
    if (r->next_proposal == r->nproposals) r->frontier = r->npending;
    PUSH(r->proposals, r->nproposals, r->proposal_cap, choice);
  } else push_item(r, choice);
}

static bool target_answered(const run *r) {
  if (!r->target || r->candidates.rank) return false;
  const request *q = &r->requests[r->root];
  for (size_t j = 0; j < q->nanswers; ++j)
    if (note_of(r, q->answers[j]).output == r->target) return true;
  return false;
}

/* The next value of the stream, or TR_NONE for a place of it that has none. An abstraction is offered as it is, and
 * then as what it is at the names of the question. False at the end. */
static bool next_value(run *r, work_item *item, size_t hints, tr_term *value) {
  if (!candidate(r, item, hints, value)) return false;
  if (*value && !item->apply_to_context && tr_term_kind(tr_state_ctx(item->caller->world), *value) == TR_LAM &&
      r->requests[item->caller->request].visible) {
    item->apply_to_context = true;
    return true;
  }
  if (*value && item->apply_to_context) {
    *value = apply_to_context(r, item->caller, *value);
    if (*value && !canonical_value(r, UINT32_MAX, value)) *value = TR_NONE;
  }
  item->apply_to_context = false;
  ++item->answer;
  return true;
}

/* Preserve the entire suspended frame. A turn tries one alternative
 * and returns to the ordinary queue at the same premise. */
static void try_value(run *r, work_item item) {
  tr_ctx *ctx = tr_state_ctx(item.caller->world);
  size_t hints = r->candidates.values ? tr_term_arity(ctx, r->candidates.values) : 0;
  if (target_answered(r)) { /* what is under way can add derivations of it */
    free(item.tried);
    drop_frame(r, item.caller);
    return;
  }
  tr_term value = TR_NONE;
  if (item.alternatives) {
    value = tr_term_arg(ctx, item.alternatives, (uint32_t)item.answer++);
  } else if (!next_value(r, &item, hints, &value)) {
    free(item.tried);
    r->undecided = true;
    drop_frame(r, item.caller);
    return;
  }
  /* Different grammar spellings and applications of abstractions
   * can propose the same operand. One choice per value in this
   * stream retains distinct inference and premise occurrences. */
  if (value && r->candidates.derivations && !item.cover) {
    for (size_t j = 0; j < item.ntried; ++j) {
      if (!pay(r) || item.tried[j] == value) { value = TR_NONE; break; }
    }
    if (value) PUSH(item.tried, item.ntried, item.tried_cap, value);
  }
  frame *branch;
  if (item.cover ? item.answer < item.cover->count :
      item.alternatives ? item.answer < tr_term_arity(ctx, item.alternatives) :
                          item.answer < hints || enumerating(r)) {
    if (!value) { propose_later(r, item); return; }
    branch = copy_frame(r, item.caller);
    propose_later(r, item);
  } else {
    free(item.tried);
    branch = item.caller;
  }
  uint32_t local = choice_local(r, branch, item.variable);
  bool input = local == UINT32_MAX && item.kind == TRY_VALUE &&
               tr_term_index(ctx, item.variable) >= tr_vars(r->snapshot);
  bool own = local < r->rules[branch->rule].locals && branch->locals[local] == item.variable;
  if (value && (input || own || item.alternatives) && equalize(r, branch, item.variable, value)) {
    /* The open answer carries the instantiation of its inputs. Only the
     * rule's own choices belong in the explicit local bindings. */
    if (own) note_local(branch, local, value);
    if (item.kind == TRY_PARAMETER) {
      if (local + 1 < r->rules[branch->rule].parameters) {
        propose_later(r, (work_item){.kind = TRY_PARAMETER, .caller = branch, .variable = branch->locals[local + 1]});
        return;
      }
      if (!match_conclusion(r, branch)) { drop_frame(r, branch); return; }
    }
    push_item(r, (work_item){.kind = CONTINUE_RULE, .caller = branch});
  } else drop_frame(r, branch);
}

/* Keep the question open. A successful instance need not be the only
 * one, and exhausting the offered values cannot establish absence. */
static void propose_operand(run *r, frame *f, tr_term variable, TcTerm domain) {
  r->undecided = true;
  propose_later(r, (work_item){.kind = TRY_VALUE, .caller = f, .variable = variable, .domain = domain});
}

/* A missing operand can resume this very goal from an offered value. */
static bool supply_operand(run *r, frame *f, tr_term missing) {
  if (!missing || r->cut || (!r->candidates.values && !enumerating(r)) || r->rules[f->rule].admission) return false;
  tr_term variable = missing_variable(r, f, missing);
  if (!variable) return false;
  propose_operand(r, f, variable, 0);
  return true;
}

/* Resume the same premise for every inhabitant. Do not mix a closed
 * domain with names introduced by the context, an explicit sequence
 * of hints, a counted prefix, or first-answer selection. */
static bool cover_operand(run *r, frame *f, tr_term missing) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (!r->views.cover || !missing || r->cut || rule->admission || !rule->check_parameters ||
      r->candidates.values || r->candidates.rank || r->views.first || !f->world ||
      r->requests[f->request].visible || tr_names(f->world) || rule->fresh) return false;
  tr_term variable = missing_variable(r, f, missing);
  if (!variable) return false;
  uint32_t local = tr_term_index(tr_state_ctx(f->world), variable) - tr_vars(r->snapshot);
  if (local >= rule->parameters || f->locals[local] != variable) return false;
  const TcArgumentCover *cover = r->views.cover(r->views.data, f->rule, f->world,
                                                f->locals, local, &r->work);
  if (!cover) return false;
  if (!cover->count) drop_frame(r, f);
  else propose_later(r, (work_item){.kind = TRY_VALUE, .caller = f, .variable = variable, .cover = cover});
  return true;
}

/* A guard may use a variable through an earlier binding. Its status
 * must depend on the resolved operand, independently of whether a caller
 * supplied a term stream. A failed search is never a proof of absence. */
static bool ground_operand(run *r, frame *f, tr_term operand, tr_term *missing) {
  if (!operand) return true;
  uint32_t names;
  if (resolve_closed(r, f->world, &operand, &names))
    return names <= inference_names(r, f) && term_visible(r, f, operand, true);
  if (!r->cut && missing) *missing = operand;
  return false;
}

static bool apart(run *r, frame *f, tr_eq pair, tr_term *missing) {
  tr_term left, right;
  uint32_t names;
  if (!premise_operand(r, f, UINT32_MAX, PLAIN_OPERAND, pair.left, (cited_place){0}, missing, &left, &names) ||
      !premise_operand(r, f, UINT32_MAX, PLAIN_OPERAND, pair.right, (cited_place){0}, missing, &right, &names) ||
      left == right) return false;
  if (!r->views.apart) return true;
  tr_verdict stable = r->views.apart(r->views.data, left, right, &r->work);
  if (stable == TR_BUDGET_EXHAUSTED) r->cut = true;
  if (stable == TR_NO_VERDICT) r->undecided = true;
  return stable == TR_ADMITTED;
}

/* The premise checks values fixed by the rule instance. The constraint
 * frame's universal test on an unbound local has a different meaning.
 * Use the same readiness and visibility checks during proof replay. */
static bool check_guard(run *r, frame *f, const tc_call_goal *goal, tr_term *missing) {
  tr_guard guard = goal->as.test.guard;
  bool values = guard.kind == TR_G_EQUAL || guard.kind == TR_G_DIFFERENT ||
                guard.kind == TR_G_LESS || guard.kind == TR_G_LE || guard.kind == TR_G_KIND;
  if (r->reader && !values) { r->undecided = true; return false; }
  if (guard.kind == TR_G_EQUAL || guard.kind == TR_G_DIFFERENT) {
    tr_term a, b;
    TcClosedAnswer same = fill_values(r, f, guard.a, &a) == TC_CLOSED_YES && fill_values(r, f, guard.b, &b) == TC_CLOSED_YES ?
                          tc_closed_same(r->closed, a, b) : TC_CLOSED_OPEN;
    if (same != TC_CLOSED_OPEN) return (guard.kind == TR_G_EQUAL) == (same == TC_CLOSED_YES);
  }
  if (!open_world(r, f)) return false;
  tr_term *operands[] = {&guard.a, &guard.b};
  for (size_t i = 0; i < 2; ++i) {
    if (!*operands[i]) continue;
    tr_term term = open_term(r, f, *operands[i]);
    if (!term) { r->undecided = true; return false; }
    *operands[i] = term;
    if (values) {
      uint32_t names;
      if (!resolve_value(r, f->world, &term, &names)) {
        if (missing && !r->cut) *missing = term;
        return false;
      }
      if (!term_visible(r, f, term, true)) { r->undecided = true; return false; }
      if (regroups(r)) *operands[i] = term;
    }
  }
  tr_firing step = {.guards = &guard, .nguards = 1};
  tr_firing_ext ext = {.guards = &goal->as.test.ext};
  return admit(r, f, &step, &ext, NULL);
}

/* Whether the inferences alone answer what this goal asks. */
static bool left_to_inferences(run *r, frame *f, const tc_call_goal *g) {
  if (r->requests[f->request].by_inferences) return true;
  bool each = g->kind == TC_CALL_EACH;
  uint32_t judgment = each ? g->as.each.judgment : g->as.call.judgment;
  tr_term expected = each ? g->as.each.output : g->as.call.output;
  if (!expected || !r->views.computes || !r->views.computes(r->views.data, judgment, TR_NONE)) return false;
  if (!has_no_world(r, f)) return !open_world(r, f) || expects_more(r, judgment, expected, NULL, f);
  TcClosedPlace place = values_of(r, f);
  return expects_more(r, judgment, expected, &place, NULL);
}

/* A run of its own finds out whether the question has an answer. The frame waits for it. */
static void open_probe(run *r, frame *f, request question) {
  run *probe = resize(NULL, 1, sizeof *probe);
  *probe = (run){.parent = r, .views = r->views, .snapshot = r->snapshot, .terms = r->terms, .authority = r->authority,
    .reader = r->reader, .skip = r->skip,
    .rules = r->rules, .nrules = r->nrules, .providers = r->providers, .nproviders = r->nproviders,
    .work = r->work, .root_level = r->root_level, .next_name = r->next_name, .waiting = f,
    .contexts = r->contexts, .context_asks = r->context_asks, .index = r->index, .closed = r->closed,
    .whole = r->whole, .by_itself = r->by_itself, .own_names = r->own_names, .candidates.formation = r->candidates.formation, .keeps_steps = r->index->reads_proofs};
  probe->root = question.goal ? open_new_request(probe, r->snapshot, question, 0) :
                                request_at(probe, comparing_state(r, f), question, 0);
  r->probe = probe;
}

typedef enum { CONDITION_FAILS, CONDITION_HOLDS, CONDITION_WAITS, CONDITION_KNOWN, CONDITION_ASKED } conditions;

/* Decide a goal that asks no question. If one of its terms has unknowns it does not hold, and `*missing` is this one. */
static bool decide_condition(run *r, frame *f, const tc_call_goal *g, tr_term *missing) {
  tr_term term;
  switch (g->kind) {
  case TC_CALL_APART: return apart(r, f, g->as.equation, missing);
  case TC_CALL_GUARD: return check_guard(r, f, g, missing);
  default:
    if (operand_value(r, f, UINT32_MAX, g->as.shape.term, &term))
      return tr_term_kind(tr_state_ctx(r->snapshot), term) == g->as.shape.kind;
    if (missing) *missing = term;
    return false;
  }
}

static bool ask(run *r, frame *f, uint32_t judgment, tr_term input_template, tr_term output_template,
                const tc_scope *scopes, size_t nscope, bool absent);

#include "tcalc_unknowns.inc"

/* Ask `judgment` of the input in the caller's context changed by the scope, (with ...) and
 * (reset ...); the frame waits for the answers. What it expects of the output counts only where the input has
 * unknowns. */
static bool ask(run *r, frame *f, uint32_t judgment, tr_term input_template, tr_term output_template,
                const tc_scope *scopes, size_t nscope, bool absent) {
  request child;
  tc_assumption *declared = NULL;
  size_t ndecls = 0;
  tr_term missing = TR_NONE;
  f->reached = 0;
  f->sought = TR_NONE;
  bool earlier = r->undecided;
  if (!open_premise(r, f, judgment, input_template, &missing, scopes, nscope, &child,
                    r->own_names && !absent ? &f->reached : NULL, absent ? NULL : &declared, &ndecls)) {
    if (absent) return false;
    /* Searching an input backwards can generate an unbounded family of
     * contexts. A supplied-only pass must keep this branch inconclusive.
     * finish_or_repeat clears views.first and reopens the full search. */
    if (missing && supplied_first(r)) { r->undecided = true; return false; }
    if (!nscope && cover_operand(r, f, missing)) {
      /* No other part of the call was attempted. This open input
       * now has an exhaustive continuation, including an empty one. */
      r->undecided = earlier;
      return true;
    }
    if (missing && !r->cut && asks_with_unknowns(r, judgment)) {
      /* Opening a recursive premise can generate the entire relation
       * under successively larger hypotheses. For a closed goal with an
       * assignment stream, keep such choices on the fair proposal queue.
       * In a fixed context leave the pattern intact for tabled search. */
      if (!question_of(f)->goal && r->target && enumerating(r) && judgment < r->index->judgments &&
          r->index->of[judgment].grows_context &&
          tc_numbers_has(r->index->numbers, r->index->of[judgment].calls, question_of(f)->judgment))
        return supply_operand(r, f, missing);
      r->undecided = earlier;
      bool asked, waits = ask_with_unknowns(r, f, judgment, input_template, output_template, scopes, nscope, &asked);
      if (asked) return waits;
      /* A directed relation cannot in general be searched backwards.
       * Its unknown source can still have a finite declared domain.
       * Resume the same premise for every inhabitant of that domain. */
      if (!r->cut && judgment == r->views.computation && split_operand(r, f, missing)) {
        r->undecided = earlier;
        return true;
      }
    }
    return supply_operand(r, f, missing);
  }
  if (f->formed) child.sorts = FORMED;
  child.by_inferences = left_to_inferences(r, f, &r->rules[f->rule].goals[f->next]);
  if (absent) {
    if (!descends(r, r->requests[f->request].judgment, judgment)) {
      if (!r->cut) r->undecided = true;
      return false;
    }
    open_probe(r, f, child);
    return true;
  }
  if (declared) PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, declared);
  f->waiting_scope = (tc_call_scope_use){.parent = f->nparents, .declarations = declared, .ndecls = ndecls};
  uint32_t known, ended = ended_on_stack(r, &child, &known);
  if (ended) return await_ended(r, f, ended);
  size_t depth = r->limit ? r->requests[f->request].depth + 1 : 0;
  return await(r, f, known ? known_request(r, known - 1, comparing_state(r, f)) :
                             open_new_request(r, comparing_state(r, f), child, depth));
}

static bool several_ways(run *r, frame *f, match m);

/* Match a pattern of the inference with a value, that of `m`. It can take the frame. */
static bool take_value(run *r, frame *f, tr_term pattern, match m, bool *taken) {
  *taken = false;
  TcClosedAnswer matched = or_world(r, f, match_values(r, f, pattern, m.value));
  if (matched != TC_CLOSED_OPEN) return matched == TC_CLOSED_YES;
  m.pattern = open_term(r, f, pattern);
  if (!known_pattern(r, f->world, m.mode, &m.pattern)) return false;
  if (several_ways(r, f, m)) return *taken = true;
  return equalize(r, f, m.pattern, m.value);
}

/* Equate two sides. A collection that waits for an unknown takes its members
 * from the other side, which can take the frame. If that side is open as well,
 * one solution stands for others, and a miss refutes nothing. */
static bool equate(run *r, frame *f, const tc_call_goal *g, bool *taken) {
  TcClosedAnswer equal = or_world(r, f, equal_values(r, f, g->as.equation));
  if (equal != TC_CLOSED_OPEN) return equal == TC_CLOSED_YES;
  tr_ctx *ctx = tr_state_ctx(f->world);
  tr_term side[] = {open_term(r, f, g->as.equation.left), open_term(r, f, g->as.equation.right)};
  bool open = false, exact = true;
  for (int i = 0; i < 2; ++i) if (!known_pattern(r, f->world, UINT32_MAX, &side[i])) return false;
  for (int i = 0; i < 2; ++i) {
    tr_term other = side[1 - i];
    uint32_t names;
    if (tr_term_closed_scope(ctx, other, &names)) {
      if (several_ways(r, f, (match){.pattern = side[i], .value = other, .mode = UINT32_MAX})) return *taken = true;
    } else {
      bool whole, waits = grouped(r, side[i], &whole);
      open |= waits;
      exact &= !waits || tr_term_kind(ctx, other) == TR_VAR;
    }
  }
  bool solved = equalize(r, f, side[0], side[1]);
  if (open && !(solved && exact)) r->undecided = true;
  return solved;
}

static bool forward(run *r, frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (rule->ngoals && !rule->goals) { r->undecided = true; return false; }
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  if (f->resume) {
    f->next = f->resume - 1;
    f->resume = 0;
  }
  if (f->later) {
    conditions met = meet_conditions(r, f);
    if (met != CONDITION_KNOWN) return met == CONDITION_ASKED;
  }
  for (; f->next < rule->ngoals; ++f->next) {
    const tc_call_goal *g = &rule->goals[f->next];
    if (!pay(r)) return false;
    conditions ahead = can_wait(r, f, g) ? condition_ahead(r, f, g) : CONDITION_KNOWN;
    if (ahead == CONDITION_FAILS) return false;
    if (ahead == CONDITION_WAITS) put_off(r, f, f->next);
    if (ahead != CONDITION_KNOWN) continue;
    switch (g->kind) {
    case TC_CALL_PREMISE:
    case TC_CALL_ABSENT:
      return ask(r, f, g->as.call.judgment, g->as.call.input, g->as.call.output, g->as.call.scope, g->as.call.nscope,
                 g->kind == TC_CALL_ABSENT);
    case TC_CALL_EACH: {
      uint32_t m = g->as.each.member;
      if (m >= rule->locals) { r->undecided = true; return false; }
      if (f->each_list == TR_NONE) {
        tr_term coll;
        if (!operand_value(r, f, UINT32_MAX, g->as.each.collection, &coll)) return supply_operand(r, f, coll);
        if (!term_visible(r, f, coll, true)) { r->undecided = true; return false; }
        tr_term list = carrier_members(r, f, &g->as.each.carrier, coll);
        if (list == TR_NONE) return false;
        f->each_collection = coll;
        f->each_list = list;
        f->each_at = 0;
        f->each_saved = f->locals[m];
      }
      if (f->each_at == tr_term_arity(ctx, f->each_list)) {
        /* the member local is the goal's own: unbound again after it */
        f->locals[m] = f->each_saved;
        f->each_list = TR_NONE;
        break;
      }
      f->locals[m] = tr_term_arg(ctx, f->each_list, f->each_at);
      return ask(r, f, g->as.each.judgment, g->as.each.input, g->as.each.output, g->as.each.scope, g->as.each.nscope,
                 false);
    }
    case TC_CALL_EQUATION: {
      bool earlier = r->undecided, taken = false;
      r->undecided = false;
      bool solved = equate(r, f, g, &taken);
      bool pending = r->undecided;
      r->undecided |= earlier;
      if (taken) return true;
      if (!solved && pending && !r->cut && f->world) {
        tr_term a = open_term(r, f, g->as.equation.left);
        tr_term b = open_term(r, f, g->as.equation.right);
        tr_term missing = TR_NONE;
        if (!ground_operand(r, f, a, &missing) || !ground_operand(r, f, b, &missing))
          return supply_operand(r, f, missing);
      }
      if (!solved) return false;
      break;
    }
    case TC_CALL_APART:
    case TC_CALL_GUARD:
    case TC_CALL_TERM_KIND: {
      tr_term missing = TR_NONE;
      if (!decide_condition(r, f, g, &missing)) return supply_operand(r, f, missing);
      break;
    }
    case TC_CALL_READ_MEMBER:
    case TC_CALL_READ: {
      bool member = g->kind == TC_CALL_READ_MEMBER;
      if (!open_world(r, f)) return false;
      tr_term pattern = open_term(r, f, member ? g->as.member.pattern : g->as.read.pattern);
      if (pattern == TR_NONE) { r->undecided = true; return false; }
      if (!known_pattern(r, f->world, UINT32_MAX, &pattern)) return false;
      read_choice choice = {.caller = f, .pattern = pattern, .active = true};
      choice.grouped = grouped(r, pattern, &choice.whole);
      if (member) {
        if (!operand_value(r, f, UINT32_MAX, g->as.member.collection, &choice.collection))
          return supply_operand(r, f, choice.collection);
        if (!term_visible(r, f, choice.collection, true)) { r->undecided = true; return false; }
        choice.members = carrier_members(r, f, &g->as.member.carrier, choice.collection);
        if (choice.members == TR_NONE) return false;
      } else if (r->reader) {
        tr_verdict opened = r->reader->open(r->reader->view, g->as.read.space, pattern, &choice.cursor);
        if (opened != TR_ADMITTED) {
          r->cut |= opened == TR_BUDGET_EXHAUSTED;
          r->undecided |= opened == TR_NO_VERDICT;
          return false;
        }
      }
      r->reading = choice;
      return true;
    }
    case TC_CALL_COMPUTE: {
      match reply = {.mode = UINT32_MAX};
      tr_term input;
      bool taken;
      if (!operand_value(r, f, UINT32_MAX, g->as.compute.input, &input) ||
          !provide(r, f, g->as.compute.name, input, &reply.value) ||
          !take_value(r, f, g->as.compute.output, reply, &taken)) return false;
      if (taken) return true;
      break;
    }
    case TC_CALL_EMPTY:
      if (g->as.empty.nfamilies && !g->as.empty.families) { r->undecided = true; return false; }
      if (!lacks_families(r->contexts, r->requests[f->request].context, g)) return false;
      break;
    case TC_CALL_CUTOFF:
      r->requests[f->request].doubt = true;
      return false;
    default:
      r->undecided = true;
      return false;
    }
  }
  if ((f->world || lacks_parameters(r, f)) && asks_with_unknowns(r, rule->judgment))
    return open_world(r, f) && end_inference(r, f) == LACKS_VALUE;
  tr_term output;
  if (!operand_value(r, f, rule->judgment, rule->output, &output)) return supply_operand(r, f, output);
  if ((enumerating(r) || r->candidates.values) && rule->check_parameters) {
    for (uint32_t i = 0; i < rule->parameters; ++i) {
      uint32_t names;
      if (!f->world && f->locals[i]) continue;
      if (!open_world(r, f)) return false;
      tr_term value = f->locals[i];
      if (!resolve_closed(r, f->world, &value, &names)) return supply_operand(r, f, value);
    }
  }
  publish(r, f, output);
  return false;
}

static void close_read(run *r) {
  if (r->reader && !r->reading.members) r->reader->close(r->reading.cursor);
  drop_frame(r, r->reading.caller);
  r->reading = (read_choice){0};
}

/* Distinct free constructors cannot unify under substitution. The
 * occurrence still takes its turn and source debit. When conversion can
 * change a root the complete solver must decide it. */
bool tc_rigid_read_head(const tr_state *world, tr_term pattern, uint32_t *head) {
  tr_ctx *ctx = tr_state_ctx(world);
  if (!pattern || pattern > tr_ctx_terms(ctx) || tr_term_kind(ctx, pattern) != TR_APP ||
      tr_state_has_theory(world) || tr_state_pair_eta(world) || tr_state_eta(world) ||
      tr_state_bubble_count(world) || tr_state_rational(world) || tr_state_backend(world) == TR_BACKEND_VERICORE) return false;
  *head = tr_term_symbol(ctx, pattern);
  const char *name = tr_symbol_name(ctx, *head);
  return strcmp(name, "@apply") && strcmp(name, "@text");
}

uint32_t tc_rigid_stored_head(const tr_ctx *ctx, tr_term label) {
  if (!label || label > tr_ctx_terms(ctx) || tr_term_kind(ctx, label) != TR_APP ||
      !tr_term_is_rigid(ctx, label)) return UINT32_MAX;
  uint32_t head = tr_term_symbol(ctx, label);
  const char *name = tr_symbol_name(ctx, head);
  return strcmp(name, "@apply") && strcmp(name, "@text") ? head : UINT32_MAX;
}

static bool read_heads_apart(const tr_state *world, tr_term pattern, tr_term label) {
  uint32_t head, stored = tc_rigid_stored_head(tr_state_ctx(world), label);
  return stored != UINT32_MAX && tc_rigid_read_head(world, pattern, &head) && head != stored;
}

static void record_read(const run *r, frame *f, tr_term collection, tr_term member, tr_occ read) {
  if (collection) {
    if (!f->member_reads) f->member_reads = resize(NULL, r->rules[f->rule].ngoals + 1, sizeof *f->member_reads);
    f->member_reads[f->nmember_reads++] = (tc_call_member_read){f->next, collection, member, (uint32_t)(read - 1)};
  } else f->reads[f->nreads++] = read;
}

static void next_view(run *r, work_item item);

/* A firing takes each of its occurrences once, and it reads none that it
 * takes, unless it reads the store that it starts from. */
static bool selected_before(const run *r, const frame *f, tr_occ occurrence) {
  const tc_call_rule *rule = &r->rules[f->rule];
  size_t others = rule->ntakes;
  if (f->nreads < others) others = f->nreads;
  else if (rule->reads_from_entry || (r->authority && r->authority->allow_read_of_taken)) return false;
  for (size_t i = 0; i < others; ++i) if (f->reads[i] == occurrence) return true;
  return false;
}

static void advance_read(run *r) {
  read_choice *choice = &r->reading;
  frame *caller = choice->caller;
  tr_occ next = 0;
  tr_term label = TR_NONE;
  bool member = choice->members != TR_NONE;
  if (member) {
    tr_ctx *ctx = tr_state_ctx(caller->world);
    if (choice->after < tr_term_arity(ctx, choice->members)) {
      label = tr_term_arg(ctx, choice->members, (uint32_t)choice->after);
      next = choice->after + 1;
    }
  } else if (r->reader) {
    tr_verdict found = r->reader->next(choice->cursor, &next, &label);
    if (found != TR_ADMITTED || !next || label == TR_NONE) {
      r->cut |= found == TR_BUDGET_EXHAUSTED;
      r->undecided |= found == TR_NO_VERDICT || found == TR_ADMITTED;
      close_read(r);
      return;
    }
  } else if (choice->whole) next = tr_next_candidate(caller->world, TR_NONE, choice->after, &label);
  else next = tr_next_match(caller->world, choice->pattern, &choice->search, &label);
  if (!next || !pay(r)) {
    close_read(r);
    return;
  }
  choice->after = next;
  if (!member && selected_before(r, caller, next)) return;
  const tc_call_goal *goal = &r->rules[caller->rule].goals[caller->next];
  uint32_t space;
  if (!member && !r->reader && (!tr_occ_space(caller->world, next, &space) || space != goal->as.read.space)) return;
  if (!member && r->reader && !choice->whole && read_heads_apart(caller->world, choice->pattern, label)) return;
  if (choice->grouped) {
    match m = {.pattern = choice->pattern, .value = label, .mode = UINT32_MAX, .read = next, .collection = choice->collection};
    next_view(r, (work_item){.kind = NEXT_VIEW, .caller = copy_frame(r, caller), .match = m});
    return;
  }
  if ((member || r->reader) && refuted_equation(caller->world, choice->pattern, label)) return;
  frame *candidate = copy_frame(r, caller);
  tr_use selected = {choice->pattern, next};
  tr_firing read = {.reads = &selected, .nreads = 1};
  bool matched = member || r->reader ? tell_equation(r, candidate, choice->pattern, label)
                                      : admit(r, candidate, &read, NULL, NULL);
  if (matched) {
    record_read(r, candidate, choice->collection, label, next);
    ++candidate->next;
    push_item(r, (work_item){.kind = CONTINUE_RULE, .caller = candidate});
  } else drop_frame(r, candidate);
}

static bool open_rule_frame(run *r, frame *f, uint32_t first) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (rule->parameters > rule->locals) { r->undecided = true; return false; }
  f->first_name = first;
  f->prefix = rule->fresh;
  if (rule->fresh_parents) {
    for (uint32_t i = 0; i < rule->fresh; ++i) {
      if (rule->fresh_parents[i] > i) { r->undecided = true; return false; }
      if (rule->fresh_parents[i] != i && i < f->prefix) f->prefix = i;
    }
  }
  for (uint32_t i = 0; rule->local_depths && i < rule->locals; ++i)
    if (rule->local_depths[i] > rule->fresh) { r->undecided = true; return false; }
  f->locals = resize(NULL, (size_t)rule->locals + 1, sizeof *f->locals);
  for (uint32_t i = 0; i < rule->locals; ++i) f->locals[i] = TR_NONE;
  f->parent_cap = rule->ngoals + 1;
  f->parents = resize(NULL, f->parent_cap, sizeof *f->parents);
  f->reads = resize(NULL, rule->ngoals + 1, sizeof *f->reads);
  f->computations = resize(NULL, rule->ngoals + 1, sizeof *f->computations);
  return (r->closed && !question_of(f)->goal) || open_world(r, f);
}

/* A closed instantiation can make a non-pattern head checkable, and a
 * formal can first occur in a test or the result. Schedule this search
 * beside ordinary matching. No rule is expanded into a product of cases. */
static void offer_instances(run *r, const frame *f) {
  const tc_call_rule *rule = &r->rules[f->rule];
  if (!rule->parameters || rule->admission || (rule->ngoals && !rule->goals))
    return;
  for (size_t i = 0; i < rule->ngoals; ++i)
    if (rule->goals[i].kind == TC_CALL_ABSENT) return;
  work_item start = {.kind = TRY_PARAMETER, .caller = copy_frame(r, f), .variable = f->locals[0]};
  propose_later(r, start);
  r->undecided = true;
}

static tr_term returned_pattern(const tc_call_goal *goal) {
  return goal->kind == TC_CALL_EACH ? goal->as.each.output : goal->as.call.output;
}

static void record_parent(const run *r, frame *f, const tc_call_goal *goal, size_t answer) {
  if (f->used_ok) {
    answer_note an = note_of(r, answer);
    if (!an.has_used) f->used_ok = false;
    else if (an.used_plain) {
      const tc_context *pctx = r->requests[f->request].context;
      const tc_context *cctx = numbered_context(r->contexts, an.context);
      TcNumberSet added = tc_numbers_without(r->contexts->numbers, cctx->plain_facts, pctx->plain_facts);
      TcNumberSet lifted = tc_numbers_without(r->contexts->numbers, an.used_plain, added);
      f->used_plain = tc_numbers_union(r->contexts->numbers, f->used_plain, lifted);
    }
  }
  size_t capacity = f->parent_cap;
  PUSH(f->parents, f->nparents, f->parent_cap, answer);
  if (f->reached && !f->parent_names) {
    f->parent_names = resize(NULL, f->parent_cap, sizeof *f->parent_names);
    memset(f->parent_names, 0, f->nparents * sizeof *f->parent_names);
  } else if (f->parent_names && f->parent_cap != capacity)
    f->parent_names = resize(f->parent_names, f->parent_cap, sizeof *f->parent_names);
  if (f->parent_names) f->parent_names[f->nparents - 1] = f->reached;
  if (f->reply && !f->given) {
    f->given = resize(NULL, f->parent_cap, sizeof *f->given);
    memset(f->given, 0, f->nparents * sizeof *f->given);
  } else if (f->given && f->parent_cap != capacity) f->given = resize(f->given, f->parent_cap, sizeof *f->given);
  if (f->given) f->given[f->nparents - 1] = f->reply;
  f->reply = f->sought = TR_NONE;
  bool each = goal->kind == TC_CALL_EACH;
  if (each)
    f->waiting_scope.iteration = (tc_call_member_read){f->next, f->each_collection,
      f->locals[goal->as.each.member], f->each_at};
  if (each || f->waiting_scope.ndecls)
    PUSH(f->scope_uses, f->nscope_uses, f->scope_use_cap, f->waiting_scope);
  if (each) ++f->each_at;
  else ++f->next;
}

/* The output of an answer under the names of the frame that waits for it. */
static tr_term received_output(run *r, const frame *f, size_t answer) {
  return renamed_term(r->contexts, f->reached, note_of(r, answer).output, true);
}

/* The premise has its value, or the rule its question. */
static void accept_match(const run *r, frame *f, const match *m) {
  if (m->enters) return;
  if (m->answer) {
    /* the sort of a name in this answer can be known only to the steps around the frame */
    f->formed = f->formed && note_of(r, m->answer).asks == r->views.asks_nothing;
    record_parent(r, f, &r->rules[f->rule].goals[f->next], m->answer);
    return;
  }
  if (m->read) record_read(r, f, m->collection, m->value, m->read);
  ++f->next;
}

/* Try one arrangement of the value per turn. Its member order is evidence
 * for matching only. Resolve the resulting assignment in the ordinary theory,
 * then check the value itself before scheduling later premises. */
static void next_view(run *r, work_item item) {
  const tc_call_rule *rule = &r->rules[item.caller->rule];
  const match *m = &item.match;
  tr_term view = TR_NONE;
  if (!settled(r, r->views.next(r->views.data, m->pattern, m->value, &r->work, &item.cursor, &view))) {
    if (item.cursor) r->views.close(item.cursor);
    drop_frame(r, item.caller);
    return;
  }
  frame *branch = copy_frame(r, item.caller);
  push_item(r, item);
  bool ok = equalize(r, branch, m->pattern, view);
  tr_ctx *ctx = tr_state_ctx(branch->world);
  for (uint32_t i = 0; ok && i < rule->locals; ++i) {
    if (tr_term_kind(ctx, branch->locals[i]) != TR_VAR) continue;
    uint32_t slot = tr_term_index(ctx, branch->locals[i]);
    if (tr_bound(item.caller->world, slot) || !tr_bound(branch->world, slot)) continue;
    tr_term assigned;
    if (!resolved_local(r, branch, i, &assigned) || !term_visible(r, branch, assigned, false)) {
      r->undecided = true;
      ok = false;
      break;
    }
    tc_call_binding binding = {i, assigned};
    PUSH(branch->bindings, branch->nbindings, branch->binding_cap, binding);
  }
  tr_term pattern = m->pattern;
  if (ok && known_pattern(r, branch->world, m->mode, &pattern) && equalize(r, branch, pattern, m->value)) {
    accept_match(r, branch, m);
    push_item(r, (work_item){.kind = CONTINUE_RULE, .caller = branch});
  } else drop_frame(r, branch);
}

/* Take the frame if the value can match its known pattern in several ways. */
static bool several_ways(run *r, frame *f, match m) {
  bool whole;
  if (!grouped(r, m.pattern, &whole)) return false;
  next_view(r, (work_item){.kind = NEXT_VIEW, .caller = f, .match = m});
  return true;
}

static void enter(run *r, size_t id, size_t entered) {
  const tc_call_rule *rule = &r->rules[entered];
  uint32_t base = tr_names(r->snapshot);
  /* where each question has names of its own they do not have to differ
   * from those of the others */
  uint32_t first = r->own_names ? r->requests[id].names : r->next_name;
  uint32_t top = rule->fresh ? first + rule->fresh : r->requests[id].names;
  tr_term input = r->requests[id].input;
  if (UINT32_MAX - first < rule->fresh ||
      (top > base && UINT32_MAX - r->root_level <= top - base)) {
    r->cut = true;
    return;
  }
  if (!r->own_names) r->next_name += rule->fresh;
  frame *f = new_frame(r, id, entered);
  f->formed = keeps_sorts(r, entered, &r->requests[id]);
  end_task(r, id, entered, f->opening); /* the item, which the frame replaces */
  if (open_rule_frame(r, f, first)) {
    bool earlier = r->undecided, taken;
    r->undecided = false;
    match m = {.value = input, .mode = rule->judgment, .enters = true};
    bool matched = take_value(r, f, rule->input, m, &taken) && (taken || meets_expected(r, f));
    bool pending = !matched && r->undecided && !r->cut;
    r->undecided |= earlier;
    if (taken) return;
    if (pending && f->world && (enumerating(r) || r->candidates.values)) offer_instances(r, f);
    if (matched && forward(r, f)) return;
  }
  drop_frame(r, f);
}

/* The proof of a lemma can use a hypothesis in a larger context than its own. What rests on an absence is right in its
 * own context only. */
static bool used_deeper(const run *r, const frame *f) {
  return r->views.deeper && r->views.deeper(r->views.data, f->rule, f->next);
}

static void receive(run *r, frame *waiting, size_t answer) {
  /* another answer could have led elsewhere */
  if (others_possible(r, waiting)) r->undecided = true;
  frame *f = receiving_frame(r, waiting);
  if (used_deeper(r, f) && note_of(r, answer).on_absence) {
    r->undecided = true;
    drop_frame(r, f);
    return;
  }
  const tc_call_goal *goal = &r->rules[f->rule].goals[f->next];
  if (answer & OPEN_ANSWER) {
    match open = {.answer = answer};
    if (take_open_answer(r, f, returned_pattern(goal), answer)) {
      accept_match(r, f, &open);
      if (forward(r, f)) return;
    }
    drop_frame(r, f);
    return;
  }
  match m = {.value = received_output(r, f, answer), .answer = answer};
  asked_judgment(goal, &m.mode);
  bool taken = false;
  if (!m.value) r->undecided = true;
  else if (take_value(r, f, returned_pattern(goal), m, &taken)) {
    if (taken) return;
    accept_match(r, f, &m);
    if (forward(r, f)) return;
  }
  drop_frame(r, f);
}

#include "tcalc_replay.inc"

static tr_verdict run_verdict(run *r) {
  const request *root = &r->requests[r->root];
  if (root->answered && (!r->target || target_answered(r))) return TR_ADMITTED;
  if (lacks_terms(r) || r->cut || doubtful(r)) return unsettled(r);
  return r->result.nanswers ? TR_ADMITTED : TR_REFUSED;
}

/* The table of contexts goes with the derivation if its steps are read under
 * the names of their questions. */
static void free_tables(run *r) {
  if (!r->owns_contexts || !r->own_names) {
    TcDerivationScopes told = {.asked = r->scopes.asked, .nasked = r->scopes.nasked};
    r->scopes.table = NULL;
    r->scopes.asked = NULL;
    tc_derivation_scopes_free(&r->scopes);
    r->scopes = told;
  } else r->scopes.table = r->contexts;
  if (!r->owns_contexts) return;
  if (!r->own_names) tc_contexts_free(r->contexts);
  free(r->context_asks->slots);
  free(r->context_asks);
  clear_index(&r->own_index);
}

/* In the report other answers stand for those that have unknowns. They come last. */
static void replace_open_answers(run *r, request *q) {
  size_t kept = 0;
  for (size_t i = 0; i < q->nanswers; ++i)
    if (!(q->answers[i] & OPEN_ANSWER)) q->answers[kept++] = q->answers[i];
  q->nanswers = kept;
  for (size_t i = 0; i < r->ntold; ++i) PUSH(q->answers, q->nanswers, q->answer_cap, r->told[i]);
}

/* The outermost answers have the first steps of the report, where it has no others. */
static void number_answers(run *r) {
  const request *q = &r->requests[r->root];
  size_t step = 0, told = 0;
  for (size_t i = 0; i < q->nanswers - r->ntold; ++i) {
    if (q->answers[i] & BY_STACK)
      add_step(r, (tc_call_evidence){.rule = TC_INFERENCE_NOT_KEPT, .judgment = q->judgment, .input = q->input,
                                     .output = note_of(r, q->answers[i]).output, .context = q->ctx, .ncontext = q->nctx},
               q->context, NULL);
    while (++step, told < r->ntold && r->told[told] == step) ++told;
    q->answers[i] = step;
  }
}

static void add_refused(run *r, uint32_t judgment, tr_term input, uint32_t number, const tc_assumption *context, size_t count) {
  TcRefusedQuestions *all = r->views.refused;
  if (tc_triple_get(&all->known, judgment, input, number)) return;
  TcRefusedQuestion q = {.judgment = judgment, .input = input, .ncontext = count};
  if (count) {
    q.context = resize(NULL, count, sizeof *q.context);
    memcpy(q.context, context, count * sizeof *context);
  }
  PUSH(all->question, all->count, all->capacity, q);
  if (!tc_triple_put(&all->known, judgment, input, number, (uint32_t)all->count)) tc_out_of_memory();
}

/* Whether the run has done all that it could do, for every question that is open. */
static bool nothing_left(run *r) {
  return !r->cut && !lacks_terms(r) && !r->reading.active && r->now == r->npending && r->next_proposal == r->nproposals &&
         !waits_beside(r) && !r->boundary;
}

/* What the run has refused, see TcRefusedQuestions. A question on the stack that has a number in the queue is told there. */
static void tell_refused(run *r) {
  const answer_stack *s = r->stack;
  bool all_done = nothing_left(r);
  if (all_done) mark_unsettled(r);
  for (size_t i = 0; s && i < s->nquestions; ++i) {
    const stack_question *q = &s->questions[i];
    if (!q->ended || q->given_back || q->request || q->first || q->partial || q->doubt) continue;
    const tc_context *context = context_on_stack(r, q);
    add_refused(r, q->judgment, read_term(r->contexts, q->input), context->number, context->entries, context->count);
  }
  for (size_t i = 0; i < r->nrequests; ++i) {
    const request *q = &r->requests[i];
    if (q->ended ? q->partial || q->doubt : !all_done || q->round == WANTED(r)) continue;
    if (!q->nanswers) add_refused(r, q->judgment, q->input, q->context->number, q->ctx, q->nctx);
  }
}

void tc_refused_questions_free(TcRefusedQuestions *all) {
  for (size_t i = 0; i < all->count; ++i) free(all->question[i].context);
  free(all->question);
  free(all->known.slots);
  *all = (TcRefusedQuestions){0};
}

static tc_call_report finish_run(run *r) {
  if (r->views.refused) tell_refused(r);
  if (!r->candidates.derivations) {
    if (!r->waiting) replace_open_answers(r, &r->requests[r->root]);
    r->result.answers = r->requests[r->root].answers;
    r->result.nanswers = r->requests[r->root].nanswers;
  }
  r->result.nrequests = r->nrequests;
  r->result.rules = r->rules;
  r->result.nrules = r->nrules;
  r->result.verdict = run_verdict(r);
  if (!r->keeps_steps && !r->waiting) number_answers(r);
  free(r->told);
  free(r->choosing);
  while (r->now < r->npending) discard_item(r, &r->pending[r->now++]);
  while (r->next_proposal < r->nproposals) discard_item(r, &r->proposals[r->next_proposal++]);
  if (r->reading.active) close_read(r);
  for (size_t i = 0; i < r->nrequests; ++i) forget_shares(r, &r->requests[i]);
  for (size_t i = 0; i < r->nrequests; ++i) {
    request *q = &r->requests[i];
    if (i != r->root || r->candidates.derivations) free(q->answers);
    for (frame *f = q->own, *next; f; f = next) {
      next = f->after_own;
      free_frame(f);
    }
  }
  free(r->proposals);
  free_sources(r, r->sources);
  free(r->requests);
  free(r->places);
  cetta_mam_row_release(&r->known);
  free(r->outputs.slots);
  bf_free(&r->run_bframes);
  free_stack(r->stack);
  free(r->levels);
  free(r->answers);
  free_open_answers(r);
  free_tables(r);
  free(r->opened_levels);
  free(r->pending);
  free(r->quiet);
  free(r->hushed);
  free(r->near.items);
  free(r->orphans);
  free(r->choices);
  free(r->limits);
  free(r->beside);
  return r->result;
}

/* Whether a reply is one that the premise asks to be absent. */
static bool excluded_reply(run *r, const frame *waiting, const tc_call_goal *goal, size_t answer) {
  const tc_call_rule *rule = &r->rules[waiting->rule];
  frame *f = fork_frame(rule, waiting);
  if (answer & OPEN_ANSWER) {
    bool some = take_open_answer(r, f, goal->as.call.output, answer);
    free_frame(f);
    return some;
  }
  tr_term reply = note_of(r, answer).output;
  uint32_t mode = goal->as.call.judgment;
  TcClosedAnswer excluded = or_world(r, f, match_values(r, f, goal->as.call.output, reply));
  if (excluded != TC_CLOSED_OPEN) {
    free_frame(f);
    return excluded == TC_CLOSED_YES;
  }
  tr_term pattern = open_term(r, f, goal->as.call.output), view;
  bool whole, matched = false, known = known_pattern(r, f->world, mode, &pattern);
  bool several = known && grouped(r, pattern, &whole);
  if (known && !several) matched = equalize(r, f, pattern, reply);
  free_frame(f);
  void *cursor = NULL;
  while (several && !matched && settled(r, r->views.next(r->views.data, pattern, reply, &r->work, &cursor, &view))) {
    f = fork_frame(rule, waiting);
    matched = open_world(r, f) && equalize(r, f, pattern, view);
    free_frame(f);
  }
  if (cursor) r->views.close(cursor);
  return matched;
}

static bool refutes_absence(run *probe) {
  const request *question = &probe->requests[probe->root];
  if (probe->tested == question->nanswers) return false;
  const frame *waiting = probe->waiting;
  const tc_call_goal *goal = &probe->rules[waiting->rule].goals[waiting->next];
  if (goal->as.call.output == TR_NONE || question->goal) return true;
  while (probe->tested < question->nanswers && pay(probe)) {
    bool matched = excluded_reply(probe, waiting, goal, question->answers[probe->tested++]);
    note_doubt(probe, probe->root);
    if (matched) return true;
    if (probe->cut) break;
  }
  return false;
}

static void finish_probe(run *probe, bool found) {
  run *parent = probe->parent;
  parent->probe = NULL;
  parent->work = probe->work;
  if (!found && probe->bound) parent->bound = probe->bound;
  parent->next_name = probe->next_name;
  parent->relies |= probe->relies;
  const request *question = &probe->requests[probe->root];
  frame *caller = probe->waiting;
  bool some = found && question->goal && !question->answered &&
              !any_endpoint(parent, caller, &parent->rules[caller->rule].goals[caller->next]);
  bool doubt = some || (!found && doubtful(probe));
  if (!found && !probe->cut && !doubt) {
    tc_assumption *context = NULL;
    if (question->nctx) {
      context = resize(NULL, question->nctx, sizeof *context);
      /* Replay reports the context of the absent premise with bindings
       * first. The numbered assumption list is for positive citations. */
      memcpy(context, question->context->entries, question->nctx * sizeof *context);
      PUSH(parent->result.contexts, parent->result.ncontexts, parent->context_cap, context);
    }
    tr_term input = question->goal ? open_term(parent, caller, parent->rules[caller->rule].goals[caller->next].as.call.input) :
                                     question->input;
    tc_call_absence proof = {caller->next, question->judgment, input, context, question->nctx};
    PUSH(caller->absences, caller->nabsences, caller->absence_cap, proof);
    /* in the order of the goals, of which one can have been put off */
    for (size_t i = caller->nabsences; --i && caller->absences[i - 1].goal > proof.goal; caller->absences[i - 1] = proof)
      caller->absences[i] = caller->absences[i - 1];
    ++caller->next;
    push_item(parent, (work_item){.kind = CONTINUE_RULE, .caller = caller});
  } else {
    parent->cut |= !found && probe->cut;
    parent->requests[caller->request].doubt |= doubt;
    drop_frame(parent, caller);
  }
  tc_call_report result = finish_run(probe);
  tc_call_report_free(&result);
  free(probe);
}

/* CeTTa's scheduler. Processing one pending item is one frontier turn.
 * The current premise can spend several source units within that turn.
 * Refuting an absence unwinds its private table, restoring the caller's
 * remaining allowance rather than restarting the call. */
static void dispatch_item(run *r, work_item item) {
  size_t id = item.caller ? item.caller->request : item.request;
  ++r->turns;
  switch (item.kind) {
  case ENTER_RULE:
  case ADVANCE_PRODUCER:
    if (!r->rules[item.rule].producer) { enter(r, id, item.rule); break; }
    advance_producer(r, item);
    end_task(r, id, item.rule, item.opening);
    break;
  case NEXT_VIEW: next_view(r, item); break;
  case TRY_PARAMETER:
  case TRY_VALUE: try_value(r, item); break;
  case CHOOSE_VALUE: offer_value(r, item); break;
  case RECEIVE_ANSWER: receive(r, item.caller, item.answer); break;
  case CONTINUE_RULE:
    if (!forward(r, item.caller)) drop_frame(r, item.caller);
    break;
  }
  note_doubt(r, id);
}

/* A closed interval of already inspected, incompatible occurrences can
 * be discharged together. Each still costs its own turn and source unit.
 * A short allowance leaves the cursor at the first unpaid occurrence. */
static size_t skip_read(run *r, size_t turns) {
  read_choice *choice = &r->reading;
  if (!r->skip || !r->work || !choice->cursor || choice->members || choice->whole) return 0;
  size_t most = turns < r->work ? turns : r->work;
  size_t skipped = r->skip(choice->cursor, choice->caller->world, choice->pattern, most);
  if (skipped > most) {
    r->requests[choice->caller->request].doubt = true;
    close_read(r);
    return 1;
  }
  r->work -= skipped;
  return skipped;
}

static bool advance_frontier(run **position, bool test_absence, size_t turns,
                             bool (*current)(void *)) {
  while (turns) {
    run *r = *position;
    /* A callback may edit another watched source during this very offer. */
    if (current && !current(r->reader->view)) return false;
    settle(r);
    leave_near_knots(r);
    bool found = (r->parent || test_absence) && refutes_absence(r);
    /* An answer that is enough for the outermost question ends the run even
     * if another producer (e.g. a reverse equation) runs forever. */
    bool over = found || r->requests[r->root].ended;
    if (!over) {
      reach_limits(r);
      if (survey_due(r)) survey(r);
      skip_items(r);
    }
    if (!over && !r->cut && r->reading.active) {
      size_t skipped = skip_read(r, turns), id = r->reading.active ? r->reading.caller->request : 0;
      if (skipped) { turns -= skipped; continue; }
      advance_read(r);
      note_doubt(r, id);
    } else if (!over && !r->cut && try_outermost(r)) {
      /* The queue has what it has found. */
    } else if (!over && !r->cut && turn_beside(r) && pay(r)) {
      dispatch_item(r, take_beside(r));
    } else if (!over && !r->cut && r->next_proposal < r->nproposals &&
               r->now >= r->frontier && pay(r)) {
      dispatch_item(r, r->proposals[r->next_proposal++]);
      r->frontier = r->npending;
    } else if (!over && !r->cut && r->now < r->npending && pay(r)) {
      dispatch_item(r, r->pending[r->now++]);
    } else if (!over && !r->cut && (untie(r) || (r->idle = waits_beside(r)) ||
                                    (r->boundary && refine_frontier(r)))) {
      /* The same cursor can now advance a newly reachable goal. */
    } else {
      *position = r->parent;
      if (!r->parent) return found;
      finish_probe(r, found);
      --turns;
      continue;
    }
    if (r->probe) *position = r->probe;
    --turns;
  }
  return false;
}

static bool drive_calls(run *root, bool test_absence) {
  bool found = false;
  while (root) found = advance_frontier(&root, test_absence, SIZE_MAX, NULL);
  return found;
}

/* Whether nothing answers the question of this premise. The search for it is done a second time as that of a question
 * is (`again` in TcInputViews): the step can come from there. */
static bool replay_absence(run *r, frame *f, const tc_call_goal *g, replayed_derivation *d, size_t at) {
  request child;
  tc_assumption *assumed = NULL;
  size_t nassumed = 0;
  if (!open_premise(r, f, g->as.call.judgment, g->as.call.input, NULL,
                    g->as.call.scope, g->as.call.nscope, &child, NULL, &assumed, &nassumed)) return false;
  for (size_t i = 0; i < nassumed; ++i) PUSH(d->unseen, d->nunseen, d->unseen_cap, assumed[i]);
  free(assumed);
  tc_assumption question = {.judgment = child.judgment, .input = child.input, .output = TR_NONE};
  PUSH(d->unseen, d->nunseen, d->unseen_cap, question);
  if (!descends(r, r->requests[f->request].judgment, child.judgment)) {
    if (!r->cut) r->undecided = true;
    return false;
  }
  child.by_inferences = left_to_inferences(r, f, g);
  /* A proof can record an inhabitant for a formal parameter. It cannot
   * thereby restrict a negative question to that one destination. */
  if (any_endpoint(r, f, g)) {
    tr_ctx *ctx = tr_state_ctx(r->snapshot);
    tr_term ports[4];
    for (uint32_t i = 0; i < 3; ++i) ports[i] = tr_term_arg(ctx, child.input, i);
    ports[3] = tr_var(ctx, tr_vars(r->snapshot));
    child.input = tr_app(ctx, tr_term_symbol(ctx, child.input), ports);
    child.unknowns = 1;
    child.goal = tuple_of(ctx, &child.input, 1);
    child.sorts = NOT_FORMED;
    if (!child.input || !child.goal) { r->undecided = true; return false; }
  }
  TcInputViews views = r->views;
  for (bool second = false;; second = true) {
    size_t work = second && views.again < r->work ? views.again : r->work;
    run probe = {.views = views, .snapshot = r->snapshot, .terms = r->terms, .authority = r->authority, .rules = r->rules,
      .nrules = r->nrules, .providers = r->providers, .nproviders = r->nproviders, .work = work,
      .root_level = r->root_level, .next_name = inference_names(r, f), .waiting = f,
      .contexts = r->contexts, .context_asks = r->context_asks, .index = r->index, .closed = r->closed, .whole = r->whole,
      .own_names = r->own_names, .candidates.formation = r->candidates.formation,
      .keeps_steps = r->index->reads_proofs};
    probe.root = child.goal ? open_new_request(&probe, r->snapshot, child, 0) :
                              request_at(&probe, comparing_state(r, f), child, 0);
    bool found = drive_calls(&probe, true), doubt = !found && doubtful(&probe);
    r->work -= work - probe.work;
    tc_call_report result = finish_run(&probe);
    tc_call_report_free(&result);
    if (doubt && !probe.cut && !probe.bound && views.first && views.again && r->work) {
      views.first = NULL;
      continue;
    }
    bool spent = second && probe.cut && (!probe.bound || leaves_others(probe.bound));
    if (!found && !spent && probe.bound) r->bound = probe.bound;
    r->cut |= !found && !spent && probe.cut;
    r->undecided |= !found && (doubt || spent);
    if (found || probe.cut || doubt) return false;
    if (!views.checked_absence) return true;
    tc_call_absence checked = {f->next, child.judgment, child.input, child.context->entries, child.context->count};
    if (views.checked_absence(views.data, at, &checked)) return true;
    r->undecided = true;
    return false;
  }
}

static void open_tables(run *r) {
  r->index = r->views.index ? r->views.index : &r->own_index;
  r->closed = closed_terms(r->index, r->snapshot);
  r->whole = !compares_as_written(r->snapshot) || tr_state_rational(r->snapshot);
  if (r->before) r->contexts = r->before->scopes.table; /* the steps of both searches are read with one table */
  if (r->contexts) r->before->scopes.table = NULL;
  else r->contexts = lasting_contexts(r->index, tr_state_ctx(r->snapshot));
  r->context_asks = resize(NULL, 1, sizeof *r->context_asks);
  *r->context_asks = (TcTermMemo){0};
  r->owns_contexts = true;
}

static bool start_run(run *r, const tr_state *entry, uint32_t judgment, tr_term input,
                      const tc_assumption *context, size_t ncontext) {
  /* A count with no array is no input. What an answer asks of its callers is
   * the matter of the view `asks`. */
  if (!r->snapshot || (r->nrules && !r->rules) || r->candidates.formation.requirements ||
      (r->nproviders && !r->providers) || (ncontext && !context)) {
    r->result.verdict = TR_NO_VERDICT;
    return false;
  }
  const tr_state *snapshot = r->snapshot;
  r->terms = tr_ctx_table(tr_state_ctx(snapshot));
  uint32_t names = tr_names(entry);
  if (!r->parent) tc_memory_reserve();
  r->next_name = names;
  uint32_t needed;
  tr_term expected = r->views.expected;
  r->asked = input;
  if (r->views.unknowns ? !outermost_unknowns(r, &input, &expected) :
      !resolve_closed(r, entry, &input, &needed) || !canonical_value(r, judgment, &input)) {
    r->result.verdict = unsettled(r);
    return false;
  }
  for (uint32_t i = 0; i < tr_names(snapshot); ++i) {
    uint32_t level = tr_state_name_level(snapshot, i);
    if (level > r->root_level) r->root_level = level;
  }
  tc_assumption *root_ctx = ncontext ? resize(NULL, ncontext, sizeof *root_ctx) : NULL;
  for (size_t i = 0; i < ncontext; ++i) {
    root_ctx[i] = context[i];
    if (!resolve_value(r, entry, &root_ctx[i].input, &needed) ||
        !resolve_value(r, entry, &root_ctx[i].output, &needed)) {
      free(root_ctx);
      r->result.verdict = unsettled(r);
      return false;
    }
  }
  open_tables(r);
  r->keeps_steps = !r->views.only_answers || r->candidates.derivations || r->candidates.rank || rule_index(r)->reads_proofs;
  const tc_context *given = tc_context_of(r->contexts, NULL, root_ctx, ncontext);
  if (ncontext) {
    if (names > tr_names(snapshot) && !root_visible(r, given, input)) {
      free(root_ctx);
      free_tables(r);
      tc_derivation_scopes_free(&r->scopes);
      r->result.verdict = TR_REFUSED;
      return false;
    }
    r->result.root_scope = root_ctx;
    r->result.nroot_scope = ncontext;
    PUSH(r->result.contexts, r->result.ncontexts, r->context_cap, root_ctx);
  }
  r->limit = r->candidates.derivations ? r->candidates.rank : 0;
  request asked = {.judgment = judgment, .input = input, .names = names, .first = r->first_answer,
                   .context = context_of_facts(r->contexts, given->facts), .by_inferences = r->views.by_inferences};
  if (r->views.unknowns) {
    if (!asks_with_unknowns(r, judgment)) {
      free_tables(r);
      tc_derivation_scopes_free(&r->scopes);
      r->result.verdict = TR_NO_VERDICT;
      return false;
    }
    asked.first = false;
    asked.expected = expected;
    asked.unknowns = r->views.unknowns + !r->views.expected;
    asked.sorts = NOT_FORMED;
    asked.goal = tuple_of(tr_state_ctx(snapshot), (tr_term[]){input, expected}, 2);
    r->root = open_new_request(r, entry, asked, 0);
  } else r->root = request_at(r, entry, asked, 0);
  return true;
}

/* Enter the declared context just for initial normalization. Retain the
 * caller's snapshot as the base for visibility and for proof replay. */
static bool start_under(run *r, uint32_t judgment, tr_term input,
                        const tc_assumption *context, size_t count) {
  const tr_state *base = r->snapshot;
  uint32_t names = tr_names(base);
  if (!count) return start_run(r, base, judgment, input, NULL, 0);
  tr_ctx *ctx = tr_state_ctx(base);
  if (!context_names(ctx, context, count, &names)) {
    r->result.verdict = TR_NO_VERDICT;
    return false;
  }
  if (names == tr_names(base)) return start_run(r, base, judgment, input, context, count);
  uint32_t fresh = names - tr_names(base);
  if (fresh > r->work || names == UINT32_MAX) {
    r->cut = true;
    r->result.verdict = unsettled(r);
    return false;
  }
  r->work -= fresh;
  tr_state *opened = tr_state_fork_frame(base);
  if (!opened) { r->result.verdict = TR_NO_VERDICT; return false; }
  tr_firing opening = {.fresh = fresh};
  tr_result result = {0};
  tr_verdict status = tr_fire(opened, &opening, &result);
  bool ok = false;
  if (status == TR_ADMITTED) ok = start_run(r, opened, judgment, input, context, count);
  else r->result.verdict = status;
  tr_state_free(opened);
  return ok;
}

/* An array with the elements of another one behind its own. */
static void *joined(void *to, size_t nto, const void *from, size_t nfrom, size_t size) {
  if (!nfrom) return to;
  to = resize(to, nto + nfrom, size);
  memcpy((char *)to + nto * size, from, nfrom * size);
  return to;
}

/* For an open question, show_answer distinguishes complete instances. Two of them can have
 * the same output, in particular when all arguments of the judgment are inputs. */
static tr_term answer_key(const search_outcome *search, size_t i) {
  if (search->scopes.nasked) return search->scopes.asked[i];
  return search->report.evidence[search->report.answers[i] - 1].output;
}

/* The new answers of the second search come behind those of the first one, with the steps on which they rest. */
static void add_answers(search_outcome *first, search_outcome *second) {
  tc_call_report *all = &first->report, *more = &second->report;
  size_t steps = all->nevidence, added = more->nevidence, known = all->nanswers, others = 0;
  tr_term *outputs = resize(NULL, known, sizeof *outputs);
  TcDerivationScopes *to = &first->scopes, *from = &second->scopes;
  for (size_t i = 0; i < known; ++i) outputs[i] = answer_key(first, i);
  qsort(outputs, known, sizeof *outputs, number_order);
  for (size_t i = 0; i < more->nanswers; ++i) {
    tr_term key = answer_key(second, i);
    if (bsearch(&key, outputs, known, sizeof *outputs, number_order)) continue;
    if (from->nasked) from->asked[others] = key;
    more->answers[others++] = steps + more->answers[i];
  }
  free(outputs);
  if (!others) return;
  for (size_t i = 0; i < added; ++i) {
    for (size_t j = 0; j < more->evidence[i].nparents; ++j) more->evidence[i].parents[j] += steps;
    if (more->representative) more->representative[i] += steps;
  }
  all->answers = joined(all->answers, known, more->answers, others, sizeof *all->answers);
  all->nanswers += others;
  all->evidence = joined(all->evidence, steps, more->evidence, added, sizeof *all->evidence);
  all->nevidence += added;
  if (more->representative)
    all->representative = joined(all->representative, steps, more->representative, added, sizeof *all->representative);
  all->contexts = joined(all->contexts, all->ncontexts, more->contexts, more->ncontexts, sizeof *all->contexts);
  all->ncontexts += more->ncontexts;
  if (from->nasked) {
    to->asked = joined(to->asked, to->nasked, from->asked, others, sizeof *to->asked);
    to->nasked += others;
  }
  to->contexts = joined((void *)to->contexts, to->count, from->contexts, from->count, sizeof *to->contexts);
  to->names = joined(to->names, to->count, from->names, from->count, sizeof *to->names);
  to->count += from->count;
  more->nevidence = more->ncontexts = from->count = 0;
}

static void free_first_search(run *r) {
  if (!r->before) return;
  tc_call_report_free(&r->before->report);
  tc_derivation_scopes_free(&r->before->scopes);
  free(r->before);
  r->before = NULL;
}

/* The outcome of a second search is that of the question. But what the first one has found stays: if the second one has
 * met a limit, some of these answers can be missing in it. */
static void join_searches(run *r) {
  search_outcome *first = r->before, second = {r->result, r->scopes};
  if (second.report.verdict != TR_ADMITTED && first->report.nanswers) {
    if (second.scopes.table) first->scopes.table = second.scopes.table;
    second.scopes.table = NULL;
    if (!tc_memory_short()) add_answers(first, &second);
    r->result = first->report;
    r->result.verdict = second.report.verdict;
    r->scopes = first->scopes;
    *first = second;
  }
  free_first_search(r);
}

/* A search with this work for the question of the one that has ended. */
static run same_question(const run *r, size_t work) {
  return (run){.snapshot = r->snapshot, .authority = r->authority, .reader = r->reader, .skip = r->skip, .views = r->views,
    .rules = r->rules, .nrules = r->nrules, .providers = r->providers, .nproviders = r->nproviders, .work = work, .units = work,
    .candidates = r->candidates, .candidate_at = r->candidate_at, .arguments = r->arguments, .enumerates = r->enumerates,
    .candidate_data = r->candidate_data, .target = r->target, .every_answer = r->every_answer,
    .own_names = r->own_names, .sliced = r->sliced};
}

/* Whether kept answers can have kept a search from its verdict. They make a question cheaper. So an inference can end
 * within its allowance that is laid aside otherwise, and where one answer is enough another one can come first than in a
 * session that has just begun. It is an answer, too, but it can be the one with which the question comes to nothing. A
 * verdict that is found says the same with them and without. */
static bool misled(const run *r) {
  tr_verdict found = r->result.verdict;
  return r->relies && !r->by_itself && (found == TR_NO_VERDICT || found == TR_BUDGET_EXHAUSTED) && !tc_memory_short();
}

/* Finishes a search. False if its question has been taken up again: from its beginning and without kept answers, if they
 * can have misled it, or for every answer, see `again` in TcInputViews. This second search is not misled, since what it
 * finds does not depend on what comes first. */
static bool finish_or_repeat(run *r) {
  request asked = r->requests[r->root];
  tr_term input = r->asked;
  finish_run(r);
  if (r->before) {
    join_searches(r);
    return true;
  }
  search_outcome found = {r->result, r->scopes};
  if (misled(r)) {
    if (r->views.refused) tc_refused_questions_free(r->views.refused);
    /* This attempt receives the original budget. A listing paid for
     * by the discarded search would let it buy a longer prefix than a
     * fresh search. The ordinary second search below shares what remains. */
    if (r->arguments.restart) r->arguments.restart(r->candidate_data);
    if (r->views.values.restart &&
        (r->views.values.restart != r->arguments.restart || r->views.data != r->candidate_data))
      r->views.values.restart(r->views.data);
    *r = same_question(r, r->units);
    r->by_itself = true;
    bool begun = start_under(r, asked.judgment, input, found.report.root_scope, found.report.nroot_scope);
    tc_call_report_free(&found.report);
    tc_derivation_scopes_free(&found.scopes);
    return !begun;
  }
  size_t again = r->views.again;
  if (!again || !r->views.first || !r->work || r->result.verdict != TR_NO_VERDICT) return true;
  bool one = !r->target && r->views.first(r->views.data, asked.judgment);
  if (r->views.refused) tc_refused_questions_free(r->views.refused); /* the second search asks all of them again */
  *r = same_question(r, again < r->work ? again : r->work);
  r->views.first = NULL;
  r->first_answer = one;
  r->before = resize(NULL, 1, sizeof *r->before);
  *r->before = found;
  if (start_under(r, asked.judgment, input, found.report.root_scope, found.report.nroot_scope)) return false;
  join_searches(r);
  return true;
}

static tc_call_report run_calls(const tr_state *snapshot, const tc_call_rule *rules,
                                 size_t nrules, uint32_t judgment, tr_term input,
                                 const tc_assumption *context, size_t ncontext, size_t work,
                                 const tr_firing_ext *authority,
                                 const tc_call_provider *providers, size_t nproviders,
                                 const tc_call_formation *formation, TcInputViews views, TcDerivationScopes *scopes) {
  run r = {.snapshot = snapshot, .authority = authority, .rules = rules, .views = views,
    .providers = providers, .nproviders = nproviders, .nrules = nrules, .work = work, .units = work, .every_answer = true,
    .own_names = views.own_names && scopes && !tr_names(snapshot)};
  if (formation) r.candidates.formation = *formation;
  if (!start_run(&r, snapshot, judgment, input, context, ncontext)) return r.result;
  do drive_calls(&r, false);
  while (!finish_or_repeat(&r));
  if (scopes) *scopes = r.scopes;
  return r.result;
}

tc_call_report tc_run_calls(const tr_state *snapshot, const tc_call_rule *rules,
                            size_t nrules, uint32_t judgment, tr_term input, size_t work) {
  return run_calls(snapshot, rules, nrules, judgment, input, NULL, 0, work, NULL, NULL, 0, NULL, (TcInputViews){0},
                   NULL);
}

tc_call_report tc_run_calls_in(const tr_state *snapshot, const tc_call_rule *rules,
                               size_t nrules, uint32_t judgment, tr_term input,
                               const tc_assumption *context, size_t ncontext, size_t work) {
  return run_calls(snapshot, rules, nrules, judgment, input, context, ncontext, work, NULL, NULL, 0, NULL,
                   (TcInputViews){0}, NULL);
}

tc_call_report tc_run_calls_with(const tr_state *snapshot, const tc_call_rule *rules,
                                 size_t nrules, uint32_t judgment, tr_term input,
                                 const tc_assumption *context, size_t ncontext, size_t work,
                                 const tc_call_provider *providers, size_t nproviders) {
  return run_calls(snapshot, rules, nrules, judgment, input, context, ncontext, work, NULL, providers,
                   nproviders, NULL, (TcInputViews){0}, NULL);
}

struct tc_query_cursor {
  run root;
  run *position;
  tc_call_reader reader;
  bool (*current)(void *view);
  tc_query_status status;
  bool report_ready;
};

static void discard_query(tc_query_cursor *cursor) {
  run *probe = cursor->position;
  if (!probe) return;
  while (probe->parent) {
    run *parent = probe->parent;
    free_frame(probe->waiting);
    tc_call_report discarded = finish_run(probe);
    tc_call_report_free(&discarded);
    free(probe);
    probe = parent;
  }
  tc_call_report discarded = finish_run(probe);
  tc_call_report_free(&discarded);
  free_first_search(probe);
  cursor->position = NULL;
}

tc_query_cursor *tc_query_open_candidates(const tr_state *base, const tc_call_rule *rules,
                                          size_t nrules, uint32_t judgment, tr_term input, size_t work,
                                          const tc_call_reader *reader, const tc_call_provider *providers,
                                          size_t nproviders, bool (*current)(void *view), tc_query_candidates candidates) {
  return tc_query_open_under(base, rules, nrules, judgment, input, NULL, 0, work, reader,
                             providers, nproviders, current, candidates);
}

tc_query_cursor *tc_query_open_under(const tr_state *base, const tc_call_rule *rules, size_t nrules,
                                     uint32_t judgment, tr_term input, const tc_assumption *context,
                                     size_t ncontext, size_t work, const tc_call_reader *reader,
                                     const tc_call_provider *providers, size_t nproviders,
                                     bool (*current)(void *view), tc_query_candidates candidates) {
  return tc_query_open_views(base, rules, nrules, judgment, input, context, ncontext, work, reader,
                             providers, nproviders, current, candidates, (TcInputViews){0});
}

tc_query_cursor *tc_query_open_views(const tr_state *base, const tc_call_rule *rules, size_t nrules,
                                     uint32_t judgment, tr_term input, const tc_assumption *context,
                                     size_t ncontext, size_t work, const tc_call_reader *reader,
                                     const tc_call_provider *providers, size_t nproviders,
                                     bool (*current)(void *view), tc_query_candidates candidates,
                                     TcInputViews views) {
  if (!base || (reader ? !reader->open || !reader->next || !reader->close || !current : current != NULL))
    return NULL;
  if (candidates.values) {
    tr_ctx *ctx = tr_state_ctx(base);
    uint32_t names;
    if (!tr_term_closed_scope(ctx, candidates.values, &names) || names ||
        tr_term_kind(ctx, candidates.values) != TR_APP || !tr_term_arity(ctx, candidates.values)) return NULL;
  }
  tc_query_cursor *cursor = calloc(1, sizeof *cursor);
  if (!cursor) return NULL;
  if (reader) cursor->reader = *reader;
  cursor->current = current;
  if (reader && !current(reader->view)) {
    cursor->status = TC_QUERY_STALE;
    return cursor;
  }
  cursor->root = (run){.snapshot = base, .reader = reader ? &cursor->reader : NULL, .rules = rules,
    .views = views, .candidates = candidates,
    .providers = providers, .nproviders = nproviders, .nrules = nrules, .work = work, .units = work,
    /* a listing of derivations gives the steps as they stand */
    .own_names = views.own_names && !tr_names(base) && !candidates.derivations && !candidates.rank};
  if (start_under(&cursor->root, judgment, input, context, ncontext)) {
    cursor->position = &cursor->root;
    cursor->status = TC_QUERY_PAUSED;
  } else {
    cursor->status = TC_QUERY_FINISHED;
    cursor->report_ready = true;
  }
  return cursor;
}

static bool attach_stream(tc_query_cursor *cursor, tr_term target, void *data) {
  if (!cursor || cursor->status != TC_QUERY_PAUSED ||
      cursor->root.turns || cursor->root.candidate_at || cursor->root.enumerates) return false;
  run *r = &cursor->root;
  uint32_t names;
  tr_ctx *ctx = tr_state_ctx(r->snapshot);
  const request *root = &r->requests[r->root];
  if (target && (target > tr_ctx_terms(ctx) || !tr_term_closed_scope(ctx, target, &names) ||
      names > root->names || !names_visible(r, target, (name_scope){.visible = root->visible}))) return false;
  r->target = target;
  r->candidate_data = data;
  /* an assumption has answered it before the target was known */
  request *q = &r->requests[r->root];
  if (!r->every_answer && !r->candidates.derivations && !q->ended && target_answered(r)) {
    q->answered = q->ended = true;
    stop_work(r, q);
  }
  return true;
}

bool tc_query_expect(tc_query_cursor *cursor, tr_term target) {
  return target && attach_stream(cursor, target, NULL);
}

bool tc_query_enumerate(tc_query_cursor *cursor, tr_term target, tc_candidate_at at, void *data) {
  if (!at || !target || !attach_stream(cursor, target, data)) return false;
  cursor->root.candidate_at = at;
  return true;
}

bool tc_query_enumerate_arguments(tc_query_cursor *cursor, tr_term target,
                                  TcArgumentStream source, void *data) {
  if (!source.domain || !source.at || !attach_stream(cursor, target, data)) return false;
  cursor->root.arguments = source;
  cursor->root.enumerates = true;
  return true;
}

void tc_query_use_index(tc_query_cursor *cursor, TcSkipOccurrences skip) {
  if (cursor && cursor->root.reader) cursor->root.skip = skip;
}

static bool query_check_source(tc_query_cursor *cursor) {
  if (cursor->status == TC_QUERY_STALE) return false;
  if (!cursor->current || cursor->current(cursor->reader.view)) return true;
  discard_query(cursor);
  if (cursor->report_ready) tc_call_report_free(&cursor->root.result);
  cursor->report_ready = false;
  cursor->status = TC_QUERY_STALE;
  return false;
}

tc_query_status tc_query_advance(tc_query_cursor *cursor, size_t turns, size_t *work_used) {
  if (work_used) *work_used = 0;
  if (!cursor) return TC_QUERY_UNAVAILABLE;
  if (cursor->status == TC_QUERY_FINISHED && !cursor->report_ready) return cursor->status;
  if (!query_check_source(cursor) || cursor->status != TC_QUERY_PAUSED || !turns)
    return cursor->status;
  size_t before = cursor->position->work;
  cursor->root.sliced = turns != SIZE_MAX;
  advance_frontier(&cursor->position, false, turns, cursor->current);
  if (work_used) {
    size_t after = cursor->position ? cursor->position->work : cursor->root.work;
    *work_used = before - after;
  }
  if (!cursor->position && finish_or_repeat(&cursor->root)) {
    cursor->report_ready = true;
    cursor->status = TC_QUERY_FINISHED;
  } else if (!cursor->position) cursor->position = &cursor->root;
  query_check_source(cursor);
  return cursor->status;
}

bool tc_query_take_report(tc_query_cursor *cursor, tc_call_report *report) {
  if (!cursor || !cursor->report_ready || !report || !query_check_source(cursor)) return false;
  *report = cursor->root.result;
  cursor->report_ready = false;
  return true;
}

bool tc_query_take_scopes(tc_query_cursor *cursor, TcDerivationScopes *scopes) {
  if (!cursor || cursor->status != TC_QUERY_FINISHED || !scopes) return false;
  *scopes = cursor->root.scopes;
  cursor->root.scopes = (TcDerivationScopes){0};
  return true;
}

void tc_query_close(tc_query_cursor *cursor) {
  if (!cursor) return;
  discard_query(cursor);
  if (cursor->report_ready) tc_call_report_free(&cursor->root.result);
  tc_derivation_scopes_free(&cursor->root.scopes);
  free(cursor);
}

void tc_call_report_free(tc_call_report *report) {
  for (size_t i = 0; i < report->nevidence; ++i) free_step(&report->evidence[i]);
  free(report->evidence);
  free(report->answers);
  free(report->representative);
  for (size_t i = 0; i < report->ncontexts; ++i) free(report->contexts[i]);
  free(report->contexts);
  free(report->commit.replaced);
  free(report->commit.made);
  *report = (tc_call_report){0};
}

#include "tcalc_admission.inc"
