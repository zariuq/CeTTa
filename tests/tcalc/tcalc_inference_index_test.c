/* One index for all questions over a list of inferences that grows. After each
 * new inference every question has the same search with the index that has grown
 * as with one that is made for it alone: the same verdict, answers and steps.
 * It also has the same answers as a search in which each question of a premise
 * keeps its whole context, for which the index does not say what it needs.
 * The inferences are drawn at random: with and without premises, below new
 * names, with assumptions that a question reaches only through other judgments,
 * and with calls between judgments in both directions. In some of the programs
 * a goal can be an absence. In some, the terms that only the questions of before
 * had are dropped, and the next questions have others with the same numbers. The
 * same holds where the list also gets shorter, others come in the place of those
 * that are gone, and no question looks for some of them. If the index keeps the
 * answers of the questions as well, a search over one of two stores, whose atoms
 * come and go, has the same answers as one that begins with nothing. Where the
 * table of terms has no room at some point of a search, that search has no
 * verdict. In the last programs a question drops the terms that it does not need
 * any more while it is still open, and it has the same answers as one that keeps
 * all of them. */
#include "tcalc_frontier.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdio.h>
#include <stdlib.h>

enum { JUDGMENTS = 9, FACTS = 3, RULES = 24, PROGRAMS = 60, NAMES = 3, WORK = 300, MANY = 3000 };

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_inference_index_test: line %d: %s\n", __LINE__, #what); exit(1); } \
} while (0)

static uint64_t seed = 20261224;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

typedef struct {
  tc_call_goal goal[3];
  tc_scope scope;
} rule_body;

static tr_ctx *terms;
static tc_call_rule rule[MANY];
static rule_body body[RULES];
static bool cited[RULES];   /* no question looks for this inference */

static tr_term arguments(tr_term value) { return tr_app(terms, tr_symbol(terms, "arguments", 1), &value); }

static tr_term constant(void) {
  static const char *const name[] = {"a", "b", "c", "d"};
  return tr_const(terms, name[draw(4)]);
}

static tr_term around(tr_term value) { return tr_app(terms, tr_symbol(terms, draw(2) ? "f" : "g", 1), &value); }

/* A part of the conclusion or of a premise. The local 0 is the one of the input. */
static tr_term input_of(bool fresh) {
  if (fresh && draw(2)) return tr_fresh(terms, 0);
  tr_term value = draw(4) ? tr_local(terms, 0) : constant();
  return draw(4) ? value : around(value);
}

/* The judgments behind the first ones are those of assumptions. */
static void make_rule(uint32_t i, bool absences) {
  rule_body *b = &body[i];
  *b = (rule_body){0};
  tc_call_rule *r = &rule[i];
  *r = (tc_call_rule){.judgment = draw(JUDGMENTS - FACTS), .goals = b->goal, .ngoals = draw(3)};
  bool general = r->ngoals || draw(4) == 0;
  tr_term pattern = general ? tr_local(terms, 0) : constant();
  if (draw(3) == 0) pattern = around(pattern);
  r->locals = general;
  r->fresh = r->ngoals && draw(3) == 0;
  r->input = arguments(pattern);
  r->output = r->ngoals || !general ? arguments(constant()) : arguments(tr_local(terms, 0));
  for (size_t k = 0; k < r->ngoals; ++k) {
    tc_call_goal *g = &b->goal[k];
    bool absent = absences && draw(12) == 0;
    g->kind = absent ? TC_CALL_ABSENT : TC_CALL_PREMISE;
    /* mostly the next judgment, so an assumption is far from many questions */
    g->as.call.judgment = draw(4) ? r->judgment + 1 : draw(JUDGMENTS);
    g->as.call.input = arguments(input_of(r->fresh));
    if (absent) continue;
    if (draw(8)) {
      g->as.call.output = arguments(tr_local(terms, r->locals));
      if (draw(2)) r->output = g->as.call.output;
      ++r->locals;
    } else g->as.call.output = arguments(constant());
    if (r->fresh && !g->as.call.nscope && draw(2)) {
      uint32_t known = JUDGMENTS - FACTS + draw(FACTS);
      b->scope = (tc_scope){.kind = TC_SCOPE_WITH,
                            .with = {known, known, arguments(tr_fresh(terms, 0)), arguments(draw(2) ? constant() : tr_local(terms, 0))}};
      g->as.call.scope = &b->scope;
      g->as.call.nscope = 1;
    }
  }
}

static tr_term offered; /* the values that a search can choose, or none */

static tc_query_cursor *search(const tr_state *state, size_t nrules, uint32_t judgment, tr_term input,
                               const tc_assumption *context, size_t count, size_t work, TcInputViews views) {
  tc_query_cursor *cursor = tc_query_open_views(state, rule, nrules, judgment, input, context, count, work, NULL,
                                                NULL, 0, NULL, (tc_query_candidates){.values = offered}, views);
  REQUIRE(cursor);
  return cursor;
}

static tc_call_report report_at_end(tc_query_cursor *cursor) {
  while (tc_query_advance(cursor, SIZE_MAX, NULL) == TC_QUERY_PAUSED) {}
  tc_call_report report;
  REQUIRE(tc_query_take_report(cursor, &report));
  tc_query_close(cursor);
  return report;
}

static tc_call_report report_of(const tr_state *state, size_t nrules, uint32_t judgment, tr_term input,
                                const tc_assumption *context, size_t count, TcInputViews views) {
  return report_at_end(search(state, nrules, judgment, input, context, count, WORK, views));
}

static tc_call_report answers(const tr_state *state, size_t nrules, uint32_t judgment, tr_term input,
                              const tc_assumption *context, size_t count, bool own_names, TcInferenceIndex *index) {
  return report_of(state, nrules, judgment, input, context, count, (TcInputViews){.own_names = own_names, .index = index});
}

static tr_verdict verdict_of(const tr_state *state, size_t nrules, uint32_t judgment, tr_term input, TcInferenceIndex *index) {
  tc_call_report report = answers(state, nrules, judgment, input, NULL, 0, true, index);
  tr_verdict verdict = report.verdict;
  tc_call_report_free(&report);
  return verdict;
}

static void compare(const tc_call_report *a, const tc_call_report *b) {
  REQUIRE(a->verdict == b->verdict);
  REQUIRE(a->nrequests == b->nrequests);
  REQUIRE(a->nevidence == b->nevidence);
  REQUIRE(a->nanswers == b->nanswers);
  for (size_t i = 0; i < a->nanswers; ++i) REQUIRE(a->answers[i] == b->answers[i]);
  for (size_t i = 0; i < a->nevidence; ++i) {
    const tc_call_evidence *x = &a->evidence[i], *y = &b->evidence[i];
    REQUIRE(x->rule == y->rule && x->judgment == y->judgment && x->input == y->input && x->output == y->output);
    REQUIRE(x->nparents == y->nparents && x->ncontext == y->ncontext);
  }
}

static bool settled(const tc_call_report *report) { return report->verdict == TR_ADMITTED || report->verdict == TR_REFUSED; }

/* Whether b has every output of a. */
static bool outputs_within(const tc_call_report *a, const tc_call_report *b) {
  for (size_t i = 0; i < a->nanswers; ++i) {
    size_t j = 0;
    while (j < b->nanswers && b->evidence[b->answers[j] - 1].output != a->evidence[a->answers[i] - 1].output) ++j;
    if (j == b->nanswers) return false;
  }
  return true;
}

typedef struct { const tc_assumption *context; size_t ncontext; uint32_t rules; } kept_terms;

static bool keep(TcRetainer *kept, tr_term input, tr_term output) {
  return (!input || tc_retain_term(kept, input)) && (!output || tc_retain_term(kept, output));
}

static bool keep_terms(TcRetainer *kept, const void *data) {
  const kept_terms *all = data;
  bool ok = true;
  for (size_t i = 0; ok && i < all->ncontext; ++i) ok = keep(kept, all->context[i].input, all->context[i].output);
  for (uint32_t i = 0; ok && i < all->rules; ++i) {
    ok = keep(kept, rule[i].input, rule[i].output);
    for (size_t k = 0; ok && k < rule[i].ngoals; ++k) {
      const tc_call_goal *g = &rule[i].goals[k];
      ok = keep(kept, g->as.call.input, g->as.call.output);
      for (size_t j = 0; ok && j < g->as.call.nscope; ++j)
        ok = keep(kept, g->as.call.scope[j].with.input, g->as.call.scope[j].with.output);
    }
  }
  return ok;
}

static void check_programs(void) {
  size_t answered = 0, refused = 0, others = 0;
  for (uint32_t program = 0; program < PROGRAMS; ++program) {
    tr_state *states[2] = {tr_state_new(terms), tr_state_new(terms)};
    TcInferenceIndex *index = tc_inference_index_new();
    REQUIRE(states[0] && states[1] && index);
    tr_state_set_eta(states[1], true);
    tc_assumption context[4];
    for (size_t i = 0; i < 4; ++i) {
      uint32_t known = JUDGMENTS - FACTS + draw(FACTS);
      context[i] = (tc_assumption){known, known, arguments(tr_name(terms, draw(NAMES))),
                                   arguments(draw(2) ? tr_name(terms, draw(NAMES)) : constant())};
    }
    uint32_t taken = 0;
    for (uint32_t n = 1; n <= RULES; ++n) {
      make_rule(n - 1, program % 4 == 0);
      if (program % 3 == 0 && draw(4) == 0) rule[n - 1].output = arguments(tr_local(terms, rule[n - 1].locals++));
      /* several can come between two questions */
      if (draw(3) == 0 && n < RULES) continue;
      taken = n;
      for (uint32_t judgment = 0; judgment < JUDGMENTS; ++judgment) {
        tr_term input = arguments(draw(3) ? tr_name(terms, draw(NAMES)) : around(constant()));
        bool own_names = draw(4) != 0;
        const tr_state *state = states[draw(4) == 0];
        offered = draw(4) ? TR_NONE : tr_app(terms, tr_symbol(terms, "values", 1), (tr_term[]){tr_const(terms, "a")});
        tc_call_report grown = answers(state, n, judgment, input, context, 4, own_names, index);
        tc_call_report made = answers(state, n, judgment, input, context, 4, own_names, NULL);
        compare(&grown, &made);
        if (own_names) {
          tc_call_report whole = answers(state, n, judgment, input, context, 4, false, index);
          if (settled(&grown) && settled(&whole)) {
            REQUIRE(grown.verdict == whole.verdict);
            REQUIRE(outputs_within(&grown, &whole) && outputs_within(&whole, &grown));
          }
          tc_call_report_free(&whole);
        }
        if (grown.verdict == TR_ADMITTED) ++answered;
        else if (grown.verdict == TR_REFUSED) ++refused;
        else ++others;
        tc_call_report_free(&grown);
        tc_call_report_free(&made);
        if (program % 2) REQUIRE(tc_terms_collect_from(tr_ctx_table(terms), 1, keep_terms, &(kept_terms){context, 4, n}));
      }
      offered = TR_NONE;
    }
    REQUIRE(taken == RULES);
    tc_inference_index_free(index);
    tr_state_free(states[0]);
    tr_state_free(states[1]);
  }
  REQUIRE(answered > 300 && refused > 300 && others > 100);
}

static bool only_cited(void *data, size_t inference) { return ((const bool *)data)[inference]; }

static void check_shorter_lists(void) {
  size_t answered = 0, refused = 0;
  for (uint32_t program = 0; program < PROGRAMS; ++program) {
    tr_state *state = tr_state_new(terms);
    TcInferenceIndex *index = tc_inference_index_new();
    REQUIRE(state && index);
    TcInputViews grown = {.own_names = true, .step_by_step = program % 2, .only_cited = only_cited, .data = cited, .index = index};
    TcInputViews alone = grown;
    alone.index = NULL;
    uint32_t n = 0;
    for (uint32_t turn = 0; turn < 3 * RULES; ++turn) {
      if (n && (n == RULES || draw(3) == 0)) {
        uint32_t left = n - 1 - draw(n < 4 ? n : 4);
        tc_inference_index_shorten(index, left, n);
        n = left;
      }
      for (uint32_t some = draw(4); some && n < RULES; --some, ++n) {
        make_rule(n, program % 4 == 0);
        cited[n] = draw(2);
      }
      if (draw(4) == 0) continue;
      for (uint32_t judgment = 0; judgment < JUDGMENTS - FACTS; ++judgment) {
        tr_term input = arguments(draw(3) ? around(constant()) : constant());
        tc_call_report a = report_of(state, n, judgment, input, NULL, 0, grown), b = report_of(state, n, judgment, input, NULL, 0, alone);
        compare(&a, &b);
        if (a.verdict == TR_ADMITTED) ++answered;
        else if (a.verdict == TR_REFUSED) ++refused;
        tc_call_report_free(&a);
        tc_call_report_free(&b);
      }
    }
    tc_inference_index_free(index);
    tr_state_free(state);
  }
  REQUIRE(answered > 300 && refused > 300);
}

/* Atoms that the inferences read, or that no inference reads. */
static tr_term atom(void) { return draw(5) ? around(constant()) : draw(2) ? constant() : tr_const(terms, "e"); }

/* Some of the inferences get a premise that reads an atom, which gives a value to a new local or not. */
static void read_atoms(uint32_t i) {
  tc_call_rule *r = &rule[i];
  if (r->ngoals == 3 || draw(3)) return;
  bool gives = draw(3) != 0;
  tr_term local = tr_local(terms, r->locals);
  tr_term pattern = gives ? draw(4) ? around(local) : local : r->locals ? around(input_of(r->fresh)) : atom();
  body[i].goal[r->ngoals++] = (tc_call_goal){.kind = TC_CALL_READ, .as.read.pattern = pattern};
  r->locals += gives;
  if (gives && draw(2)) r->output = arguments(local);
}

/* An atom goes, or one comes, or both. It can have an unknown. In a store that does not remember which numbers its atoms
 * have had, a new one can have the number of one that is gone. */
static void change_atoms(tr_state *store, bool remembers) {
  tr_use take = {0};
  size_t count = tr_present_count(store);
  if (count && draw(2))
    for (size_t left = 1 + (draw(2) ? count - 1 : draw((uint32_t)count)); left; --left) take.occ = tr_next_present(store, take.occ, &take.pattern);
  bool open = draw(16) == 0;
  tr_make make = {.label = open ? around(tr_local(terms, 0)) : atom(), .id = remembers || draw(2) ? 0 : take.occ};
  if (take.occ) REQUIRE(tr_fire(store, &(tr_firing){.takes = &take, .ntakes = 1}, NULL) == TR_ADMITTED);
  if (count < 6 && draw(3)) REQUIRE(tr_fire(store, &(tr_firing){.locals = open, .makes = &make, .nmakes = 1}, NULL) == TR_ADMITTED);
}

/* What the views say, by the number that they have for it. */
static uint64_t edition;
static bool wants_first(void *data, uint32_t judgment) { return (void)data, (judgment + edition) % 3 == 0; }
static size_t few_units(void *data, size_t inference) { return (void)data, edition % 2 && inference % 3 ? 16 : 0; }

/* Nothing is formed that speaks of `d`. All else is, and asks nothing. */
enum { ASKS_NOTHING = 1 };
static tr_verdict forms(void *data, const TcFormationStep *step, size_t *work, uint32_t *number) {
  (void)data, (void)work;
  *number = ASKS_NOTHING;
  tr_term without[] = {arguments(tr_const(terms, "d")), arguments(tr_app(terms, tr_symbol(terms, "f", 1), (tr_term[]){tr_const(terms, "d")}))};
  for (size_t i = 0; i < step->nstated; ++i)
    for (size_t k = 0; k < 2; ++k)
      if (step->stated[i].input == without[k] || step->stated[i].output == without[k]) return TR_REFUSED;
  return TR_ADMITTED;
}

typedef struct {
  const tr_state *store;
  uint32_t judgment, nrules;
  tr_term input;
  const tc_assumption *context;
  size_t ncontext;
  TcInputViews views;
} question;

static tc_query_cursor *ask(const question *q, size_t work, bool alone) {
  TcInputViews views = q->views;
  if (alone) views.index = NULL, views.edition = 0, views.room = NULL;
  return search(q->store, q->nrules, q->judgment, q->input, q->context, q->ncontext, work, views);
}

/* What is found without the answers of earlier questions is found with them. The other way round it can cost more units,
 * and where these say which of several answers comes first, another one can lead nowhere. */
static void check_answers(const question *q, tc_call_report with, size_t *answered, size_t *refused) {
  enum { ENOUGH = 20000 };
  tc_call_report without = report_at_end(ask(q, WORK, true));
  if (settled(&with) && !settled(&without)) {
    tc_call_report_free(&without);
    without = report_at_end(ask(q, ENOUGH, true));
    REQUIRE(without.verdict != TR_NO_VERDICT || (q->views.first && edition % 2));
  }
  if (settled(&without)) {
    REQUIRE(with.verdict == without.verdict);
    if (!q->views.first) REQUIRE(outputs_within(&with, &without) && outputs_within(&without, &with));
    *(without.verdict == TR_ADMITTED ? answered : refused) += 1;
  }
  tc_call_report_free(&with);
  tc_call_report_free(&without);
}

static void put(tr_state *store, tr_term atom, tr_occ number, uint32_t unknowns) {
  tr_make make = {.label = atom, .id = number};
  REQUIRE(tr_fire(store, &(tr_firing){.locals = unknowns, .makes = &make, .nmakes = 1}, NULL) == TR_ADMITTED);
}

static bool of_assumptions(void *data, uint32_t judgment) { return (void)data, judgment == 3; }

/* An inference for the question whether an atom is there. The same question has another answer in another store, in one
 * whose atom has the number of one that is gone, beside an atom with an unknown, when an inference or all of them have
 * gone, and under other assumptions. */
static void check_kept_answer_of_one(void) {
  tr_term f[4], none = arguments(tr_const(terms, "b"));
  for (uint32_t i = 0; i < 4; ++i)
    f[i] = tr_app(terms, tr_symbol(terms, "f", 1), (tr_term[]){i < 3 ? tr_const(terms, (const char *[]){"a", "b", "c"}[i]) : tr_local(terms, 0)});
  body[0].goal[0] = (tc_call_goal){.kind = TC_CALL_READ, .as.read.pattern = f[0]};
  body[1].goal[0] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {.judgment = 3, .input = none, .output = none}};
  for (uint32_t i = 0; i < 2; ++i)
    rule[i] = (tc_call_rule){.judgment = i + 1, .input = none, .output = none, .goals = body[i].goal, .ngoals = 1};
  TcInferenceIndex *index = tc_inference_index_new();
  tr_state *stores[2] = {tr_state_new(terms), tr_state_new(terms)};
  REQUIRE(index && stores[0] && stores[1]);
  size_t answered = 0, refused = 0;
  question q = {.nrules = 2, .judgment = 1, .input = none, .views = {.own_names = true, .only_answers = true, .index = index, .edition = 1}};
#define SAYS(in, said) do { \
  tc_call_report report = (q.store = (in), report_at_end(ask(&q, WORK, false))); \
  REQUIRE(report.verdict == (said)); \
  check_answers(&q, report, &answered, &refused); \
} while (0)
  for (uint32_t i = 0; i < 2; ++i) put(stores[i], f[i], 0, 0), put(stores[i], f[2], 0, 0);
  for (uint32_t i = 0; i < 4; ++i) SAYS(stores[i % 2], i % 2 ? TR_REFUSED : TR_ADMITTED);
  for (uint32_t i = 0; i < 4; ++i) {
    tr_state *borrows = tr_state_fork_frame(stores[i % 2]);
    REQUIRE(borrows);
    SAYS(borrows, i % 2 ? TR_REFUSED : TR_ADMITTED);
    tr_state_free(borrows);
  }
  put(stores[1], f[3], 0, 1);
  SAYS(stores[1], TR_ADMITTED);
  for (uint32_t i = 0; i < 2; ++i) tr_state_free(stores[i]);

  tr_state *store = tr_state_new(terms);
  REQUIRE(store);
  tr_state_set_born_ledger(store, false);
  put(store, f[0], 1, 0);
  SAYS(store, TR_ADMITTED);
  REQUIRE(tr_fire(store, &(tr_firing){.takes = &(tr_use){f[0], 1}, .ntakes = 1}, NULL) == TR_ADMITTED);
  put(store, f[1], 1, 0);
  SAYS(store, TR_REFUSED);

  rule[2] = (tc_call_rule){.judgment = 1, .input = none, .output = none};
  q.nrules = 3;
  SAYS(store, TR_ADMITTED);
  tc_inference_index_shorten(index, q.nrules = 2, 3);
  SAYS(store, TR_REFUSED);
  put(store, f[0], 2, 0);
  SAYS(store, TR_ADMITTED);
  tc_inference_index_shorten(index, q.nrules = 0, 2);
  SAYS(store, TR_REFUSED);
  q.nrules = 2;
#undef SAYS

  /* The first answer of a premise leads nowhere, so all its answers are asked for in a second search. Before that one
   * begins, another search has so many assumptions that a table of its own is for those of the next one, which asks for the
   * same under other assumptions. */
  enum { ASSUMPTIONS = 70000 };
  tr_term elsewhere = arguments(f[0]), input = none;
  tc_assumption *many = malloc(ASSUMPTIONS * sizeof *many);
  tc_assumption helps[2] = {{3, 3, none, elsewhere}, {3, 3, none, none}}, others[2] = {{3, 3, none, elsewhere}, {3, 3, elsewhere, none}};
  REQUIRE(many);
  for (uint32_t i = 0; i < ASSUMPTIONS; ++i) many[i] = (tc_assumption){3, 3, input = arguments(input), none};
  q.judgment = 2;
  question under[3] = {q, q, q};
  for (uint32_t i = 0; i < 3; ++i) {
    under[i].context = (const tc_assumption *[]){helps, many, others}[i];
    under[i].ncontext = i == 1 ? ASSUMPTIONS : 2;
  }
  under[0].views.first = of_assumptions;
  under[0].views.again = WORK;
  tc_query_cursor *first = ask(&under[0], WORK, false);
  for (uint32_t i = 1; i < 3; ++i) {
    tc_call_report report = report_at_end(ask(&under[i], WORK, false));
    REQUIRE(report.verdict == TR_REFUSED);
    tc_call_report_free(&report);
  }
  tc_call_report report = report_at_end(first);
  REQUIRE(report.verdict == TR_ADMITTED);
  tc_call_report_free(&report);
  free(many);
  tr_state_free(store);
  tc_inference_index_free(index);
}

/* Two searches over the same inferences and over two stores take turns, a unit each time. What the second premise asks for
 * rests on an atom that only one of the stores has. */
static void check_stores_in_turn(void) {
  tr_term there = tr_const(terms, "a"), none = arguments(tr_const(terms, "b"));
  rule_body reads = {.goal[0] = {.kind = TC_CALL_READ, .as.read.pattern = there}}, asks = {0};
  for (uint32_t i = 0; i < 2; ++i)
    asks.goal[i] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {.judgment = i, .input = none, .output = none}};
  rule[0] = (tc_call_rule){.judgment = 0, .input = none, .output = none};
  rule[1] = (tc_call_rule){.judgment = 1, .input = none, .output = none, .goals = reads.goal, .ngoals = 1};
  rule[2] = (tc_call_rule){.judgment = 2, .input = none, .output = none, .goals = asks.goal, .ngoals = 2};
  for (uint32_t has = 0; has < 2; ++has) {
    TcInferenceIndex *index = tc_inference_index_new();
    tr_state *store[2] = {tr_state_new(terms), tr_state_new(terms)};
    REQUIRE(index && store[0] && store[1]);
    tc_query_cursor *one[2];
    bool goes_on[2] = {true, true};
    for (uint32_t i = 0; i < 2; ++i) {
      put(store[i], i == has ? there : none, 0, 0);
      one[i] = ask(&(question){.store = store[i], .nrules = 3, .judgment = 2, .input = none,
                               .views = {.own_names = true, .only_answers = true, .index = index, .edition = 1}}, WORK, false);
    }
    while (goes_on[0] || goes_on[1])
      for (uint32_t i = 0; i < 2; ++i) goes_on[i] = goes_on[i] && tc_query_advance(one[i], 1, NULL) == TC_QUERY_PAUSED;
    for (uint32_t i = 0; i < 2; ++i) {
      tc_call_report report = report_at_end(one[i]);
      REQUIRE(report.verdict == (i == has ? TR_ADMITTED : TR_REFUSED));
      tc_call_report_free(&report);
    }
    tc_inference_index_free(index);
    for (uint32_t i = 0; i < 2; ++i) tr_state_free(store[i]);
  }
}

/* Most of the questions may leave a few terms or none. Then they take answers of those before them, and what they leave
 * for the next ones can speak of terms that go. */
static void check_kept_answers(void) {
  size_t answered = 0, refused = 0;
  for (uint32_t program = 0; program < PROGRAMS; ++program) {
    tr_state *store[2] = {tr_state_new(terms), tr_state_new(terms)};
    TcInferenceIndex *index = tc_inference_index_new();
    TcTermRoom room = {.bytes = program % 3 ? (size_t)1 << (6 + draw(8)) : 0};
    REQUIRE(tc_terms_collect_from(tr_ctx_table(terms), 1, keep_terms, &(kept_terms){0})); /* those of the programs before */
    REQUIRE(store[0] && store[1] && index);
    tr_state_set_born_ledger(store[1], false);
    edition = 1;
    tc_assumption context[4];
    for (size_t i = 0; i < 4; ++i) {
      uint32_t known = JUDGMENTS - FACTS + draw(FACTS);
      context[i] = (tc_assumption){known, known, arguments(draw(2) ? tr_name(terms, draw(NAMES)) : constant()), arguments(constant())};
    }
    uint32_t n = 0;
    for (uint32_t turn = 0; turn < 3 * RULES; ++turn) {
      if (n && draw(n == RULES ? 4 : 24) == 0) {
        uint32_t left = draw(4) ? n - 1 - draw(n < 4 ? n : 4) : 0;
        tc_inference_index_shorten(index, left, n);
        n = left;
      }
      for (uint32_t some = turn ? n > 4 ? draw(2) : draw(6) : RULES / 3; some && n < RULES; --some, ++n) {
        make_rule(n, program % 4 == 0);
        read_atoms(n);
        cited[n] = draw(6) == 0;
      }
      if (draw(2)) {
        uint32_t of = draw(2);
        change_atoms(store[of], of == 0);
      }
      if (draw(12) == 0) ++edition;
      uint32_t mostly = draw(2);
      bool frames = draw(4) == 0; /* the searches begin from states that borrow the atoms of a store */
      question both[2];
      for (uint32_t i = 0; i < 12; ++i) {
        question *q = &both[i % 2];
        *q = (question){.store = store[draw(8) ? mostly : draw(2)], .nrules = n, .judgment = draw(JUDGMENTS - FACTS)};
        q->input = arguments(draw(3) ? around(constant()) : draw(4) ? constant() : tr_name(terms, draw(NAMES)));
        if (draw(3) == 0) q->context = context, q->ncontext = 4;
        q->views = (TcInputViews){.own_names = true, .only_cited = only_cited, .data = cited, .index = index, .edition = edition,
                                  .only_answers = draw(8) != 0, .first = draw(2) ? NULL : wants_first, .allowance = few_units,
                                  .asks = draw(3) ? NULL : forms, .asks_nothing = ASKS_NOTHING, .room = draw(3) ? &room : NULL};
        room.behind = 0;
        room.credit = WORK;
        tr_state *frame = frames ? tr_state_fork_frame(q->store) : NULL;
        REQUIRE(!frames || frame);
        if (frame) q->store = frame;
        if (!frame && i % 2) { /* two searches over the same inferences take turns */
          tc_query_cursor *one = ask(&both[0], WORK, false), *other = ask(q, WORK, false);
          while (tc_query_advance(one, draw(8), NULL) == TC_QUERY_PAUSED && tc_query_advance(other, draw(8), NULL) == TC_QUERY_PAUSED) {}
          check_answers(&both[0], report_at_end(one), &answered, &refused);
          check_answers(q, report_at_end(other), &answered, &refused);
        } else check_answers(q, report_at_end(ask(q, WORK, false)), &answered, &refused);
        tr_state_free(frame);
      }
    }
    tc_inference_index_free(index);
    tr_state_free(store[0]);
    tr_state_free(store[1]);
  }
  REQUIRE(answered > 300 && refused > 300);
}

/* A question that nothing answers is asked first, and its terms are gone before the next one. In that one the premise
 * asks for a function at an argument, and what comes out has to be computed further. More terms are made before it each
 * time, so what has to be computed has another of the numbers of the first question's terms: something is applied in those
 * as well, but nothing can be computed. */
static void check_dropped_terms(void) {
  tr_term a = tr_const(terms, "a"), known = tr_app(terms, tr_symbol(terms, "p", 1), &a);
  tr_term parts[2] = {tr_local(terms, 0), tr_local(terms, 1)};
  uint32_t apply = tr_symbol(terms, "@apply", 2), pair = tr_symbol(terms, "pair", 2);
  rule_body goal = {.goal[0] = {.kind = TC_CALL_PREMISE,
                            .as.call = {.judgment = 1, .input = arguments(tr_app(terms, apply, parts)), .output = arguments(a)}}};
  rule[0] = (tc_call_rule){.judgment = 0, .locals = 2, .input = arguments(tr_app(terms, pair, parts)), .output = arguments(a),
                           .goals = goal.goal, .ngoals = 1};
  rule[1] = (tc_call_rule){.judgment = 1, .input = arguments(known), .output = arguments(a)};
  tr_state *state = tr_state_new(terms);
  TcInferenceIndex *index = tc_inference_index_new();
  REQUIRE(state && index);
  REQUIRE(tc_terms_collect_from(tr_ctx_table(terms), 1, keep_terms, &(kept_terms){.rules = 2}));
  for (uint32_t before = 0; before < 24; ++before) {
    tr_term other = tr_lam(terms, tr_app(terms, apply, (tr_term[]){tr_bvar(terms, 0), tr_const(terms, "b")}));
    for (uint32_t i = 0; i < 48; ++i) other = tr_app(terms, tr_symbol(terms, "f", 1), &other);
    REQUIRE(verdict_of(state, 2, 1, arguments(other), index) == TR_REFUSED);
    REQUIRE(tc_terms_collect_from(tr_ctx_table(terms), 1, keep_terms, &(kept_terms){.rules = 2}));
    other = a;
    for (uint32_t i = 0; i < before; ++i) other = tr_app(terms, tr_symbol(terms, "f", 1), &other);
    tr_term bound = tr_bvar(terms, 0), at_itself[2] = {bound, tr_lam(terms, bound)}, at_a[2] = {bound, tr_const(terms, "a")};
    tr_term inside = tr_app(terms, apply, at_a);
    tr_term given[2] = {tr_lam(terms, tr_app(terms, apply, at_itself)), tr_lam(terms, tr_app(terms, tr_symbol(terms, "p", 1), &inside))};
    REQUIRE(verdict_of(state, 2, 0, arguments(tr_app(terms, pair, given)), index) == TR_ADMITTED);
    REQUIRE(tc_terms_collect_from(tr_ctx_table(terms), 1, keep_terms, &(kept_terms){.rules = 2}));
  }
  tc_inference_index_free(index);
  tr_state_free(state);
}

/* From the look at this inference on the table has no room for another term. */
typedef struct { uint32_t looks, last; } room_left;

static bool look(void *data, size_t inference) {
  room_left *room = data;
  (void)inference;
  if (++room->looks == room->last) tr_ctx_table(terms)->failed = true;
  return false;
}

/* Whatever a search finds after that, an answer or that there is none, can rest on a term that is missing. */
static void check_missing_terms(void) {
  size_t settled_without = 0, ended = 0;
  for (uint32_t program = 0; program < PROGRAMS; ++program) {
    tr_state *state = tr_state_new(terms);
    REQUIRE(state);
    for (uint32_t n = 0; n < RULES; ++n) make_rule(n, program % 4 == 0);
    for (uint32_t judgment = 0; judgment < JUDGMENTS - FACTS; ++judgment) {
      tr_term input = arguments(draw(3) ? around(constant()) : constant());
      room_left enough = {0};
      TcInputViews views = {.own_names = true, .step_by_step = program % 2, .only_cited = look, .data = &enough};
      tc_call_report whole = report_of(state, RULES, judgment, input, NULL, 0, views);
      settled_without += settled(&whole);
      for (uint32_t last = 1; last <= enough.looks; last += 1 + draw(1 + enough.looks / 32)) {
        room_left some = {.last = last};
        views.data = &some;
        tc_call_report report = report_of(state, RULES, judgment, input, NULL, 0, views);
        REQUIRE(report.verdict == TR_BUDGET_EXHAUSTED && tr_ctx_limit(terms) == TR_MEMORY);
        REQUIRE(outputs_within(&report, &whole));
        tc_call_report_free(&report);
        tr_ctx_table(terms)->failed = false;
        ++ended;
      }
      tc_call_report_free(&whole);
    }
    tr_state_free(state);
  }
  REQUIRE(settled_without > 200 && ended > 1000);
}

/* A question that may leave a few terms or none (TcTermRoom) has the answers of one that keeps them all, and it needs no
 * more units. Its own terms, the context and the inferences are those of others, and nobody says that they are needed. */
static void check_room(void) {
  size_t answered = 0, refused = 0;
  uint64_t before = tc_terms_mark(tr_ctx_table(terms)).collections;
  for (uint32_t program = 0; program < 4 * PROGRAMS; ++program) {
    tr_state *state = tr_state_new(terms);
    TcInferenceIndex *index = tc_inference_index_new();
    REQUIRE(state && index);
    for (uint32_t i = 0; i < RULES; ++i) make_rule(i, program % 4 == 0);
    tc_assumption context[4];
    for (size_t i = 0; i < 4; ++i) {
      uint32_t known = JUDGMENTS - FACTS + draw(FACTS);
      context[i] = (tc_assumption){known, known, arguments(tr_name(terms, draw(NAMES))),
                                   arguments(draw(2) ? tr_name(terms, draw(NAMES)) : constant())};
    }
    TcTermRoom room = {.bytes = program % 3 ? (size_t)1 << (6 + draw(8)) : 0};
    for (uint32_t judgment = 0; judgment < JUDGMENTS; ++judgment) {
      tr_term input = arguments(draw(3) ? tr_name(terms, draw(NAMES)) : around(constant()));
      TcInputViews views = {.own_names = true, .only_answers = draw(4) != 0};
      tc_call_report kept = report_of(state, RULES, judgment, input, context, 4, views);
      views.index = index;
      views.room = &room;
      room.behind = 0;
      room.credit = WORK;
      tc_call_report made = report_of(state, RULES, judgment, input, context, 4, views);
      if (settled(&kept)) {
        REQUIRE(made.verdict == kept.verdict && made.nanswers == kept.nanswers);
        for (size_t i = 0; i < kept.nanswers; ++i)
          REQUIRE(made.evidence[made.answers[i] - 1].output == kept.evidence[kept.answers[i] - 1].output);
        if (!views.only_answers) compare(&kept, &made);
        if (kept.verdict == TR_ADMITTED) ++answered;
        else ++refused;
      }
      tc_call_report_free(&kept);
      tc_call_report_free(&made);
    }
    tc_inference_index_free(index);
    tr_state_free(state);
  }
  REQUIRE(answered > 300 && refused > 300 && tc_terms_mark(tr_ctx_table(terms)).collections - before > 1000);
}

/* The order of the inferences is that of the list, also of those with the same
 * leading atom and of those without one, however long it has become. */
static void check_order(void) {
  tr_state *state = tr_state_new(terms);
  TcInferenceIndex *index = tc_inference_index_new();
  REQUIRE(state && index);
  tr_term asked = arguments(around(tr_const(terms, "a")));
  uint32_t head = tr_term_symbol(terms, tr_term_arg(terms, asked, 0));
  size_t matching = 0, *place = malloc(MANY * sizeof *place);
  REQUIRE(place);
  for (uint32_t i = 0; i < MANY; ++i) {
    char name[16];
    snprintf(name, sizeof name, "k%u", i);
    tr_term local = tr_local(terms, 0), other = tr_const(terms, name);
    bool matches = i % 7 == 0;
    tr_term pattern = !matches ? other : i % 2 ? local : tr_app(terms, head, &local);
    rule[i] = (tc_call_rule){.judgment = i % 5 ? 1 : 0, .locals = matches, .input = arguments(pattern), .output = arguments(other)};
    if (matches && !(i % 5)) place[matching++] = i;
    if (i % 997 && i + 1 != MANY) continue;
    tc_call_report report = answers(state, i + 1, 0, asked, NULL, 0, true, index);
    REQUIRE(report.verdict == TR_ADMITTED && report.nanswers == matching && report.nevidence == matching);
    for (size_t k = 0; k < matching; ++k) REQUIRE(report.evidence[report.answers[k] - 1].rule == place[k]);
    tc_call_report_free(&report);
  }
  free(place);
  tc_inference_index_free(index);
  tr_state_free(state);
}

/* A step below which something is absent keeps the whole context, also when the
 * inference with the absence is the last one to come. */
static void check_absence(void) {
  tr_state *state = tr_state_new(terms);
  TcInferenceIndex *index = tc_inference_index_new();
  REQUIRE(state && index);
  tr_term x = arguments(tr_local(terms, 0)), a = arguments(tr_const(terms, "a")), any = arguments(tr_local(terms, 1));
  for (uint32_t i = 0; i < 3; ++i) {
    body[i].goal[0] = (tc_call_goal){.kind = i < 2 ? TC_CALL_PREMISE : TC_CALL_ABSENT,
                                     .as.call = {.judgment = i + 1, .input = x, .output = i < 2 ? any : TR_NONE}};
    rule[i] = (tc_call_rule){.judgment = i, .locals = 2, .input = x, .output = a, .goals = body[i].goal, .ngoals = 1};
  }
  tc_assumption context[2];
  for (uint32_t i = 0; i < 2; ++i)
    context[i] = (tc_assumption){JUDGMENTS - 1, JUDGMENTS - 1, arguments(tr_name(terms, i)), a};
  for (size_t n = 1; n <= 3; ++n) {
    tc_call_report report = answers(state, n, 0, arguments(tr_name(terms, 0)), context, 2, true, index);
    REQUIRE(report.verdict == (n < 3 ? TR_REFUSED : TR_ADMITTED));
    for (size_t i = 0; i < report.nevidence; ++i) REQUIRE(report.evidence[i].ncontext == 2);
    REQUIRE(report.nevidence == (n < 3 ? 0 : 3));
    tc_call_report_free(&report);
  }
  tc_inference_index_free(index);
  tr_state_free(state);
}

int main(void) {
  terms = tr_ctx_new();
  REQUIRE(terms);
  check_programs();
  check_shorter_lists();
  check_dropped_terms();
  check_missing_terms();
  check_room();
  check_order();
  check_absence();
  check_kept_answer_of_one();
  check_stores_in_turn();
  check_kept_answers();
  tr_ctx_free(terms);
  puts("PASS tcalc_inference_index_test");
  return 0;
}
