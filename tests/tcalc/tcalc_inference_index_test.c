/* One index for all questions over a list of inferences that grows. After each
 * new inference every question has the same search with the index that has grown
 * as with one that is made for it alone: the same verdict, answers and steps.
 * It also has the same answers as a search in which each question of a premise
 * keeps its whole context, for which the index does not say what it needs.
 * The inferences are drawn at random: with and without premises, below new
 * names, with assumptions that a question reaches only through other judgments,
 * and with calls between judgments in both directions. In some of the programs
 * a goal can be an absence. */
#include "tcalc_frontier.h"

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

static tc_call_report answers(const tr_state *state, size_t nrules, uint32_t judgment, tr_term input,
                              const tc_assumption *context, size_t count, bool own_names, TcInferenceIndex *index) {
  TcInputViews views = {.own_names = own_names, .index = index};
  tc_query_cursor *cursor = tc_query_open_views(state, rule, nrules, judgment, input, context, count, WORK, NULL,
                                                NULL, 0, NULL, (tc_query_candidates){0}, views);
  REQUIRE(cursor);
  while (tc_query_advance(cursor, SIZE_MAX, NULL) == TC_QUERY_PAUSED) {}
  tc_call_report report;
  REQUIRE(tc_query_take_report(cursor, &report));
  tc_query_close(cursor);
  return report;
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

static void check_programs(void) {
  size_t answered = 0, refused = 0, others = 0;
  for (uint32_t program = 0; program < PROGRAMS; ++program) {
    tr_state *state = tr_state_new(terms);
    TcInferenceIndex *index = tc_inference_index_new();
    REQUIRE(state && index);
    tc_assumption context[4];
    for (size_t i = 0; i < 4; ++i) {
      uint32_t known = JUDGMENTS - FACTS + draw(FACTS);
      context[i] = (tc_assumption){known, known, arguments(tr_name(terms, draw(NAMES))),
                                   arguments(draw(2) ? tr_name(terms, draw(NAMES)) : constant())};
    }
    uint32_t taken = 0;
    for (uint32_t n = 1; n <= RULES; ++n) {
      make_rule(n - 1, program % 4 == 0);
      /* several can come between two questions */
      if (draw(3) == 0 && n < RULES) continue;
      taken = n;
      for (uint32_t judgment = 0; judgment < JUDGMENTS; ++judgment) {
        tr_term input = arguments(draw(3) ? tr_name(terms, draw(NAMES)) : around(constant()));
        bool own_names = draw(4) != 0;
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
      }
    }
    REQUIRE(taken == RULES);
    tc_inference_index_free(index);
    tr_state_free(state);
  }
  REQUIRE(answered > 300 && refused > 300 && others > 100);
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
  check_order();
  check_absence();
  tr_ctx_free(terms);
  puts("PASS tcalc_inference_index_test");
  return 0;
}
