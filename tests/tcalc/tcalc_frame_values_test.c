/* The search with values in the frames of inferences against the search in
 * which the solver keeps every frame.
 *
 * Programs of inferences are drawn at random: with premises, equations, guards,
 * members of a collection, computations, names that are opened one below the
 * other or side by side, functions at bound variables, at names and at other
 * terms, assumptions about names. A question is asked in three ways:
 *   with values    the frames keep them as long as they are terms,
 *   with unknowns  every frame has a world, as in a program with collections,
 *   half and half  a computation brings the first collection in the middle.
 * The verdict, the answers and all steps are the same. That is the search in
 * the queue, where a premise is asked when all its terms are known. A search
 * that answers on the stack where it can, and asks with unknowns, has the same
 * answers, and the same verdict if both have come to one. In a part of the
 * programs values are proposed for what no premise determines, and in another
 * part the table of terms is collected after each question, so that its numbers
 * are given to other terms. The derivation of an answer is then replayed in the
 * three ways, also after one of its steps has been changed, and by inferences
 * that leave a part of a premise to its step. No step of an accepted one has a
 * name that it cannot know. Where the table of terms has no room from some step
 * on, nothing is said of a derivation. */
#include "tcalc_frontier.h"
#include "tcalc_pool.h"
#include "tcalc_records.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { NAMES = 3, LOCALS = 10, OPENED = 3, GOALS = 4, WORK = 1500 };
/* The judgments of the drawn inferences come first. Then: a term gives itself, it does so after another question, a
 * term gives its parts, a function gives one around it, and what the assumptions say about names. The last one asks a
 * drawn judgment, so that a question about it is not the outermost one. */
enum { DRAWN = 3, ITSELF = DRAWN, LATER, PARTS, AROUND, KNOWN, JUDGMENTS, THROUGH = JUDGMENTS };
enum { RULES = 12, HELPERS = 8 + DRAWN, ALL_RULES = RULES + HELPERS };
static const char *const drawn_name[] = {"first", "second", "third"};

#define REQUIRE(what) do { \
  if (!(what)) { fprintf(stderr, "tcalc_frame_values_test: line %d: %s (program %u)\n", __LINE__, #what, program); exit(1); } \
} while (0)

static uint32_t program;
static uint64_t seed = 20261224;

static uint32_t draw(uint32_t below) {
  seed = seed * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
  return (uint32_t)((seed >> 33) % below);
}

typedef struct {
  tc_call_goal goal[GOALS];
  tc_scope scope[GOALS][2]; /* perhaps without the assumptions of the caller, then with one more */
  uint32_t depths[LOCALS], parents[OPENED], arity[LOCALS];
  bool member[LOCALS]; /* stands for a member in one goal and for nothing outside of it */
  uint32_t known; /* the first locals have values at the goal that is drawn */
} rule_body;

static tr_ctx *terms;
/* `weaker` are the same inferences, but some leave a part of a premise's input to the step that is cited. */
static tc_call_rule rule[ALL_RULES], weaker[ALL_RULES];
static rule_body body[ALL_RULES], weaker_body[RULES];

static tr_term operation(const char *name, uint32_t count, const tr_term *parts) {
  return tr_app(terms, tr_symbol(terms, name, count), parts);
}

static tr_term one(const char *name, tr_term part) { return operation(name, 1, &part); }
static tr_term two(const char *name, tr_term a, tr_term b) { return operation(name, 2, (tr_term[]){a, b}); }
static tr_term arguments(tr_term value) { return one("arguments", value); }

static tr_term constant(void) {
  static const char *const name[] = {"a", "b", "c"};
  return draw(6) ? tr_const(terms, name[draw(3)]) : tr_code(terms, draw(3));
}

/* What a name or a bound variable is applied to: a constant, or a function that does not apply its own variable. So
 * nothing can be computed for ever. */
static tr_term argument(void) {
  tr_term under = tr_bvar(terms, 0), part = constant();
  tr_term results[] = {under, one("f", under), two("g", under, part), part};
  return draw(3) ? part : tr_lam(terms, results[draw(4)]);
}

/* A term with these names of the question. Names and bound variables can be functions as well. An abstraction can stand
 * applied in it: then it is no value yet. */
static tr_term closed(uint32_t size, uint32_t binders, uint32_t names) {
  uint32_t kind = draw(size ? 36 : 16) / 4;
  if (kind == 0) return binders ? tr_bvar(terms, draw(binders)) : tr_name(terms, draw(names));
  if (kind == 1) return tr_name(terms, draw(names));
  if (kind < 4) return constant();
  if (kind < 6) return tr_lam(terms, closed(size - 1, binders + 1, names));
  if (kind < 7) return one("f", closed(size - 1, binders, names));
  if (draw(20) == 0) return two("@apply", tr_lam(terms, closed(size - 1, binders + 1, names)), constant());
  if (draw(4) == 0) return two("@apply", binders && draw(2) ? tr_bvar(terms, draw(binders)) : tr_name(terms, draw(names)), argument());
  return two("g", closed(size / 2, binders, names), closed(size / 2, binders, names));
}

static tr_term value_for(uint32_t arity) {
  tr_term value = closed(3, arity, NAMES);
  for (uint32_t i = 0; i < arity; ++i) value = tr_lam(terms, value);
  return value;
}

/* The scheme with these values for its locals and names for its opened ones. */
static tr_term instance(tr_term scheme, const tr_term *values, const tr_term *names) {
  tr_term parts[8];
  uint32_t count = tr_term_arity(terms, scheme);
  if (tr_term_kind(terms, scheme) == TR_LOCAL) return values[tr_term_index(terms, scheme)];
  if (tr_term_kind(terms, scheme) == TR_FRESH) return names[tr_term_index(terms, scheme)];
  for (uint32_t i = 0; i < count; ++i) parts[i] = instance(tr_term_arg(terms, scheme, i), values, names);
  if (!count) return scheme;
  if (tr_term_kind(terms, scheme) == TR_LAM) return tr_lam(terms, parts[0]);
  if (tr_term_kind(terms, tr_term_arg(terms, scheme, 0)) == TR_LOCAL && !strcmp(tr_symbol_name(terms, tr_term_symbol(terms, scheme)), "@apply"))
    return tr_apply(terms, parts[0], parts + 1, count - 1);
  return tr_app(terms, tr_term_symbol(terms, scheme), parts);
}

/* A new local for what stands below these binders. It is a function of some of them and of some of the opened names. */
static tr_term new_local(tc_call_rule *r, rule_body *b, uint32_t binders) {
  uint32_t i = r->locals, count = 0;
  if (i == LOCALS) return constant();
  tr_term at[6];
  for (uint32_t k = binders; k--;)
    if (draw(8) && count < 3) at[count++] = tr_bvar(terms, k);
  b->depths[i] = r->fresh && draw(2) ? 1 + draw(r->fresh) : 0;
  if (r->fresh && draw(3) == 0) {
    uint32_t name = draw(r->fresh);
    at[count++] = tr_fresh(terms, name);
  }
  b->arity[i] = count;
  ++r->locals;
  return count ? tr_apply(terms, tr_local(terms, i), at, count) : tr_local(terms, i);
}

/* A term of the inference in which every local has a value. */
static tr_term known_scheme(const tc_call_rule *r, const rule_body *b, uint32_t size, uint32_t binders) {
  uint32_t kind = draw(size ? 12 : 6);
  if (kind < 4 && b->known) {
    uint32_t i = draw(b->known), count = draw(10) ? b->arity[i] : draw(3);
    if (b->member[i]) return constant();
    tr_term at[6];
    for (uint32_t k = 0; k < count; ++k)
      at[k] = binders && draw(2) ? tr_bvar(terms, draw(binders)) : size ? known_scheme(r, b, size - 1, binders) : constant();
    return count ? tr_apply(terms, tr_local(terms, i), at, count) : tr_local(terms, i);
  }
  if (kind == 4 && binders) return tr_bvar(terms, draw(binders));
  if (kind == 5 && r->fresh) {
    tr_term name = tr_fresh(terms, draw(r->fresh));
    return draw(4) ? name : two("@apply", name, constant());
  }
  if (kind < 7) return constant();
  if (kind < 9) return tr_lam(terms, known_scheme(r, b, size - 1, binders + 1));
  if (kind < 10) return one("f", known_scheme(r, b, size - 1, binders));
  return two("g", known_scheme(r, b, size / 2, binders), known_scheme(r, b, size / 2, binders));
}

/* The same term with new locals in place of some parts. */
static tr_term with_unknowns(tc_call_rule *r, rule_body *b, tr_term scheme, uint32_t binders) {
  uint32_t count = tr_term_arity(terms, scheme);
  if (draw(count ? 4 : 5) == 0) return new_local(r, b, binders);
  if (!count) return draw(12) ? scheme : constant();
  if (tr_term_kind(terms, scheme) == TR_LAM) return tr_lam(terms, with_unknowns(r, b, tr_term_arg(terms, scheme, 0), binders + 1));
  if (!strcmp(tr_symbol_name(terms, tr_term_symbol(terms, scheme)), "@apply")) return scheme;
  tr_term parts[8];
  for (uint32_t i = 0; i < count; ++i) parts[i] = with_unknowns(r, b, tr_term_arg(terms, scheme, i), binders);
  return tr_app(terms, tr_term_symbol(terms, scheme), parts);
}

static const uint32_t known_family = KNOWN;

static void draw_premise(tc_call_rule *r, rule_body *b, tc_call_goal *g, tc_scope *scope) {
  uint32_t judgment = draw(3) ? ITSELF + draw(KNOWN - ITSELF) : draw(JUDGMENTS);
  if (judgment <= r->judgment) judgment = ITSELF;
  tr_term input = known_scheme(r, b, 3, 0);
  if (judgment == KNOWN) input = r->fresh ? tr_fresh(terms, draw(r->fresh)) : constant();
  g->kind = TC_CALL_PREMISE;
  g->as.call.judgment = judgment;
  g->as.call.input = arguments(input);
  g->as.call.output = arguments(judgment == ITSELF ? with_unknowns(r, b, input, 0) :
                                draw(4) ? new_local(r, b, 0) : with_unknowns(r, b, known_scheme(r, b, 1, 0), 0));
  if (r->fresh && (judgment == KNOWN || draw(3) == 0)) {
    scope[0] = (tc_scope){.kind = TC_SCOPE_RESET, .families = &known_family, .nfamilies = draw(2)};
    scope[1] = (tc_scope){.kind = TC_SCOPE_WITH,
                          .with = {KNOWN, KNOWN, arguments(tr_fresh(terms, draw(r->fresh))), arguments(known_scheme(r, b, 1, 0))}};
    bool forgets = draw(4) == 0;
    g->as.call.scope = forgets ? scope : scope + 1;
    g->as.call.nscope = forgets ? 2 : 1;
  }
}

static void draw_goal(tc_call_rule *r, rule_body *b, tc_call_goal *g, tc_scope *scope) {
  tr_term left = known_scheme(r, b, 2, 0), right = draw(2) ? left : known_scheme(r, b, 2, 0);
  switch (draw(19)) {
  case 0: case 1:
    g->kind = TC_CALL_EQUATION;
    right = with_unknowns(r, b, right, 0);
    g->as.equation = draw(2) ? (tr_eq){left, right} : (tr_eq){right, left};
    return;
  case 2:
    g->kind = TC_CALL_GUARD;
    g->as.test.guard = (tr_guard){.kind = draw(2) ? TR_G_EQUAL : TR_G_DIFFERENT, .a = left, .b = right};
    return;
  case 3:
    g->kind = TC_CALL_APART;
    g->as.equation = (tr_eq){left, right};
    return;
  case 4:
    g->kind = TC_CALL_TERM_KIND;
    g->as.shape.term = left;
    g->as.shape.kind = draw(2) ? TR_LAM : TR_APP;
    return;
  case 5:
    g->kind = TC_CALL_COMPUTE;
    g->as.compute.name = "twice";
    g->as.compute.input = arguments(left);
    g->as.compute.output = arguments(with_unknowns(r, b, two("g", left, left), 0));
    return;
  case 6: case 7: {
    /* each member of a list with the member's own local */
    if (r->locals == LOCALS) break;
    uint32_t member = r->locals++;
    b->arity[member] = 0;
    b->member[member] = true;
    b->depths[member] = r->fresh;
    tr_term input = draw(2) ? tr_local(terms, member) : two("g", tr_local(terms, member), left);
    tr_term parts[] = {left, right, constant()};
    g->kind = TC_CALL_EACH;
    g->as.each.carrier = (tc_carrier){TC_CARRIER_ARGS, "list", NULL};
    g->as.each.collection = operation("list", draw(3), parts);
    g->as.each.member = member;
    g->as.each.judgment = ITSELF;
    g->as.each.input = arguments(input);
    g->as.each.output = arguments(draw(2) ? input : with_unknowns(r, b, input, 0));
    return;
  }
  case 8: {
    tr_term parts[] = {left, right, constant()};
    g->kind = TC_CALL_READ_MEMBER;
    g->as.member.carrier = (tc_carrier){TC_CARRIER_ARGS, "list", NULL};
    g->as.member.collection = operation("list", 3, parts);
    g->as.member.pattern = with_unknowns(r, b, parts[draw(3)], 0);
    return;
  }
  case 9: case 10: {
    /* nothing derives this, or nothing with such an answer */
    draw_premise(r, b, g, scope);
    g->kind = TC_CALL_ABSENT;
    if (r->fresh && draw(3) == 0) {
      /* only a solver can compare this answer. It has a name of the question where the pattern has an unknown. */
      tr_term applied = two("@apply", tr_fresh(terms, draw(r->fresh)), constant());
      g->as.call.judgment = draw(2) ? ITSELF : LATER;
      g->as.call.input = arguments(two("g", applied, known_scheme(r, b, 1, 0)));
      g->as.call.output = arguments(two("g", applied, new_local(r, b, 0)));
    } else if (draw(4) == 0) g->as.call.output = TR_NONE;
    else if (draw(2)) g->as.call.output = arguments(with_unknowns(r, b, known_scheme(r, b, 2, 0), 0));
    return;
  }
  case 11: {
    g->kind = TC_CALL_EMPTY;
    g->as.empty.families = &known_family;
    g->as.empty.nfamilies = draw(2);
    return;
  }
  default: break;
  }
  draw_premise(r, b, g, scope);
}

/* The parameters of an inference have to be formed. Here a value is not if it is `c`, and what is a number is not known. */
static tr_verdict formed(const void *data, size_t place, const tc_assumption *context, size_t count, const tr_term *values,
                         uint32_t parameters, size_t *work) {
  (void)data, (void)place, (void)context, (void)count;
  if (*work < parameters) return TR_BUDGET_EXHAUSTED;
  *work -= parameters;
  bool numbers = false;
  for (uint32_t i = 0; i < parameters; ++i) {
    if (values[i] == tr_const(terms, "c")) return TR_REFUSED;
    numbers |= tr_term_kind(terms, values[i]) == TR_CODE;
  }
  return numbers ? TR_NO_VERDICT : TR_ADMITTED;
}

/* The parts of a premise that its step can give: new locals that nothing else has. */
static void make_weaker(uint32_t i) {
  rule_body *b = &weaker_body[i];
  *b = body[i];
  tc_call_rule *r = &weaker[i];
  *r = rule[i];
  r->goals = b->goal;
  r->local_depths = b->depths;
  if (r->fresh_parents) r->fresh_parents = b->parents;
  for (size_t k = 0; k < r->ngoals; ++k) {
    tc_call_goal *g = &b->goal[k];
    if (g->kind != TC_CALL_PREMISE && g->kind != TC_CALL_ABSENT) continue;
    tc_scope *assumed = &b->scope[k][1];
    if (g->as.call.nscope) g->as.call.scope = assumed + 1 - g->as.call.nscope;
    if (g->kind != TC_CALL_PREMISE) continue;
    if (g->as.call.nscope && draw(4) == 0) assumed->with.output = arguments(with_unknowns(r, b, tr_term_arg(terms, assumed->with.output, 0), 0));
    if (draw(2)) g->as.call.input = arguments(with_unknowns(r, b, tr_term_arg(terms, g->as.call.input, 0), 0));
  }
}

static void make_rule(uint32_t i) {
  rule_body *b = &body[i];
  *b = (rule_body){0};
  tc_call_rule *r = &rule[i];
  *r = (tc_call_rule){.judgment = draw(DRAWN), .goals = b->goal, .ngoals = 1 + draw(GOALS), .local_depths = b->depths,
                      .fresh = draw(2) ? 1 + draw(OPENED) : 0};
  if (r->fresh > 1 && draw(2)) {
    for (uint32_t k = 0; k < r->fresh; ++k) b->parents[k] = draw(k + 1);
    r->fresh_parents = b->parents;
  }
  /* the conclusion has no opened name, and what it determines has none */
  uint32_t fresh = r->fresh;
  r->fresh = 0;
  tr_term input = with_unknowns(r, b, known_scheme(r, b, 3, 0), 0);
  if (draw(6) == 0) {
    /* a part that can only be compared when the values of its locals are known */
    b->known = r->locals;
    input = two("g", known_scheme(r, b, 2, 0), input);
  }
  r->input = arguments(input);
  r->fresh = fresh;
  for (size_t k = 0; k < r->ngoals; ++k) {
    b->known = r->locals;
    draw_goal(r, b, &b->goal[k], b->scope[k]);
  }
  /* mostly a term of what is known at the end */
  r->fresh = draw(8) ? 0 : fresh;
  b->known = r->locals;
  r->output = arguments(known_scheme(r, b, 2, 0));
  r->fresh = fresh;
  if (r->locals && draw(3) == 0) {
    r->parameters = 1 + draw(r->locals);
    r->check_parameters = formed;
  }
  make_weaker(i);
}

static void make_helpers(void) {
  tr_term x = tr_local(terms, 0), y = tr_local(terms, 1), under = tr_bvar(terms, 0), opened = tr_fresh(terms, 0);
  tr_term body_x = tr_lam(terms, tr_apply(terms, x, &under, 1)), body_y = tr_apply(terms, y, &under, 1);
  static tc_call_goal go, first, through[DRAWN];
  first = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {.judgment = ITSELF, .input = arguments(constant()), .output = arguments(y)}};
  go = (tc_call_goal){.kind = TC_CALL_PREMISE,
                      .as.call = {.judgment = ITSELF, .input = arguments(tr_apply(terms, x, &opened, 1)),
                                  .output = arguments(tr_apply(terms, y, &opened, 1))}};
  const tc_call_rule helper[HELPERS - DRAWN] = {
    {.judgment = ITSELF, .locals = 1, .input = arguments(x), .output = arguments(x)},
    {.judgment = LATER, .locals = 2, .input = arguments(x), .goals = &first, .ngoals = 1, .output = arguments(x)},
    {.judgment = PARTS, .locals = 2, .input = arguments(two("g", x, y)), .output = arguments(x)},
    {.judgment = PARTS, .locals = 2, .input = arguments(two("g", x, y)), .output = arguments(y)},
    {.judgment = PARTS, .locals = 1, .input = arguments(one("f", x)), .output = arguments(x)},
    {.judgment = PARTS, .locals = 1, .input = arguments(body_x), .output = arguments(tr_apply(terms, x, (tr_term[]){constant()}, 1))},
    {.judgment = AROUND, .locals = 2, .fresh = 1, .input = arguments(body_x), .goals = &go, .ngoals = 1,
     .output = arguments(tr_lam(terms, one("f", body_y)))},
    {.judgment = AROUND, .locals = 1, .input = arguments(x), .output = arguments(one("f", x))},
  };
  for (uint32_t i = 0; i < DRAWN; ++i) {
    through[i] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {.judgment = i, .input = arguments(x), .output = arguments(y)}};
    rule[ALL_RULES - DRAWN + i] = weaker[ALL_RULES - DRAWN + i] =
      (tc_call_rule){.judgment = THROUGH, .locals = 2, .input = arguments(one(drawn_name[i], x)), .goals = &through[i], .ngoals = 1,
                     .output = arguments(y)};
  }
  memcpy(rule + RULES, helper, sizeof helper);
  memcpy(weaker + RULES, helper, sizeof helper);
}

/* Whether a collection has come. */
typedef struct { bool come, comes; } collections;

static tr_verdict twice(const tr_state *state, tr_term input, tr_term *value, tr_term *witness, size_t *work,
                        const tr_firing_ext *authority, void *data) {
  collections *now = data;
  (void)state, (void)authority;
  if (!*work) return TR_BUDGET_EXHAUSTED;
  --*work;
  now->come |= now->comes;
  tr_term part = tr_term_arg(terms, input, 0);
  *value = arguments(two("g", part, part));
  *witness = arguments(tr_const(terms, "computed"));
  return TR_ADMITTED;
}

/* No pattern waits for the members of a collection here. */
static tr_verdict no_groups(void *data, tr_term pattern, bool *whole, size_t *work) {
  (void)data, (void)pattern, (void)work;
  *whole = false;
  return TR_REFUSED;
}

/* The values that are proposed for an unknown. */
static tr_verdict no_sort(void *data, size_t place, const tr_state *world, const tr_term *locals, uint32_t before, size_t *work,
                          TcTerm *sort) {
  (void)data, (void)place, (void)world, (void)locals, (void)before, (void)work;
  *sort = 0;
  return TR_ADMITTED;
}

static tr_verdict proposed(void *data, size_t index, TcTerm sort, bool contextual, size_t *work, tr_term *value) {
  (void)data, (void)sort, (void)contextual;
  if (!*work) return TR_BUDGET_EXHAUSTED;
  --*work;
  tr_term a = tr_const(terms, "a"), under = tr_lam(terms, tr_bvar(terms, 0));
  tr_term all[] = {under, a, tr_const(terms, "b"), tr_lam(terms, a), one("f", a), two("g", under, a), tr_const(terms, "c")};
  if (index >= sizeof all / sizeof *all) return TR_REFUSED;
  *value = all[index];
  return TR_ADMITTED;
}

typedef enum { WITH_VALUES, WITH_UNKNOWNS, HALF_AND_HALF, ON_THE_STACK } manner;

/* A premise is asked when all its terms are known. */
static TcInputViews views_for(collections *now, bool own_names, TcInferenceIndex *index) {
  return (TcInputViews){.computation = UINT32_MAX, .regroups = &now->come, .grouped = no_groups, .own_names = own_names, .index = index,
                        .every_derivation = true};
}

static tc_call_report answers(const tr_state *state, uint32_t judgment, tr_term input, const tc_assumption *context,
                              size_t count, bool own_names, bool values, TcInferenceIndex *index, manner how) {
  collections now = {.come = how == WITH_UNKNOWNS, .comes = how == HALF_AND_HALF};
  tc_call_provider provider = {"twice", twice, &now};
  TcInputViews views = views_for(&now, own_names, index);
  if (how == ON_THE_STACK) views.every_derivation = false;
  else views.step_by_step = true;
  tc_query_cursor *cursor = tc_query_open_views(state, rule, ALL_RULES, judgment, input, context, count, WORK, NULL, &provider, 1,
                                                NULL, (tc_query_candidates){0}, views);
  REQUIRE(cursor);
  /* a question that no inference can answer has ended already */
  if (values) tc_query_enumerate_arguments(cursor, TR_NONE, (TcArgumentStream){.domain = no_sort, .at = proposed}, NULL);
  while (tc_query_advance(cursor, SIZE_MAX, NULL) == TC_QUERY_PAUSED) {}
  tc_call_report report;
  REQUIRE(tc_query_take_report(cursor, &report));
  tc_query_close(cursor);
  return report;
}

/* The names of two searches, each with its partner. Without names of its own a step has the next free ones, and how
 * many have been taken before depends on the inferences that were tried. */
enum { ALL_NAMES = 8192 };
static uint32_t partner[2][ALL_NAMES];

static bool same_names(uint32_t a, uint32_t b) {
  REQUIRE(a < ALL_NAMES && b < ALL_NAMES);
  if (!partner[0][a] && !partner[1][b]) partner[0][a] = b + 1, partner[1][b] = a + 1;
  return partner[0][a] == b + 1 && partner[1][b] == a + 1;
}

static bool same_term(tr_term a, tr_term b) {
  tr_kind kind = tr_term_kind(terms, a);
  uint32_t count = tr_term_arity(terms, a);
  if (kind != tr_term_kind(terms, b) || count != tr_term_arity(terms, b)) return false;
  if (kind == TR_NAME) return same_names(tr_term_index(terms, a), tr_term_index(terms, b));
  if (!count) return a == b;
  if (kind != TR_LAM && tr_term_symbol(terms, a) != tr_term_symbol(terms, b)) return false;
  for (uint32_t i = 0; i < count; ++i)
    if (!same_term(tr_term_arg(terms, a, i), tr_term_arg(terms, b, i))) return false;
  return true;
}

/* A search with less work left ends before the other one. As far as both go they are the same. */
static void compare(const tc_call_report *a, const tc_call_report *b, bool own_names, bool values) {
  size_t steps = a->nevidence < b->nevidence ? a->nevidence : b->nevidence;
  if (!values) {
    REQUIRE(a->verdict == b->verdict);
    REQUIRE(a->nrequests == b->nrequests && a->nevidence == b->nevidence && a->nanswers == b->nanswers);
  }
  for (size_t i = 0; i < a->nanswers && i < b->nanswers; ++i) REQUIRE(a->answers[i] == b->answers[i]);
  memset(partner, 0, sizeof partner);
  for (size_t i = 0; i < steps; ++i) {
    const tc_call_evidence *x = &a->evidence[i], *y = &b->evidence[i];
    REQUIRE(x->rule == y->rule && x->judgment == y->judgment);
    REQUIRE(own_names ? x->input == y->input && x->output == y->output :
                        same_term(x->input, y->input) && same_term(x->output, y->output));
    REQUIRE(!own_names || x->first_name == y->first_name);
    REQUIRE(x->ncontext == y->ncontext && x->assumption == y->assumption);
    REQUIRE(x->nparents == y->nparents && x->nbindings == y->nbindings && x->nmember_reads == y->nmember_reads);
    for (size_t k = 0; k < x->nparents; ++k) REQUIRE(x->parents[k] == y->parents[k]);
    for (size_t k = 0; k < x->nmember_reads; ++k) REQUIRE(x->member_reads[k].position == y->member_reads[k].position);
    for (size_t k = 0; k < x->nbindings; ++k)
      REQUIRE(x->bindings[k].local == y->bindings[k].local && x->bindings[k].value == y->bindings[k].value);
  }
}

static bool settled(const tc_call_report *report) { return report->verdict == TR_ADMITTED || report->verdict == TR_REFUSED; }

/* Whether b has every answer of a. */
static bool answers_within(const tc_call_report *a, const tc_call_report *b) {
  for (size_t i = 0; i < a->nanswers; ++i) {
    size_t j = 0;
    while (j < b->nanswers && b->evidence[b->answers[j] - 1].output != a->evidence[a->answers[i] - 1].output) ++j;
    if (j == b->nanswers) return false;
  }
  return true;
}

/* The values of the locals in all steps, one after the other. Behind the last of these steps the table of terms has no
 * room any more. */
typedef struct { tr_term *value; size_t count, room, steps, last; } instances;

static bool observe(void *data, size_t node, size_t inference, const tr_term *values, uint32_t count) {
  instances *seen = data;
  (void)inference;
  if (++seen->steps == seen->last) tr_ctx_table(terms)->failed = true;
  if (seen->count + count + 1 > seen->room) {
    seen->room = 2 * (seen->count + count + 1);
    seen->value = realloc(seen->value, seen->room * sizeof *seen->value);
    REQUIRE(seen->value);
  }
  seen->value[seen->count++] = (tr_term)node;
  for (uint32_t i = 0; i < count; ++i) seen->value[seen->count++] = values[i];
  return true;
}

static tr_verdict replayed(const tr_state *state, const tc_call_rule *rules, const tc_call_evidence *nodes, size_t count,
                           const tc_assumption *context, size_t ncontext, manner how, instances *seen) {
  collections now = {.come = how == WITH_UNKNOWNS, .comes = how == HALF_AND_HALF};
  tc_call_provider provider = {"twice", twice, &now};
  tc_contexts *table = tc_contexts_new(terms);
  const tc_context **contexts = tc_contexts_of(table, nodes, count);
  REQUIRE(table && contexts);
  size_t work = 100000;
  tc_replay_observer observer = {.observe = observe, .data = seen};
  seen->count = seen->steps = 0;
  tr_verdict verdict = tc_replay_with_views(state, rules, ALL_RULES, nodes, table, contexts, NULL, count, context, ncontext, &provider,
                                            1, NULL, NULL, &work, &observer, views_for(&now, false, NULL), false);
  free(contexts);
  tc_contexts_free(table);
  return verdict;
}

/* The names of a term, from now on marked, or whether all are marked already. */
static bool walk_names(tr_term t, bool mark, bool marked[ALL_NAMES]) {
  if (tr_term_kind(terms, t) == TR_NAME) {
    uint32_t name = tr_term_index(terms, t);
    REQUIRE(name < ALL_NAMES);
    if (mark) marked[name] = true;
    return marked[name];
  }
  for (uint32_t i = 0; i < tr_term_arity(terms, t); ++i)
    if (!walk_names(tr_term_arg(terms, t, i), mark, marked)) return false;
  return true;
}

/* In a derivation the output of a step has the names of its input and of its assumptions, and what it asks has these
 * and the names that it opens. */
static void check_names(const tc_call_evidence *nodes, size_t count) {
  for (size_t at = 0; at < count; ++at) {
    const tc_call_evidence *node = &nodes[at];
    bool known[ALL_NAMES] = {false};
    walk_names(node->input, true, known);
    for (size_t i = 0; i < node->ncontext; ++i) {
      walk_names(node->context[i].input, true, known);
      walk_names(node->context[i].output, true, known);
    }
    REQUIRE(walk_names(node->output, false, known));
    for (uint32_t i = 0; i < node->nfresh; ++i) known[node->first_name + i] = true;
    for (size_t i = 0; i < node->nparents; ++i) REQUIRE(walk_names(nodes[node->parents[i] - 1].input, false, known));
  }
}

static size_t outcome[4][2];

/* All ways to replay give the same verdict, and in all steps the same values. Of a derivation with a changed step the
 * solver can leave open what the terms show to be wrong. */
static tr_verdict replay(const tr_state *state, const tc_call_rule *rules, const tc_call_evidence *nodes, size_t count,
                         const tc_assumption *context, size_t ncontext, uint32_t kind) {
  static instances seen, others;
  tr_verdict values = replayed(state, rules, nodes, count, context, ncontext, WITH_VALUES, &seen);
  for (manner how = WITH_UNKNOWNS; how <= HALF_AND_HALF; ++how) {
    tr_verdict other = replayed(state, rules, nodes, count, context, ncontext, how, &others);
    if (kind > 1 && values == TR_REFUSED && other == TR_NO_VERDICT) continue;
    REQUIRE(values == other);
    REQUIRE(seen.count == others.count && (!seen.count || !memcmp(seen.value, others.value, seen.count * sizeof *seen.value)));
  }
  if (values == TR_ADMITTED) check_names(nodes, count);
  if (values <= TR_REFUSED) ++outcome[kind][values == TR_REFUSED];
  return values;
}

/* The same term but for one place. */
static tr_term with_another_part(tr_term t) {
  uint32_t count = tr_term_arity(terms, t);
  if (!count || draw(4) == 0) return closed(1, 0, NAMES + OPENED);
  if (tr_term_kind(terms, t) == TR_LAM) return tr_lam(terms, with_another_part(tr_term_arg(terms, t, 0)));
  tr_term parts[8];
  REQUIRE(count <= 8);
  for (uint32_t i = 0; i < count; ++i) parts[i] = tr_term_arg(terms, t, i);
  uint32_t at = draw(count);
  parts[at] = with_another_part(parts[at]);
  bool applied = !strcmp(tr_symbol_name(terms, tr_term_symbol(terms, t)), "@apply");
  return applied ? tr_apply(terms, parts[0], parts + 1, count - 1) : tr_app(terms, tr_term_symbol(terms, t), parts);
}

/* Another step in place of one of them: another term, another member of a collection, another step for a premise, or a
 * right step about another term. */
static void change_step(tc_call_evidence *node, size_t at) {
  if (node->nmember_reads && draw(2)) {
    node->member_reads[draw((uint32_t)node->nmember_reads)].position = draw(3);
    return;
  }
  if (node->nparents && at && draw(3) == 0) {
    node->parents[draw((uint32_t)node->nparents)] = 1 + draw((uint32_t)at);
    return;
  }
  bool itself = node->judgment == ITSELF && !node->assumed && draw(4);
  if (!itself && draw(3)) {
    tr_term *port = draw(2) ? &node->input : &node->output;
    *port = arguments(with_another_part(tr_term_arg(terms, *port, 0)));
    return;
  }
  tr_term other = arguments(closed(2, 0, NAMES + OPENED));
  if (itself || draw(2)) node->input = other;
  if (itself || node->input != other) node->output = other;
}

/* The derivation is right, and whatever is found once a term is missing does not count. */
static void check_missing_terms(const tr_state *state, const tc_call_evidence *nodes, size_t count,
                                const tc_assumption *context, size_t ncontext) {
  static instances seen;
  for (manner how = WITH_VALUES; how <= HALF_AND_HALF; ++how) {
    seen.last = 0;
    REQUIRE(replayed(state, rule, nodes, count, context, ncontext, how, &seen) == TR_ADMITTED);
    seen.last = 1 + draw((uint32_t)seen.steps);
    REQUIRE(replayed(state, rule, nodes, count, context, ncontext, how, &seen) == TR_BUDGET_EXHAUSTED);
    tr_ctx_table(terms)->failed = false;
  }
}

static void check_replay(const tr_state *state, const tc_call_report *report) {
  /* the caller's assumptions as the run has them: with values */
  const tc_assumption *context = report->root_scope;
  size_t ncontext = report->nroot_scope;
  size_t count = report->answers[draw((uint32_t)report->nanswers)];
  REQUIRE(replay(state, rule, report->evidence, count, context, ncontext, 0) == TR_ADMITTED);
  check_missing_terms(state, report->evidence, count, context, ncontext);
  replay(state, weaker, report->evidence, count, context, ncontext, 1);
  for (uint32_t change = 0; change < 3; ++change) {
    size_t at = draw((uint32_t)count);
    tc_call_evidence *node = &report->evidence[at], kept = *node;
    size_t parents[8];
    uint32_t positions[GOALS];
    REQUIRE(node->nparents <= 8 && node->nmember_reads <= GOALS);
    if (node->nparents) memcpy(parents, node->parents, node->nparents * sizeof *parents);
    for (size_t i = 0; i < node->nmember_reads; ++i) positions[i] = node->member_reads[i].position;
    change_step(node, at);
    replay(state, rule, report->evidence, count, context, ncontext, 2);
    replay(state, weaker, report->evidence, count, context, ncontext, 3);
    if (node->nparents) memcpy(node->parents, parents, node->nparents * sizeof *parents);
    for (size_t i = 0; i < node->nmember_reads; ++i) node->member_reads[i].position = positions[i];
    node->input = kept.input;
    node->output = kept.output;
  }
}

typedef struct {
  tr_term input;
  uint32_t judgment;
  bool own_names, values;
} question;

static question draw_question(uint32_t i) {
  tr_term values[LOCALS];
  for (uint32_t k = 0; k < rule[i].locals; ++k) values[k] = value_for(body[i].arity[k]);
  question q = {.input = draw(8) ? instance(rule[i].input, values, NULL) : arguments(closed(3, 0, NAMES)),
                .judgment = rule[i].judgment, .own_names = draw(2), .values = program % 3 == 1};
  if (draw(2)) {
    q.input = arguments(one(drawn_name[q.judgment], tr_term_arg(terms, q.input, 0)));
    q.judgment = THROUGH;
  }
  return q;
}

static void check_question(TcInferenceIndex *index, const question *q, const tc_assumption *context, size_t count, size_t *verdicts) {
  tr_state *state = tr_state_new(terms);
  REQUIRE(state);
  tc_call_report report = answers(state, q->judgment, q->input, context, count, q->own_names, q->values, index, WITH_VALUES);
  for (manner how = WITH_UNKNOWNS; how <= HALF_AND_HALF; ++how) {
    tc_call_report other = answers(state, q->judgment, q->input, context, count, q->own_names, q->values, NULL, how);
    compare(&report, &other, q->own_names, q->values);
    tc_call_report_free(&other);
  }
  tc_call_report stack = answers(state, q->judgment, q->input, context, count, q->own_names, q->values, index, ON_THE_STACK);
  if (settled(&report) && settled(&stack)) {
    REQUIRE(report.verdict == stack.verdict);
    if (q->own_names) REQUIRE(answers_within(&report, &stack) && answers_within(&stack, &report));
  }
  tc_call_report_free(&stack);
  ++verdicts[report.verdict];
  if (!q->own_names && report.nanswers) check_replay(state, &report);
  tc_call_report_free(&report);
  tr_state_free(state);
}

int main(int argc, char **argv) {
  uint32_t programs = argc > 1 ? (uint32_t)strtoul(argv[1], NULL, 10) : 1200;
  if (argc > 2) seed = strtoull(argv[2], NULL, 10);
  TcTerms *table = tc_terms_new();
  terms = table ? tr_ctx_on_heads(table) : NULL;
  REQUIRE(terms);
  size_t verdicts[4] = {0};
  make_helpers();
  for (program = 0; program < programs; ++program) {
    TcInferenceIndex *index = tc_inference_index_new();
    REQUIRE(index);
    for (uint32_t i = 0; i < RULES; ++i) make_rule(i);
    tc_assumption context[2];
    for (size_t i = 0; i < 2; ++i)
      context[i] = (tc_assumption){KNOWN, KNOWN, arguments(tr_name(terms, draw(NAMES))), arguments(closed(2, 0, NAMES))};
    /* the terms of the program stay, those of its questions do not */
    size_t kept = tr_ctx_terms(terms) + 1;
    for (uint32_t i = 0; i < RULES; ++i) {
      question q = draw_question(i);
      uint32_t names;
      if (!tr_term_closed_scope(terms, q.input, &names)) continue;
      check_question(index, &q, context, 2, verdicts);
      if (program % 2) REQUIRE(tc_terms_collect(table, kept, NULL, 0));
    }
    tc_inference_index_free(index);
  }
  tr_ctx_free(terms);
  tc_terms_free(table);
  printf("answered %zu, refused %zu, undecided %zu, unfinished %zu; replayed %zu, %zu and %zu, refused %zu, %zu and %zu\n",
         verdicts[TR_ADMITTED], verdicts[TR_REFUSED], verdicts[TR_NO_VERDICT], verdicts[TR_BUDGET_EXHAUSTED], outcome[0][0],
         outcome[1][0], outcome[2][0] + outcome[3][0], outcome[0][1], outcome[1][1], outcome[2][1] + outcome[3][1]);
  puts("PASS tcalc_frame_values_test");
  return 0;
}
