#include "tcalc_conclusions.h"
#include "tcalc_memory.h"
#include "tcalc_solver_internal.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

/* A place is the argument with this number of the place around it. Places are
 * numbered from one, and zero is around the inputs of all judgments, whose
 * numbers are its arguments. */
typedef struct {
  uint32_t argument;
  uint32_t inside; /* the first place in it, and from there the next one beside, or zero */
  uint32_t beside;
} conclusion_place;

typedef struct {
  size_t *numbers; /* increasing */
  size_t count, capacity;
} conclusion_group;

typedef struct {
  uint32_t place;
  tr_term term;
} place_visit;

typedef struct {
  uint32_t group;
  size_t at; /* in its numbers */
} group_place;

/* What is known under a number: a place by the one around it and its argument,
 * and four kinds of groups. The inferences filed under a part at a place, those
 * filed under an operation there, all that are filed at this place, and with
 * them those at the places inside. One without a part for this is filed under
 * TR_NONE at the outermost place of its judgment. */
enum { PLACE, PART, OPERATION, HERE, WITHIN };

struct TcConclusions {
  const tr_ctx *context;
  TcKeepsPlaces keeps;
  TcTripleMemo known;
  conclusion_place *places;
  uint32_t nplaces, place_capacity;
  conclusion_group *groups;
  uint32_t ngroups, group_capacity;
  place_visit *visits; /* room for all places */
  /* The last question with the groups that can have an answer to it, and the
   * number behind which each goes on: a question goes through its inferences
   * one after the other. */
  group_place *found;  /* room for two at each place and one more */
  uint32_t nfound, judgment;
  tr_term input;
  size_t after;
  bool asked;
};

TcConclusions *tc_conclusions_new(const tr_ctx *context, TcKeepsPlaces keeps) {
  TcConclusions *s = calloc(1, sizeof *s);
  if (s) *s = (TcConclusions){.context = context, .keeps = keeps};
  return s;
}

void tc_conclusions_free(TcConclusions *s) {
  if (!s) return;
  for (uint32_t i = 0; i < s->ngroups; ++i) free(s->groups[i].numbers);
  free(s->known.slots);
  free(s->places);
  free(s->groups);
  free(s->visits);
  free(s->found);
  free(s);
}

/* A term without unknowns in which nothing is left to be computed. Two such terms are equal only if they are one
 * term, so they are told apart by their numbers. */
static bool is_value(const tr_ctx *ctx, tr_term t) {
  uint32_t names;
  return tr_term_is_rigid(ctx, t) && tr_term_closed_scope(ctx, t, &names);
}

/* The place, made if there is none. Zero without memory for it. */
static uint32_t make_place(TcConclusions *s, uint32_t around, uint32_t argument) {
  uint32_t known = tc_triple_get(&s->known, PLACE, around, argument);
  if (known) return known;
  if (s->nplaces == s->place_capacity) {
    if (s->place_capacity > UINT32_MAX / 2 - 8) return 0;
    uint32_t capacity = 2 * s->place_capacity + 8;
    conclusion_place *places = tc_memory(s->places, capacity, sizeof *places);
    if (places) s->places = places;
    place_visit *visits = tc_memory(s->visits, capacity, sizeof *visits);
    if (visits) s->visits = visits;
    group_place *found = tc_memory(s->found, 2 * (size_t)capacity + 1, sizeof *found);
    if (found) s->found = found;
    if (!places || !visits || !found) return 0;
    s->place_capacity = capacity;
  }
  if (!tc_triple_put(&s->known, PLACE, around, argument, s->nplaces + 1)) return 0;
  conclusion_place *place = &s->places[s->nplaces++];
  *place = (conclusion_place){.argument = argument};
  if (around) {
    place->beside = s->places[around - 1].inside;
    s->places[around - 1].inside = s->nplaces;
  }
  return s->nplaces;
}

static bool put_number(TcConclusions *s, uint32_t kind, uint32_t place, uint32_t part, size_t number) {
  uint32_t known = tc_triple_get(&s->known, kind, place, part);
  if (!known) {
    if (s->ngroups == s->group_capacity) {
      if (s->group_capacity > UINT32_MAX / 2 - 8) return false;
      uint32_t capacity = 2 * s->group_capacity + 8;
      conclusion_group *groups = tc_memory(s->groups, capacity, sizeof *groups);
      if (!groups) return false;
      s->groups = groups;
      s->group_capacity = capacity;
    }
    if (!tc_triple_put(&s->known, kind, place, part, s->ngroups + 1)) return false;
    s->groups[s->ngroups++] = (conclusion_group){0};
    known = s->ngroups;
  }
  conclusion_group *group = &s->groups[known - 1];
  if (group->count == group->capacity) {
    if (group->capacity > SIZE_MAX / 2 / sizeof *group->numbers) return false;
    size_t capacity = group->capacity ? 2 * group->capacity : 1;
    size_t *numbers = tc_memory(group->numbers, capacity, sizeof *numbers);
    if (!numbers) return false;
    group->numbers = numbers;
    group->capacity = capacity;
  }
  group->numbers[group->count++] = number;
  return true;
}

/* A term with unknowns around the parts that can be taken. */
typedef struct {
  tr_term term;
  uint32_t place;    /* zero if nothing is filed there */
  uint32_t argument; /* of the term around it */
  size_t around;     /* its place in the walk */
  size_t inside;     /* the next one on the way to the part that is taken */
} open_term;

typedef struct {
  open_term *terms;
  size_t count, capacity;
  TcTermMemo seen;
} open_walk;

static bool walk_into(open_walk *w, open_term term) {
  if (w->count == w->capacity) {
    size_t capacity = w->capacity ? 2 * w->capacity : 16;
    if (capacity > SIZE_MAX / sizeof *w->terms) return false;
    open_term *terms = tc_memory(w->terms, capacity, sizeof *terms);
    if (!terms) return false;
    w->terms = terms;
    w->capacity = capacity;
  }
  w->terms[w->count++] = term;
  return tc_memo_put(&w->seen, term.term, 1);
}

typedef struct {
  size_t at;       /* the term whose argument, or whose operation, is taken */
  bool operation;
  uint32_t argument, part;
  size_t shared;   /* by so many inferences. SIZE_MAX: nothing is taken */
} taken_part;

static void consider(const TcConclusions *s, taken_part *best, taken_part part, uint32_t place) {
  uint32_t group = place ? tc_triple_get(&s->known, part.operation ? OPERATION : PART, place, part.part) : 0;
  part.shared = group ? s->groups[group - 1].count : 0;
  if (part.shared < best->shared) *best = part;
}

/* Look for the part from the outside to the inside, each term once. The first
 * one that no other inference has is as good as any. */
static bool find_part(TcConclusions *s, open_walk *w, taken_part *best) {
  const tr_ctx *ctx = s->context;
  for (size_t at = 0; at < w->count && best->shared; ++at) {
    open_term around = w->terms[at];
    if (at && !s->keeps(ctx, around.term)) continue;
    uint32_t symbol = tr_term_symbol(ctx, around.term);
    if (at && strcmp(tr_symbol_name(ctx, symbol), ","))
      consider(s, best, (taken_part){.at = at, .operation = true, .part = symbol}, around.place);
    for (uint32_t i = 0; i < tr_term_arity(ctx, around.term) && best->shared; ++i) {
      tr_term argument = tr_term_arg(ctx, around.term, i);
      uint32_t place = around.place ? tc_triple_get(&s->known, PLACE, around.place, i) : 0;
      if (is_value(ctx, argument))
        consider(s, best, (taken_part){.at = at, .argument = i, .part = argument}, place);
      else if (tr_term_kind(ctx, argument) == TR_APP && !tc_memo_get(&w->seen, argument) &&
               !walk_into(w, (open_term){.term = argument, .place = place, .argument = i, .around = at})) return false;
    }
  }
  return true;
}

/* File the inference at this place and note it at all places around it. */
static bool file_under(TcConclusions *s, const open_walk *w, taken_part part, uint32_t root, size_t number) {
  for (size_t at = part.at; at; at = w->terms[at].around) w->terms[w->terms[at].around].inside = at;
  uint32_t place = root;
  bool ok = put_number(s, WITHIN, root, 0, number);
  for (size_t at = 0; ok && at != part.at;) {
    at = w->terms[at].inside;
    place = make_place(s, place, w->terms[at].argument);
    ok = place && put_number(s, WITHIN, place, 0, number);
  }
  if (ok && !part.operation) {
    place = make_place(s, place, part.argument);
    ok = place && put_number(s, WITHIN, place, 0, number);
  }
  return ok && put_number(s, HERE, place, 0, number) &&
         put_number(s, part.operation ? OPERATION : PART, place, part.part, number);
}

bool tc_conclusions_add(TcConclusions *s, uint32_t judgment, tr_term input, size_t number) {
  s->asked = false;
  uint32_t root = make_place(s, 0, judgment);
  if (!root) return false;
  open_walk w = {0};
  taken_part best = {.shared = SIZE_MAX};
  bool closed = is_value(s->context, input);
  bool ok = closed || tr_term_kind(s->context, input) != TR_APP ||
            (walk_into(&w, (open_term){.term = input, .place = root}) && find_part(s, &w, &best));
  if (ok && best.shared == SIZE_MAX)
    ok = put_number(s, WITHIN, root, 0, number) && put_number(s, HERE, root, 0, number) &&
         put_number(s, PART, root, closed ? input : TR_NONE, number);
  else if (ok) ok = file_under(s, &w, best, root, number);
  free(w.terms);
  free(w.seen.slots);
  return ok;
}

static void find_group(TcConclusions *s, uint32_t kind, uint32_t place, uint32_t part) {
  uint32_t known = tc_triple_get(&s->known, kind, place, part);
  if (!known) return;
  const conclusion_group *group = &s->groups[known - 1];
  size_t low = 0, high = group->count;
  while (low < high) {
    size_t middle = low + (high - low) / 2;
    if (group->numbers[middle] > s->after) high = middle;
    else low = middle + 1;
  }
  if (low < group->count) s->found[s->nfound++] = (group_place){known - 1, low};
}

/* At each place the question has a value, an application of an operation whose
 * arguments stay, or a term that can become anything. */
static void find_groups(TcConclusions *s, uint32_t root, tr_term input) {
  const tr_ctx *ctx = s->context;
  if (input == TR_NONE) { find_group(s, WITHIN, root, 0); return; }
  size_t count = 0;
  find_group(s, PART, root, TR_NONE);
  s->visits[count++] = (place_visit){root, input};
  while (count) {
    place_visit at = s->visits[--count];
    bool closed = is_value(ctx, at.term), application = tr_term_kind(ctx, at.term) == TR_APP;
    if (closed) {
      find_group(s, PART, at.place, at.term);
      if (application) find_group(s, OPERATION, at.place, tr_term_symbol(ctx, at.term));
    } else if (application && (at.place == root || s->keeps(ctx, at.term))) find_group(s, HERE, at.place, 0);
    else {
      find_group(s, WITHIN, at.place, 0);
      continue;
    }
    if (!application) continue;
    uint32_t arity = tr_term_arity(ctx, at.term);
    for (uint32_t inside = s->places[at.place - 1].inside; inside; inside = s->places[inside - 1].beside) {
      uint32_t argument = s->places[inside - 1].argument;
      if (argument < arity) s->visits[count++] = (place_visit){inside, tr_term_arg(ctx, at.term, argument)};
    }
  }
}

size_t tc_conclusions_next(TcConclusions *s, uint32_t judgment, tr_term input, size_t after) {
  bool again = s->asked && s->judgment == judgment && s->input == input && s->after <= after;
  s->after = after;
  if (!again) {
    uint32_t root = tc_triple_get(&s->known, PLACE, 0, judgment);
    s->nfound = 0;
    if (root) find_groups(s, root, input);
    s->judgment = judgment;
    s->input = input;
    s->asked = true;
  }
  size_t next = 0;
  for (uint32_t i = 0; i < s->nfound; ++i) {
    const conclusion_group *group = &s->groups[s->found[i].group];
    size_t *at = &s->found[i].at;
    while (*at < group->count && group->numbers[*at] <= after) ++*at;
    if (*at < group->count && (!next || group->numbers[*at] < next)) next = group->numbers[*at];
  }
  return next;
}

void tc_conclusions_forget(TcConclusions *s) { s->asked = false; }
