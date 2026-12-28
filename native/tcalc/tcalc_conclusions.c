#include "tcalc_conclusions.h"
#include "tcalc_binder.h"
#include "tcalc_memory.h"
#include "tcalc_records.h"
#include "tcalc_cursor.h"
#include "tcalc_solver.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

/* A tree for each judgment. A node has the inferences that can answer the questions that come to it. It looks at one
 * place of a question, and the term there, or its operation, leads to the next node. An inference with an unknown at
 * this place stands behind the node in all directions. */

typedef struct {
  uint32_t *items;
  uint32_t count, capacity;
} number_list;

/* A place of a question that has come to a node: an argument of a term that a node before has looked at. */
typedef struct {
  uint32_t step;     /* which of these terms, counted from one. Zero: the place is the input itself */
  uint32_t argument;
  bool whole;        /* the term leads on, not its operation */
} place;

typedef struct {
  number_list numbers;            /* those of its inferences, increasing */
  number_list own;                /* the ones that say themselves what leads here */
  uint32_t own_taken, open_taken; /* so many of these, and of the open ones of the node before, are in `numbers` */
  uint32_t before;                /* or zero for the root of a judgment */
  uint32_t arguments;             /* of the operation that leads here, or zero */
  uint32_t compared, looked;      /* see leads_on */
  bool leads;                     /* a place is looked at here. The rest is about it */
  place at;
  uint32_t handed;                /* so many of `numbers` stand in the lists behind this node */
  number_list open;               /* those that have an unknown at the place */
  uint32_t others;                /* the node for terms that none of them has there */
} node;

/* So many places are looked at for one question, and so many inferences and places to find one that tells them apart.
 * With smaller numbers a question gets more inferences, which are compared with it anyway. */
enum { LONGEST_WAY = 32, COMPARED = 32, PLACES = 64 };

/* The places that the nodes before a node look at, and how many arguments the operations found there have. */
typedef struct {
  place places[LONGEST_WAY];
  uint32_t arguments[LONGEST_WAY];
  uint32_t count;
} way;

struct TcConclusions {
  const TcTerms *terms;
  TcKeepsPlaces keeps;
  TcTerm *inputs;      /* by number */
  size_t input_capacity;
  uint32_t *roots;     /* by judgment */
  size_t judgments;
  node *nodes;         /* their numbers count from one */
  uint32_t nnodes, node_capacity;
  TcTripleMemo behind; /* by a node and what leads on from it */
  /* The last question: it goes through its inferences one after the other. */
  const uint32_t *found;
  uint32_t nfound, at, judgment;
  TcTerm input;
  size_t after;
  bool asked;
};

TcConclusions *tc_conclusions_new(const TcTerms *terms, TcKeepsPlaces keeps) {
  TcConclusions *s = calloc(1, sizeof *s);
  if (s) *s = (TcConclusions){.terms = terms, .keeps = keeps};
  return s;
}

void tc_conclusions_free(TcConclusions *s) {
  if (!s) return;
  for (uint32_t i = 0; i < s->nnodes; ++i) {
    free(s->nodes[i].numbers.items);
    free(s->nodes[i].own.items);
    free(s->nodes[i].open.items);
  }
  free(s->inputs);
  free(s->roots);
  free(s->nodes);
  free(s->behind.slots);
  free(s);
}

static bool push_number(number_list *list, uint32_t number) {
  if (list->count == list->capacity) {
    if (list->capacity > UINT32_MAX / 2) return false;
    uint32_t capacity = list->capacity ? 2 * list->capacity : 4;
    uint32_t *items = tc_memory(list->items, capacity, sizeof *items);
    if (!items) return false;
    list->items = items;
    list->capacity = capacity;
  }
  list->items[list->count++] = number;
  return true;
}

/* A new node. Zero without memory for it. */
static uint32_t make_node(TcConclusions *s, uint32_t before, uint32_t arguments) {
  if (s->nnodes == s->node_capacity) {
    if (s->node_capacity > UINT32_MAX / 2 - 8) return 0;
    uint32_t capacity = 2 * s->node_capacity + 8;
    node *nodes = tc_memory(s->nodes, capacity, sizeof *nodes);
    if (!nodes) return 0;
    s->nodes = nodes;
    s->node_capacity = capacity;
  }
  s->nodes[s->nnodes++] = (node){.before = before, .arguments = arguments};
  return s->nnodes;
}

/* A term without unknowns and indices in which no application is left to be computed. */
static bool is_closed(const TcNode *n) {
  return n->ground && !n->loose && (n->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH | TC_INFO_HAS_APPLICATION |
                                                       TC_INFO_HAS_BUILDER)) == TC_INFO_KNOWN;
}

/* One that has no name either. Two such terms are equal only if they are one term, so they are told apart by their
 * numbers. The same holds of terms with names. But the flag is that of a text marker as well, and what it copies is
 * not known here. */
static bool is_value(const TcNode *n) { return is_closed(n) && !(n->binder_flags & TC_INFO_HAS_LOCAL_NAME); }

bool tc_conclusions_value(const TcTerms *terms, TcTerm term) { return is_value(tc_node_ro(terms, term)); }

/* What leads on from a place: a term, or an operation with so many arguments. */
typedef struct {
  TcTerm term;
  uint32_t first;
} argument_list;

static TcTerm argument_at(const TcTerms *terms, argument_list list, uint32_t i) {
  return tc_item_fast(terms, list.term, list.first + i);
}

typedef struct {
  bool given;
  uint32_t what, arguments;
  argument_list items;
} direction;
#define WHOLE_TERM UINT32_MAX /* in place of the arguments */

static bool names_tuples(const TcTerms *terms, const TcNode *symbol) {
  return symbol->length == sizeof TR_TUPLE - 1 && !memcmp(terms->byte + symbol->start, TR_TUPLE, sizeof TR_TUPLE - 1);
}

/* The operation of a term, zero for a tuple. The name of a tuple stands before its fields where the first of them is a
 * symbol. */
static direction operation_at(const TcConclusions *s, TcTerm term) {
  const TcTerms *terms = s->terms;
  const TcNode *n = tc_node_ro(terms, term);
  if (n->kind == TC_SYMBOL) return (direction){s->keeps(terms, term), term, 0, {0}};
  if (n->kind != TC_EXPRESSION) return (direction){0};
  if (!n->length) return (direction){true, 0, 0, {0}};
  TcTerm head = tc_expression_label(n->value);
  const TcNode *first = tc_node_ro(terms, head);
  if (first->kind == TC_BINDING) return (direction){0};
  if (first->kind != TC_SYMBOL) return (direction){true, 0, n->length, {term, 0}};
  return (direction){s->keeps(terms, head), names_tuples(tc_owner(terms, head), first) ? 0 : head,
                     n->length - 1, {term, 1}};
}

static direction direction_at(const TcConclusions *s, TcTerm term, bool whole) {
  if (!term) return (direction){0};
  const TcNode *n = tc_node_ro(s->terms, term);
  if (n->kind == TC_STRING || n->kind == TC_INTEGER || n->kind == TC_BIG_INTEGER ||
      (n->kind == TC_EXPRESSION && tc_binder_tag(s->terms, term) == TC_BINDER_NAME))
    return (direction){true, term, WHOLE_TERM, {0}};
  return whole ? (direction){is_value(n), term, WHOLE_TERM, {0}} : operation_at(s, term);
}

static way way_to(const TcConclusions *s, uint32_t at) {
  way w = {0};
  for (uint32_t i = at; s->nodes[i - 1].before; i = s->nodes[i - 1].before) ++w.count;
  for (uint32_t i = at, k = w.count; k--; i = s->nodes[i - 1].before) {
    w.places[k] = s->nodes[s->nodes[i - 1].before - 1].at;
    w.arguments[k] = s->nodes[i - 1].arguments;
  }
  return w;
}

/* What a conclusion has at a place, or zero where an unknown is around it. `terms` are those that it has at the
 * places of the way, counted from one. */
static TcTerm stated_at(const TcConclusions *s, TcTerm input, const TcTerm *terms, place at) {
  if (!at.step) return input;
  direction around = terms[at.step] ? operation_at(s, terms[at.step]) : (direction){0};
  return around.given && at.argument < around.arguments ? argument_at(s->terms, around.items, at.argument) : 0;
}

static void stated_on(const TcConclusions *s, const way *w, TcTerm input, TcTerm *terms) {
  for (uint32_t i = 0; i < w->count; ++i) terms[i + 1] = stated_at(s, input, terms, w->places[i]);
}

/* A place that can tell inferences apart, with what these have there. */
typedef struct {
  place from; /* a question comes to it by way of this one */
  bool inside; /* and it is in there */
  TcTerm terms[COMPARED];
} open_place;

/* The most of these inferences that can be left when a question is looked at in this place, and what all of them that
 * say something about it have in common. */
static uint32_t most_left(const TcConclusions *s, const open_place *p, uint32_t count, bool whole, direction *common) {
  direction groups[COMPARED];
  uint32_t sizes[COMPARED], ngroups = 0, open = 0, most = 0;
  for (uint32_t i = 0; i < count; ++i) {
    direction d = direction_at(s, p->terms[i], whole);
    if (!d.given) { ++open; continue; }
    uint32_t g = 0;
    while (g < ngroups && (groups[g].what != d.what || groups[g].arguments != d.arguments)) ++g;
    if (g == ngroups) {
      groups[ngroups++] = d;
      sizes[g] = 0;
    }
    if (++sizes[g] > most) most = sizes[g];
  }
  *common = ngroups == 1 ? groups[0] : (direction){0};
  return open + most;
}

static bool looked_at(const way *w, place p) {
  for (uint32_t i = 0; i < w->count; ++i)
    if (w->places[i].step == p.step && w->places[i].argument == p.argument && w->places[i].whole == p.whole) return true;
  return false;
}

/* The places next to those that have been looked at on the way: the input itself, and the arguments of the operations
 * that were found. Zero without memory for them. */
static uint32_t next_places(const TcConclusions *s, const node *n, const way *w, uint32_t count, open_place *places) {
  uint32_t found = 0;
  if (!looked_at(w, (place){0})) places[found++].from = (place){0};
  for (uint32_t i = 0; i < w->count; ++i)
    for (uint32_t k = 0; k < w->arguments[i] && found < PLACES; ++k) {
      place p = {.step = i + 1, .argument = k};
      if (!looked_at(w, p)) places[found++].from = p;
    }
  for (uint32_t i = 0; i < count; ++i) {
    /* when there are many, some from everywhere */
    TcTerm terms[LONGEST_WAY + 1], input = s->inputs[n->numbers.items[(size_t)i * n->numbers.count / count]];
    stated_on(s, w, input, terms);
    for (uint32_t k = 0; k < found; ++k) places[k].terms[i] = stated_at(s, input, terms, places[k].from);
  }
  return found;
}

/* Find a place at which questions of this node are looked at: the one that leaves the fewest inferences for any
 * question. It can be inside of terms with one and the same operation. Then this operation is looked at first. */
static void choose_place(TcConclusions *s, uint32_t at) {
  node *n = &s->nodes[at - 1];
  n->looked = n->numbers.count;
  way w = way_to(s, at);
  if (w.count == LONGEST_WAY) return;
  uint32_t count = n->numbers.count < COMPARED ? n->numbers.count : COMPARED, fewest = count;
  open_place *places = tc_memory(NULL, PLACES, sizeof *places);
  if (!places) return;
  for (uint32_t i = 0; i < PLACES; ++i) places[i].inside = false;
  uint32_t nplaces = next_places(s, n, &w, count, places);
  place best = {0};
  for (uint32_t i = 0; i < nplaces; ++i) {
    direction operation, term;
    place from = places[i].from;
    uint32_t left = most_left(s, &places[i], count, false, &operation);
    if (left < fewest) {
      fewest = left;
      best = from;
    }
    from.whole = true;
    if ((places[i].inside || !looked_at(&w, from)) && (left = most_left(s, &places[i], count, true, &term)) < fewest) {
      fewest = left;
      best = places[i].inside ? places[i].from : from;
    }
    if (!operation.given || operation.arguments == WHOLE_TERM) continue;
    for (uint32_t k = 0; k < operation.arguments && nplaces < PLACES; ++k, ++nplaces) {
      places[nplaces].from = places[i].from;
      places[nplaces].inside = true;
      for (uint32_t j = 0; j < count; ++j)
        places[nplaces].terms[j] = stated_at(s, 0, (TcTerm[]){0, places[i].terms[j]}, (place){.step = 1, .argument = k});
    }
  }
  free(places);
  if (fewest == count) return;
  uint32_t others = make_node(s, at, 0);
  n = &s->nodes[at - 1];
  n->others = others;
  n->at = best;
  n->leads = others != 0;
}

/* Whether a place is looked at here. One is looked for when there are many inferences, or when enough of them have been
 * compared with questions to pay for it, and again where the list has doubled in between. */
static bool leads_on(TcConclusions *s, uint32_t at) {
  enum { MANY = 4, ENOUGH = 16 };
  node *n = &s->nodes[at - 1];
  if (n->leads) return true;
  if (n->numbers.count < 2 || n->numbers.count / 2 < n->looked) return false;
  if (n->numbers.count < MANY && n->compared < ENOUGH) {
    n->compared += n->numbers.count;
    return false;
  }
  choose_place(s, at);
  return s->nodes[at - 1].leads;
}

/* Put the inferences that have come to a node into the lists behind it. False without memory for them. */
static bool hand_on(TcConclusions *s, uint32_t at) {
  way w = way_to(s, at);
  place p = s->nodes[at - 1].at;
  for (;;) {
    node *n = &s->nodes[at - 1];
    if (n->handed == n->numbers.count) return true;
    uint32_t number = n->numbers.items[n->handed];
    TcTerm terms[LONGEST_WAY + 1];
    stated_on(s, &w, s->inputs[number], terms);
    direction d = direction_at(s, stated_at(s, s->inputs[number], terms, p), p.whole);
    number_list *list = &n->open;
    if (d.given) {
      uint32_t next = tc_triple_get(&s->behind, at, d.what, d.arguments);
      if (!next) {
        next = make_node(s, at, d.arguments == WHOLE_TERM ? 0 : d.arguments);
        if (!next || !tc_triple_put(&s->behind, at, d.what, d.arguments, next)) return false;
      }
      list = &s->nodes[next - 1].own;
    }
    if (!push_number(list, number)) return false;
    ++s->nodes[at - 1].handed;
  }
}

/* Take what stands in these lists since the last time, in the order of the numbers. */
static bool take_numbers(node *n, const number_list *open) {
  while (n->own_taken < n->own.count || n->open_taken < open->count) {
    bool own = n->own_taken < n->own.count &&
               (n->open_taken == open->count || n->own.items[n->own_taken] < open->items[n->open_taken]);
    if (!push_number(&n->numbers, own ? n->own.items[n->own_taken] : open->items[n->open_taken])) return false;
    ++*(own ? &n->own_taken : &n->open_taken);
  }
  return true;
}

bool tc_conclusions_add(TcConclusions *s, uint32_t judgment, TcTerm input, size_t number) {
  s->asked = false;
  if (number > UINT32_MAX) return false;
  while (number >= s->input_capacity) {
    TcTerm *inputs = tc_memory_more(s->inputs, &s->input_capacity, sizeof *inputs);
    if (!inputs) return false;
    s->inputs = inputs;
  }
  while (judgment >= s->judgments) {
    size_t before = s->judgments;
    uint32_t *roots = tc_memory_more(s->roots, &s->judgments, sizeof *roots);
    if (!roots) return false;
    s->roots = roots;
    for (size_t i = before; i < s->judgments; ++i) roots[i] = 0;
  }
  if (!s->roots[judgment] && !(s->roots[judgment] = make_node(s, 0, 0))) return false;
  s->inputs[number] = input;
  return push_number(&s->nodes[s->roots[judgment] - 1].numbers, (uint32_t)number);
}

const uint32_t *tc_conclusions_for(TcConclusions *s, uint32_t judgment, TcTerm input, uint32_t *count) {
  uint32_t at = judgment < s->judgments ? s->roots[judgment] : 0;
  *count = 0;
  if (!at) return NULL;
  bool closed = input && is_closed(tc_node_ro(s->terms, input));
  argument_list items[LONGEST_WAY + 1];
  for (uint32_t step = 1; input && leads_on(s, at); ++step) {
    if (s->nodes[at - 1].handed < s->nodes[at - 1].numbers.count && !hand_on(s, at)) break;
    const node *n = &s->nodes[at - 1];
    TcTerm term = n->at.step ? argument_at(s->terms, items[n->at.step], n->at.argument) : input;
    direction d = direction_at(s, term, n->at.whole);
    if (!d.given && !closed) break; /* any term can come to stand there */
    uint32_t next = d.given ? tc_triple_get(&s->behind, at, d.what, d.arguments) : 0;
    if (!next) next = n->others;
    if (!take_numbers(&s->nodes[next - 1], &n->open)) break;
    items[step] = d.items;
    at = next;
  }
  *count = s->nodes[at - 1].numbers.count;
  return s->nodes[at - 1].numbers.items;
}

size_t tc_conclusions_next(TcConclusions *s, uint32_t judgment, TcTerm input, size_t after) {
  if (!s->asked || s->judgment != judgment || s->input != input || s->after > after) {
    s->found = tc_conclusions_for(s, judgment, input, &s->nfound);
    s->judgment = judgment;
    s->input = input;
    s->at = 0;
    s->asked = true;
  }
  s->after = after;
  while (s->at < s->nfound && s->found[s->at] <= after) ++s->at;
  return s->at < s->nfound ? s->found[s->at] : 0;
}

void tc_conclusions_forget(TcConclusions *s) { s->asked = false; }
