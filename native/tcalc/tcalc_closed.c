/* tcalc_closed.c: the schemes of an inference and closed terms, see tcalc_closed.h.
 *
 * A scheme is translated once into two lists of parts. Those of a match stand in the order in which a walk
 * from the root meets them, those of a fill in the order in which the terms are made: arguments first.
 * A scheme that is large when it is written out can have few different parts. The lists of such a one have each
 * part once and say where it stands again. The same term has to stand there, whatever the variables are.
 *
 * The solver has read the schemes. Closed terms are read and made in the table alone. The node of a term says what
 * form it has, how far its indices reach, and whether an application or a name is in it. Most terms of a search are
 * never looked at by a solver, so nothing is kept for one until it is (tr_term_of). */
#include "tcalc_closed.h"
#include "tcalc_binder.h"
#include "tcalc_memory.h"
#include "tcalc_records.h"
#include "tcalc_solver_internal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
  SAME,     /* this very term */
  OPENED,   /* a name that the inference has opened */
  VARIABLE, /* a variable alone */
  HEADED,   /* in a match: an expression that begins with `what`, with `count` terms behind it. Also a tuple whose
               first field is always the same */
  FIELDS,   /* in a match: any other tuple of `count` */
  APPLIED,  /* in a match: a variable at arguments, see `application` */
  MADE,     /* in a fill: the expression of the last `count` terms made */
  TUPLE,    /* in a fill: the tuple of them */
  COMPUTED, /* in a fill: a variable at the last `count` terms made */
  UNDER,    /* in a fill: a variable at the `count` innermost bound variables */
  KEEP,     /* the term of the part that follows, in a fill the last one made, gets the place `what` */
  AGAIN     /* the term that has this place */
} part_kind;

typedef struct {
  uint32_t kind;
  uint32_t what; /* the term, or the number of the name, the variable or the application */
  uint32_t count;
} part;

typedef struct {
  part *items;
  size_t count, cap;
} part_list;

typedef struct {
  uint32_t variable, count;
  uint32_t scheme; /* the application itself, for a fill */
  size_t atoms;    /* the arguments of a pattern */
  bool pattern;    /* the arguments are different bound variables and opened names */
  bool innermost;  /* they are the innermost bound variables, in the order of their binders */
} application;

typedef struct {
  size_t match, fill, nmatch, nfill;
  uint32_t places; /* for the terms that its lists keep */
} scheme;

typedef struct {
  uint64_t key;
  uint32_t round, value;
} slot;

/* A term that is made again with other leaves, and its next item. */
typedef struct {
  tr_term term;
  uint32_t below, next; /* so many binders are around its items */
} rewriting;

/* A part of a match that is left for the end: a variable at arguments, and the term in its place. */
typedef struct {
  uint32_t application;
  tr_term value;
} later;

struct TcClosed {
  tr_ctx *ctx;
  TcTerms *terms;                       /* its table */
  tr_term lambda, apply, index, name;   /* the marks of the binding forms, once the table has one */
  tr_term tuple;                        /* the name of a tuple */
  scheme *schemes; /* none has the number 0 */
  size_t nschemes, scheme_cap;
  part_list parts;
  application *applications;
  size_t napplications, application_cap;
  tr_term *atoms;
  size_t natoms, atom_cap;
  slot *numbers; /* of the schemes, by their terms */
  size_t number_cap;
  uint8_t *normal; /* by term: 1 nothing in it can be computed, 2 something can, 0 is not known */
  size_t normal_cap;
  slot *memo;
  size_t memo_cap, memo_count;
  uint32_t round;
  tr_term *stack; /* of a match or a fill */
  size_t stack_cap;
  tr_term *made; /* of a walk */
  size_t made_cap;
  rewriting *steps;
  size_t step_cap;
  tr_term *named; /* the atoms of a pattern where it is read */
  size_t named_cap;
  tr_term *items; /* of an expression that is made, or the arguments that a solver reads */
  size_t item_cap;
  later *waiting;
  size_t nwaiting, waiting_cap;
  uint32_t *taken; /* the variables that have got their value in this match */
  size_t ntaken, taken_cap;
  tr_term *kept; /* by place, in this match or fill */
  size_t kept_cap;
};

/* A scheme with more parts than MOST_PARTS is no written one: its equal parts are looked for. In a term with more than a
 * FEW parts to be made again, equal ones are made once. */
#ifndef TC_CLOSED_MOST_PARTS
#define TC_CLOSED_MOST_PARTS (1 << 16)
#endif
#ifndef TC_CLOSED_FEW_PARTS
#define TC_CLOSED_FEW_PARTS 128
#endif
enum { MOST_PARTS = TC_CLOSED_MOST_PARTS, FEW = TC_CLOSED_FEW_PARTS };

static void *resize(void *p, size_t count, size_t size) {
  void *q = tc_memory(p, count, size);
  if (!q) tc_out_of_memory();
  return q;
}

static size_t enough(size_t cap, size_t count) {
  if (!cap) cap = 16;
  while (cap < count) {
    if (cap > SIZE_MAX / 2) tc_out_of_memory();
    cap *= 2;
  }
  return cap;
}

#define ROOM(array, cap, count) do { \
  if ((count) > (cap)) { \
    size_t cap_ = enough((cap), (count)); \
    (array) = resize((array), cap_, sizeof *(array)); \
    (cap) = cap_; \
  } \
} while (0)

#define PUSH(array, count, cap, ...) do { \
  ROOM(array, cap, (count) + 1); \
  (array)[(count)++] = (__VA_ARGS__); \
} while (0)

/* Notes about things with numbers, zero for one without a note. */
static void note_room(uint8_t **notes, size_t *cap, size_t count) {
  if (count <= *cap) return;
  size_t more = enough(*cap, count);
  *notes = resize(*notes, more, 1);
  memset(*notes + *cap, 0, more - *cap);
  *cap = more;
}

TcClosed *tc_closed_new(tr_ctx *ctx) {
  TcClosed *c = calloc(1, sizeof *c);
  if (!c) tc_out_of_memory();
  c->ctx = ctx;
  c->terms = tr_ctx_table(ctx);
  tc_closed_clear(c);
  return c;
}

void tc_closed_free(TcClosed *c) {
  if (!c) return;
  free(c->schemes);
  free(c->parts.items);
  free(c->applications);
  free(c->atoms);
  free(c->numbers);
  free(c->normal);
  free(c->memo);
  free(c->stack);
  free(c->made);
  free(c->steps);
  free(c->named);
  free(c->items);
  free(c->waiting);
  free(c->taken);
  free(c->kept);
  free(c);
}

void tc_closed_clear(TcClosed *c) {
  c->lambda = c->apply = c->index = c->name = c->tuple = TR_NONE;
  c->nschemes = 0;
  PUSH(c->schemes, c->nschemes, c->scheme_cap, (scheme){0});
  c->parts.count = c->napplications = c->natoms = 0;
  if (c->number_cap) memset(c->numbers, 0, c->number_cap * sizeof *c->numbers);
  if (c->normal_cap) memset(c->normal, 0, c->normal_cap);
}

static size_t hashed(uint64_t key) {
  key ^= key >> 30;
  key *= 0xbf58476d1ce4e5b9u;
  key ^= key >> 27;
  key *= 0x94d049bb133111ebu;
  return (size_t)(key ^ key >> 31);
}

/* The slots of one round. A slot of another round is free. */

static uint32_t slot_get(const slot *slots, size_t cap, uint32_t round, uint64_t key) {
  for (size_t i = hashed(key) & (cap - 1); slots[i].round == round; i = (i + 1) & (cap - 1))
    if (slots[i].key == key) return slots[i].value;
  return 0;
}

static void slot_put(slot *slots, size_t cap, slot s) {
  size_t i = hashed(s.key) & (cap - 1);
  while (slots[i].round == s.round) i = (i + 1) & (cap - 1);
  slots[i] = s;
}

static void slot_room(slot **slots, size_t *cap, uint32_t round, size_t count) {
  if (2 * count <= *cap) return;
  size_t more = enough(*cap, 4 * (count + 16));
  slot *bigger = tc_memory_zero(more, sizeof *bigger);
  if (!bigger) tc_out_of_memory();
  for (size_t i = 0; i < *cap; ++i)
    if ((*slots)[i].round == round) slot_put(bigger, more, (*slots)[i]);
  free(*slots);
  *slots = bigger;
  *cap = more;
}

/* What one walk has made of a term below so many binders. */

static void memo_begin(TcClosed *c) {
  if (++c->round == 0) {
    if (c->memo_cap) memset(c->memo, 0, c->memo_cap * sizeof *c->memo);
    c->round = 1;
  }
  c->memo_count = 0;
}

static tr_term memo_get(const TcClosed *c, tr_term term, uint32_t below) {
  return c->memo_count ? slot_get(c->memo, c->memo_cap, c->round, (uint64_t)term << 32 | below) : TR_NONE;
}

static void memo_put(TcClosed *c, tr_term term, uint32_t below, tr_term value) {
  slot_room(&c->memo, &c->memo_cap, c->round, ++c->memo_count);
  slot_put(c->memo, c->memo_cap, (slot){(uint64_t)term << 32 | below, c->round, value});
}

/* Terms. Each binding form is an expression with a mark at its head. An operation stands before its arguments, and
 * alone it is a symbol. A tuple is its fields alone: its name stands before them only where the first field is a
 * symbol, which would be read as an operation otherwise. */

static const TcNode *node_of(const TcClosed *c, tr_term term) { return &c->terms->node[term]; }

/* What stands at the head of an expression, and any item of one. The last item of a number is made where it is looked
 * at, and then no address changes. */
static tr_term head_of(const TcClosed *c, const TcNode *n) { return c->terms->item[n->start]; }
static tr_term item_of(const TcClosed *c, const TcNode *n, uint32_t i) { return tc_read_item(c->terms, (size_t)n->start + i); }

static void make_marks(TcClosed *c) {
  c->lambda = tc_binding(c->terms, TC_BINDER_LAMBDA);
  c->apply = tc_binding(c->terms, TC_BINDER_APPLY);
  c->index = tc_binding(c->terms, TC_BINDER_INDEX);
  c->name = tc_binding(c->terms, TC_BINDER_NAME);
}

/* As long as the table has no binding form there is none to be known. */
static void know_marks(TcClosed *c) {
  if (!c->lambda && c->terms->has_binding) make_marks(c);
  if (!c->tuple) c->tuple = tc_symbol(c->terms, TR_TUPLE, strlen(TR_TUPLE));
}

/* An abstraction, a bound variable or a name, each of which is its mark and one term. */
static bool is_form(const TcClosed *c, const TcNode *n, tr_term mark) {
  return n->kind == TC_EXPRESSION && n->length == 2 && head_of(c, n) == mark;
}

static bool is_application(const TcClosed *c, tr_term term) {
  const TcNode *n = node_of(c, term);
  return n->kind == TC_EXPRESSION && n->length && head_of(c, n) == c->apply;
}

static uint64_t number_of(const TcClosed *c, const TcNode *form) { return (uint64_t)node_of(c, item_of(c, form, 1))->value; }

static tr_term made_of(TcClosed *c, tr_term first, tr_term second) {
  return first && second ? tc_expression(c->terms, (tr_term[]){first, second}, 2) : TR_NONE;
}

static tr_term numbered(TcClosed *c, tr_term mark, uint64_t number) {
  return made_of(c, mark, tc_integer(c->terms, (int64_t)number));
}

/* These terms behind another one. */
static tr_term headed(TcClosed *c, tr_term head, const tr_term *terms, uint32_t count) {
  if (!head) return TR_NONE;
  ROOM(c->items, c->item_cap, (size_t)count + 1);
  c->items[0] = head;
  if (count) memcpy(c->items + 1, terms, count * sizeof *terms);
  return tc_expression(c->terms, c->items, count + 1);
}

static tr_term tuple_of(TcClosed *c, const tr_term *fields, uint32_t count) {
  if (count && fields[0] && node_of(c, fields[0])->kind == TC_SYMBOL) return headed(c, c->tuple, fields, count);
  return tc_expression(c->terms, fields, count);
}

/* Whether the term is a tuple of so many fields, of which there is one at least. They are its last items. */
static bool has_fields(const TcClosed *c, const TcNode *n, uint32_t count) {
  if (n->kind != TC_EXPRESSION || n->length < count) return false;
  if (n->length > count) return n->length == count + 1 && head_of(c, n) == c->tuple;
  uint8_t first = node_of(c, head_of(c, n))->kind;
  return first != TC_SYMBOL && first != TC_BINDING;
}

/* Whether the table has counted how many binders a term needs around it. Then it has done so for its parts. */
static bool bound_known(const TcNode *n) {
  return (n->binder_flags & (TC_INFO_KNOWN | TC_INFO_RANGE_HIGH)) == TC_INFO_KNOWN;
}

/* Whether no index of the term belongs to a binder further out than so many. */
static bool bound_within(const TcNode *n, uint32_t binders) { return bound_known(n) && n->loose <= binders; }

/* The form that the table has noted for a term with its bound: an abstraction or a bound variable. */
static bool noted_form(const TcNode *n, unsigned form) { return (n->binder_flags & TC_INFO_EDIT_MASK) == form; }

/* False only for a term without an application. */
static bool can_apply(const TcNode *n) {
  return (n->binder_flags & (TC_INFO_KNOWN | TC_INFO_HAS_APPLICATION)) != TC_INFO_KNOWN;
}

/* Whether nothing in the term can be computed: no abstraction is applied, and no application is applied again. Each
 * term gets its note once, whichever term it was looked at for. */
static bool normal(TcClosed *c, tr_term root) {
  if (!can_apply(node_of(c, root))) return true;
  note_room(&c->normal, &c->normal_cap, c->terms->nodes);
  size_t count = 0;
  if (!c->normal[root]) PUSH(c->made, count, c->made_cap, root);
  while (count) {
    size_t before = count;
    tr_term t = c->made[count - 1];
    const TcNode *n = node_of(c, t);
    uint32_t length = n->kind == TC_EXPRESSION ? n->length : 0;
    uint8_t note = 1;
    if (is_application(c, t)) {
      tr_term head = length > 2 ? item_of(c, n, 1) : TR_NONE;
      if (!head || is_form(c, node_of(c, head), c->lambda) || is_application(c, head)) note = 2;
    }
    for (uint32_t i = 0; note == 1 && i < length; ++i) {
      tr_term argument = item_of(c, n, i);
      if (!can_apply(node_of(c, argument))) continue;
      if (c->normal[argument] == 2) note = 2;
      else if (!c->normal[argument]) PUSH(c->made, count, c->made_cap, argument);
    }
    if (note == 1 && count > before) continue;
    c->normal[t] = note;
    count = before - 1;
  }
  return c->normal[root] == 1;
}

/* What a head at arguments is: one application with those that the head has already, or what the solver computes for
 * an abstraction. */
static tr_term at_arguments(TcClosed *c, tr_term head, const tr_term *arguments, uint32_t count) {
  const TcNode *n = node_of(c, head);
  if (!count) return head;
  if (is_form(c, n, c->lambda)) {
    ROOM(c->items, c->item_cap, count);
    for (uint32_t i = 0; i < count; ++i)
      if (!(c->items[i] = tr_term_of(c->ctx, arguments[i]))) return TR_NONE;
    head = tr_term_of(c->ctx, head);
    return head ? tr_beta_reduce(c->ctx, head, c->items, count) : TR_NONE;
  }
  uint32_t own = is_application(c, head) ? n->length : 2;
  ROOM(c->items, c->item_cap, (size_t)own + count);
  c->items[0] = c->apply;
  if (own == 2) c->items[1] = head;
  if (is_application(c, head)) memcpy(c->items, c->terms->item + n->start, own * sizeof *c->items);
  memcpy(c->items + own, arguments, count * sizeof *arguments);
  return tc_expression(c->terms, c->items, own + count);
}

/* Whether a term stays below so many binders, as the table shows without looking at its parts. */
typedef bool (*staying)(const TcClosed *c, const void *data, tr_term term, uint32_t below);

/* What stands in the place of another term, or TR_NONE if its parts have to be looked at. `failed` if nothing can. */
typedef tr_term (*new_leaf)(TcClosed *c, const void *data, tr_term term, uint32_t below, bool *failed);

/* The expression made again from these parts. What is applied in it may have become an abstraction. */
static tr_term made_again(TcClosed *c, tr_term term, const tr_term *parts, uint32_t count) {
  const TcNode *n = node_of(c, term);
  if (parts[0] == c->apply && parts[1] != item_of(c, n, 1)) return at_arguments(c, parts[1], parts + 2, count - 2);
  return parts[0] == head_of(c, n) ? tc_expression(c->terms, parts, count) : tuple_of(c, parts, count);
}

/* The term with other leaves. In a term with more than a FEW parts each one is looked at once for each number of
 * binders around it, and the walk has a stack of its own: neither shared nor deep terms are a danger. TR_NONE if a
 * leaf has failed, or without memory. It is written out for each kind of leaf, since most items stay as they are and
 * to find that out is most of the work. The items of a number stay, so none of them is read here. */
static inline __attribute__((always_inline)) tr_term with_leaves(TcClosed *c, tr_term root, staying stays, new_leaf leaf,
                                                                 const void *data, bool *failed) {
  size_t nsteps = 0, first = 0, met = 0; /* the new items of the term at hand stand in `made` from `first` on */
  tr_term out = stays(c, data, root, 0) ? root : leaf(c, data, root, 0, failed);
  if (out || *failed) return out;
  memo_begin(c);
  ROOM(c->made, c->made_cap, node_of(c, root)->length);
  rewriting at = {.term = root, .below = noted_form(node_of(c, root), TC_INFO_EDIT_LAMBDA)};
  for (;;) {
    const TcNode *n = node_of(c, at.term);
    const tr_term *item = c->terms->item + n->start;
    tr_term *made = c->made + first, inner = TR_NONE;
    uint32_t count = n->length;
    for (; at.next < count && stays(c, data, inner = item[at.next], at.below); ++at.next) made[at.next] = inner;
    if (at.next < count) {
      out = leaf(c, data, inner, at.below, failed);
      if (*failed) return TR_NONE;
      if (!out && ++met > FEW) out = memo_get(c, inner, at.below);
      if (!out) {
        PUSH(c->steps, nsteps, c->step_cap, at);
        n = node_of(c, inner);
        first += count;
        ROOM(c->made, c->made_cap, first + n->length);
        at = (rewriting){.term = inner, .below = at.below + noted_form(n, TC_INFO_EDIT_LAMBDA)};
        continue;
      }
    } else {
      inner = at.term;
      bool alike = made[0] == item[0] && made[0] != c->apply;
      if (!(out = alike ? tc_expression(c->terms, made, count) : made_again(c, inner, made, count)) || !nsteps) return out;
      at = c->steps[--nsteps];
      first -= node_of(c, at.term)->length;
      if (met > FEW) memo_put(c, inner, at.below, out);
    }
    c->made[first + at.next++] = out;
  }
}

/* Terms in the places of the innermost variables of an open term, that of the outermost one first. */
typedef struct {
  const tr_term *terms;
  uint32_t count;
} replacement;

static inline __attribute__((always_inline)) bool not_replaced(const TcClosed *c, const void *data, tr_term term, uint32_t below) {
  (void)data;
  return bound_within(node_of(c, term), below);
}

static inline __attribute__((always_inline)) tr_term replaced(TcClosed *c, const void *data, tr_term term, uint32_t below,
                                                              bool *failed) {
  const replacement *r = data;
  const TcNode *n = node_of(c, term);
  if (!noted_form(n, TC_INFO_EDIT_INDEX)) return TR_NONE;
  uint64_t index = (uint64_t)(uint32_t)(n->loose - 1) - below; /* a variable needs one binder more than its number */
  if (index >= r->count) return numbered(c, c->index, index - r->count + below);
  tr_term value = r->terms[r->count - 1 - index];
  if (!below || bound_within(node_of(c, value), 0)) return value;
  value = tr_term_of(c->ctx, value);
  if (value) value = tr_shift_bvar(c->ctx, value, (int32_t)below, 0);
  *failed = !value;
  return value;
}

/* A value at arguments, which can contain variables bound around the place. TR_NONE if there is still something
 * to compute in the end. */
static tr_term applied(TcClosed *c, tr_term value, const tr_term *arguments, uint32_t count) {
  bool failed = false;
  replacement r = {arguments, 0};
  for (const TcNode *n; r.count < count && is_form(c, n = node_of(c, value), c->lambda); ++r.count) value = item_of(c, n, 1);
  if (r.count) value = with_leaves(c, value, not_replaced, replaced, &r, &failed);
  if (value && r.count < count) value = at_arguments(c, value, arguments + r.count, count - r.count);
  return value && normal(c, value) ? value : TR_NONE;
}

/* The same at the innermost variables bound around the place. */
static tr_term body_under(TcClosed *c, tr_term value, uint32_t count) {
  tr_term body = value;
  uint32_t i = 0;
  for (const TcNode *n; i < count && is_form(c, n = node_of(c, body), c->lambda); ++i) body = item_of(c, n, 1);
  if (i == count) return body;
  ROOM(c->named, c->named_cap, count);
  for (i = 0; i < count; ++i)
    if (!(c->named[i] = numbered(c, c->index, count - 1 - i))) return TR_NONE;
  return applied(c, value, c->named, count);
}

/* New variables in the places of bound variables and of names. */
typedef struct {
  const tr_term *atoms;
  uint32_t count, least; /* the least of the names, UINT32_MAX without one */
  TcNames *names;
} abstraction;

static bool not_abstracted(const TcClosed *c, const void *data, tr_term term, uint32_t below) {
  const abstraction *a = data;
  return bound_within(node_of(c, term), below) && (a->least == UINT32_MAX || tc_names_before(a->names, term, a->least));
}

static tr_term abstracted(TcClosed *c, const void *data, tr_term term, uint32_t below, bool *failed) {
  const abstraction *a = data;
  const TcNode *n = node_of(c, term);
  bool named = is_form(c, n, c->name);
  if (!named && !is_form(c, n, c->index)) return TR_NONE;
  uint64_t index = named ? 0 : number_of(c, n) - below;
  for (uint32_t i = 0; i < a->count; ++i) {
    const TcNode *atom = node_of(c, a->atoms[i]);
    if (named ? a->atoms[i] == term : is_form(c, atom, c->index) && number_of(c, atom) == index)
      return numbered(c, c->index, (uint64_t)below + a->count - 1 - i);
  }
  if (named) return term;
  *failed = true; /* a variable bound around the place, which a value cannot have */
  return TR_NONE;
}

/* The names that a value can have. */

static bool sees(const TcClosedPlace *place, uint32_t variable, uint32_t name) {
  uint32_t at = place->depths ? place->depths[variable] : 0;
  if (!place->parents) return name < at;
  while (at && at != name + 1) at = place->parents[at - 1];
  return at != 0;
}

typedef struct {
  const TcClosedPlace *place;
  uint32_t variable;
} looking;

static bool name_seen(uint32_t name, void *data) {
  const looking *l = data;
  uint32_t opened = name - l->place->first;
  return opened >= l->place->opened || sees(l->place, l->variable, opened);
}

static bool names_seen(const TcClosedPlace *place, uint32_t variable, tr_term value) {
  looking l = {place, variable};
  return !place->opened || tc_names_visit(place->names, value, place->first, name_seen, &l);
}

/* The translation of a scheme. */

/* A part without parts of its own. */
static bool leaf_part(const tr_ctx *ctx, tr_term t, part *p) {
  tr_kind kind = tr_term_kind(ctx, t);
  if (tr_term_is_rigid(ctx, t) && !tr_term_has_text(ctx, t)) *p = (part){SAME, t, 0};
  else if (kind == TR_LOCAL) *p = (part){VARIABLE, tr_term_index(ctx, t), 0};
  else if (kind == TR_FRESH) *p = (part){OPENED, tr_term_index(ctx, t), 0};
  else return false;
  return true;
}

/* Whether these operations read the form of a term with parts: it is an abstraction, or an operation that has no
 * meaning of its own. */
static bool plain_form(const tr_ctx *ctx, tr_term t) {
  tr_kind kind = tr_term_kind(ctx, t);
  return kind == TR_LAM || (kind == TR_APP && !tr_own_operation(tr_symbol_name(ctx, tr_term_symbol(ctx, t))));
}

/* What stands before the arguments of such a term, or TR_NONE for a tuple. */
static tr_term written_head(const TcClosed *c, tr_term t) {
  const TcNode *n = node_of(c, t);
  return n->length > tr_term_arity(c->ctx, t) ? head_of(c, n) : TR_NONE;
}

static bool applies_variable(const tr_ctx *ctx, tr_term t) {
  return tr_term_arity(ctx, t) >= 2 && tr_term_kind(ctx, tr_term_arg(ctx, t, 0)) == TR_LOCAL;
}

static bool at_atoms(const tr_ctx *ctx, tr_term t) {
  for (uint32_t i = 1; i < tr_term_arity(ctx, t); ++i) {
    tr_kind kind = tr_term_kind(ctx, tr_term_arg(ctx, t, i));
    if (kind != TR_BVAR && kind != TR_FRESH) return false;
    for (uint32_t j = 1; j < i; ++j)
      if (tr_term_arg(ctx, t, j) == tr_term_arg(ctx, t, i)) return false;
  }
  return true;
}

static bool at_innermost(const tr_ctx *ctx, tr_term t) {
  uint32_t arity = tr_term_arity(ctx, t);
  for (uint32_t i = 1; i < arity; ++i) {
    tr_term argument = tr_term_arg(ctx, t, i);
    if (tr_term_kind(ctx, argument) != TR_BVAR || tr_bvar_index(ctx, argument) != arity - 1 - i) return false;
  }
  return true;
}

/* The places of the terms in a list that has each part once. */
typedef struct {
  slot *slots;
  size_t cap;
  uint32_t count;
} places;

/* Whether the list has the part of this term already, and says so again. */
static bool stands_again(const places *kept, tr_term t, part_list *out) {
  uint32_t known = kept && kept->count ? slot_get(kept->slots, kept->cap, 1, t) : 0;
  if (known) PUSH(out->items, out->count, out->cap, (part){AGAIN, known - 1, 0});
  return known;
}

static void keep(places *kept, tr_term t, part_list *out) {
  slot_room(&kept->slots, &kept->cap, 1, (size_t)kept->count + 1);
  PUSH(out->items, out->count, out->cap, (part){KEEP, kept->count, 0});
  slot_put(kept->slots, kept->cap, (slot){t, 1, ++kept->count});
}

/* Each list has every part as often as it stands in the scheme, up to MOST_PARTS, or with `kept` once. `depth` is
 * how many terms wait at most when the list is gone through. */

static bool match_parts(TcClosed *c, tr_term root, uint32_t number, part_list *out, places *kept, size_t *depth) {
  tr_ctx *ctx = c->ctx;
  tr_term *todo = NULL;
  size_t count = 0, cap = 0;
  bool readable = true;
  PUSH(todo, count, cap, root);
  while (count && readable) {
    if (count > *depth) *depth = count;
    tr_term t = todo[--count];
    part p;
    bool leaf = leaf_part(ctx, t, &p);
    if (kept && !leaf) {
      if (stands_again(kept, t, out)) continue;
      keep(kept, t, out);
    }
    if (leaf) {
    } else if (is_application(c, t)) {
      uint32_t itself = t == root ? number : tc_closed_scheme(c, t);
      readable = itself && applies_variable(ctx, t);
      if (!readable) break;
      application a = {.variable = tr_term_index(ctx, tr_term_arg(ctx, t, 0)), .count = tr_term_arity(ctx, t) - 1,
                       .scheme = itself, .atoms = c->natoms, .pattern = at_atoms(ctx, t),
                       .innermost = at_innermost(ctx, t)};
      for (uint32_t i = 0; a.pattern && i < a.count; ++i)
        PUSH(c->atoms, c->natoms, c->atom_cap, tr_term_arg(ctx, t, i + 1));
      p = (part){APPLIED, (uint32_t)c->napplications, 0};
      PUSH(c->applications, c->napplications, c->application_cap, a);
    } else if (plain_form(ctx, t)) {
      tr_term head = written_head(c, t);
      uint32_t arity = tr_term_arity(ctx, t), first = 0;
      part field;
      if (!head && arity && leaf_part(ctx, tr_term_arg(ctx, t, 0), &field) && field.kind == SAME) head = field.what, first = 1;
      p = (part){head ? HEADED : FIELDS, head, arity - first};
      for (uint32_t i = arity; i-- > first;) PUSH(todo, count, cap, tr_term_arg(ctx, t, i));
    } else readable = false;
    if (readable) PUSH(out->items, out->count, out->cap, p);
    readable = readable && (kept || out->count <= MOST_PARTS);
  }
  free(todo);
  return readable;
}

/* A tuple can get its name when the values are there: if its first field is a variable, or one at arguments. */
static bool can_be_named(const TcClosed *c, tr_term t) {
  tr_term first = tr_term_arg(c->ctx, t, 0);
  return tr_term_kind(c->ctx, first) == TR_LOCAL || is_application(c, first);
}

static void wait_more(size_t *waiting, size_t *depth) {
  if (++*waiting > *depth) *depth = *waiting;
}

static bool fill_parts(TcClosed *c, tr_term root, part_list *out, places *kept, size_t *depth) {
  tr_ctx *ctx = c->ctx;
  typedef struct { tr_term term; bool complete; } visit;
  visit *todo = NULL;
  size_t count = 0, cap = 0, waiting = 0;
  bool readable = true;
  PUSH(todo, count, cap, (visit){root, false});
  while (count && readable) {
    visit v = todo[--count];
    tr_term t = v.term, head = TR_NONE;
    uint32_t first = 0;
    part p;
    bool leaf = leaf_part(ctx, t, &p);
    if (!leaf && !v.complete && stands_again(kept, t, out)) {
      wait_more(&waiting, depth);
      continue;
    }
    if (leaf) v.complete = true;
    else if (is_application(c, t)) {
      readable = applies_variable(ctx, t);
      if (!readable) break;
      bool innermost = at_innermost(ctx, t);
      p = (part){innermost ? UNDER : COMPUTED, tr_term_index(ctx, tr_term_arg(ctx, t, 0)), tr_term_arity(ctx, t) - 1};
      v.complete |= innermost;
      first = 1;
    } else if ((readable = plain_form(ctx, t))) {
      head = written_head(c, t);
      p = (part){head || !can_be_named(c, t) ? MADE : TUPLE, 0, tr_term_arity(ctx, t) + (head != 0)};
    }
    if (!readable) break;
    if (v.complete) {
      PUSH(out->items, out->count, out->cap, p);
      if (p.kind == MADE || p.kind == TUPLE || p.kind == COMPUTED) waiting -= p.count;
      wait_more(&waiting, depth);
      if (kept && !leaf) keep(kept, t, out);
      readable = kept || out->count <= MOST_PARTS;
      continue;
    }
    if (head) {
      PUSH(out->items, out->count, out->cap, (part){SAME, head, 0});
      wait_more(&waiting, depth);
    }
    PUSH(todo, count, cap, (visit){t, true});
    for (uint32_t i = tr_term_arity(ctx, t); i-- > first;) PUSH(todo, count, cap, (visit){tr_term_arg(ctx, t, i), false});
  }
  free(todo);
  return readable;
}

static size_t keep_parts(TcClosed *c, const part_list *list) {
  size_t at = c->parts.count;
  ROOM(c->parts.items, c->parts.cap, at + list->count);
  if (list->count) memcpy(c->parts.items + at, list->items, list->count * sizeof *list->items);
  c->parts.count += list->count;
  return at;
}

/* The numbers are kept one higher, so that a scheme that a solver has to read is known as well. */
uint32_t tc_closed_scheme(TcClosed *c, tr_term term) {
  if (!term) return 0;
  uint32_t known = c->number_cap ? slot_get(c->numbers, c->number_cap, 1, term) : 0;
  if (known) return known - 1;
  uint32_t number = (uint32_t)c->nschemes;
  PUSH(c->schemes, c->nschemes, c->scheme_cap, (scheme){0});
  know_marks(c);
  part_list match = {0}, fill = {0};
  places filled = {0}, matched = {0};
  size_t depth = 0;
  bool readable = fill_parts(c, term, &fill, NULL, &depth) && match_parts(c, term, number, &match, NULL, &depth);
  if (!readable && (fill.count > MOST_PARTS || match.count > MOST_PARTS)) {
    fill.count = match.count = 0;
    readable = fill_parts(c, term, &fill, &filled, &depth) && match_parts(c, term, number, &match, &matched, &depth);
  }
  ROOM(c->stack, c->stack_cap, depth + 1);
  if (readable)
    c->schemes[number] = (scheme){.match = keep_parts(c, &match), .fill = keep_parts(c, &fill),
                                  .nmatch = match.count, .nfill = fill.count,
                                  .places = filled.count > matched.count ? filled.count : matched.count};
  free(match.items);
  free(fill.items);
  free(filled.slots);
  free(matched.slots);
  slot_room(&c->numbers, &c->number_cap, 1, c->nschemes);
  slot_put(c->numbers, c->number_cap, (slot){term, 1, readable ? number + 1 : 1});
  return readable ? number : 0;
}

/* The two operations. */

/* There is room for all variables of the scheme. */
static void take(TcClosed *c, const TcClosedPlace *place, uint32_t variable, tr_term value) {
  place->values[variable] = value;
  c->taken[c->ntaken++] = variable;
}

/* The value with which a variable at a pattern is this term. OPEN if there are several. */
static __attribute__((noinline)) TcClosedAnswer solution(TcClosed *c, const application *a, const TcClosedPlace *place,
                                                         tr_term term, tr_term *value) {
  if (a->innermost) {
    if (!bound_within(node_of(c, term), a->count)) return TC_CLOSED_NO;
  } else {
    ROOM(c->named, c->named_cap, a->count);
    abstraction over = {c->named, a->count, UINT32_MAX, place->names};
    for (uint32_t i = 0; i < a->count; ++i) {
      tr_term atom = c->atoms[a->atoms + i];
      if (tr_term_kind(c->ctx, atom) == TR_FRESH) {
        uint32_t name = tr_term_index(c->ctx, atom);
        if (name >= place->opened || sees(place, a->variable, name)) return TC_CLOSED_OPEN;
        name += place->first;
        if (name < over.least) over.least = name;
        if (!(atom = numbered(c, c->name, name))) return TC_CLOSED_OPEN;
      }
      c->named[i] = atom;
    }
    bool failed = false;
    term = with_leaves(c, term, not_abstracted, abstracted, &over, &failed);
    if (!term) return failed ? TC_CLOSED_NO : TC_CLOSED_OPEN;
  }
  if (!names_seen(place, a->variable, term)) return TC_CLOSED_NO;
  /* n x, where x is the last of the new variables: n is a value as well, if it has no x in it */
  if (!place->one_arity && is_application(c, term)) {
    const TcNode *n = node_of(c, term), *last = node_of(c, item_of(c, n, n->length - 1));
    if (is_form(c, last, c->index) && !number_of(c, last)) return TC_CLOSED_OPEN;
  }
  for (uint32_t i = 0; i < a->count; ++i) term = made_of(c, c->lambda, term);
  *value = term;
  return term ? TC_CLOSED_YES : TC_CLOSED_OPEN;
}

/* Go through the scheme and the term together. NO at the first place where they differ, and otherwise YES or, if
 * something waits for the values of the others, OPEN. */
static TcClosedAnswer compare(TcClosed *c, scheme s, const TcClosedPlace *place, tr_term t) {
  const TcTerms *terms = c->terms;
  const part *p = c->parts.items + s.match, *end = p + s.nmatch;
  tr_term *top = c->stack;
  ROOM(c->kept, c->kept_cap, s.places);
  ROOM(c->taken, c->taken_cap, s.nmatch);
  for (;;) {
    const TcNode *n = terms->node + t;
    if (p->kind == HEADED) {
      if (n->kind != TC_EXPRESSION || n->length != p->count + 1) return TC_CLOSED_NO;
      const tr_term *item = terms->item + n->start;
      uint32_t behind = p->count;
      if (*item != p->what) return TC_CLOSED_NO;
      if (behind) {
        for (; behind > 2; --behind) *top++ = item[behind];
        if (behind == 2) *top++ = item[2];
        t = behind == 2 ? item[1] : item_of(c, n, 1); /* only an expression of two items can be a number */
        ++p;
        continue;
      }
    } else if (p->kind == VARIABLE) {
      tr_term known = place->values[p->what];
      if (known ? known != t : !bound_within(n, 0) || !names_seen(place, p->what, t)) return TC_CLOSED_NO;
      if (!known) take(c, place, p->what, t);
    } else switch (p->kind) {
    case SAME:
      if (t != p->what) return TC_CLOSED_NO;
      break;
    case OPENED:
      if (!is_form(c, n, c->name) || number_of(c, n) != (uint64_t)place->first + p->what) return TC_CLOSED_NO;
      break;
    case FIELDS:
      if (!has_fields(c, n, p->count)) return TC_CLOSED_NO;
      for (uint32_t i = p->count; i > 0; --i) *top++ = item_of(c, n, n->length - p->count + i - 1);
      break;
    case KEEP:
      c->kept[p->what] = t;
      ++p;
      continue;
    case AGAIN:
      if (t != c->kept[p->what]) return TC_CLOSED_NO;
      break;
    default: {
      const application *a = &c->applications[p->what];
      tr_term value = TR_NONE;
      TcClosedAnswer found = TC_CLOSED_OPEN;
      if (a->pattern && !place->values[a->variable]) found = solution(c, a, place, t, &value);
      if (found == TC_CLOSED_NO) return TC_CLOSED_NO;
      if (found == TC_CLOSED_YES) take(c, place, a->variable, value);
      else PUSH(c->waiting, c->nwaiting, c->waiting_cap, (later){p->what, t});
    }
    }
    if (++p == end) return c->nwaiting ? TC_CLOSED_OPEN : TC_CLOSED_YES;
    t = *--top;
  }
}

TcClosedAnswer tc_closed_match(TcClosed *c, uint32_t number, const TcClosedPlace *place, tr_term value) {
  know_marks(c);
  if (!number || !bound_known(node_of(c, value)) || !normal(c, value)) return TC_CLOSED_OPEN;
  c->nwaiting = c->ntaken = 0;
  TcClosedAnswer answer = compare(c, c->schemes[number], place, value);
  if (answer == TC_CLOSED_OPEN) answer = TC_CLOSED_YES;
  else c->nwaiting = 0;
  for (size_t i = 0; i < c->nwaiting && answer != TC_CLOSED_NO; ++i) {
    uint32_t missing;
    tr_term term;
    TcClosedAnswer filled = tc_closed_fill(c, c->applications[c->waiting[i].application].scheme, place, &term, &missing);
    if (filled != TC_CLOSED_YES) answer = TC_CLOSED_OPEN;
    else if (term != c->waiting[i].value) answer = TC_CLOSED_NO;
  }
  if (answer != TC_CLOSED_YES)
    while (c->ntaken) place->values[c->taken[--c->ntaken]] = TR_NONE;
  return answer;
}

bool tc_closed_read_values(TcClosed *c, const TcClosedPlace *place) {
  for (size_t i = 0; i < c->ntaken; ++i) {
    tr_term *value = &place->values[c->taken[i]];
    if (!(*value = tr_term_of(c->ctx, *value))) return false;
  }
  return true;
}

TcClosedAnswer tc_closed_fill(TcClosed *c, uint32_t number, const TcClosedPlace *place, tr_term *out,
                              uint32_t *missing) {
  scheme s = c->schemes[number];
  *out = TR_NONE;
  *missing = UINT32_MAX;
  if (!number) return TC_CLOSED_OPEN;
  ROOM(c->kept, c->kept_cap, s.places);
  tr_term *top = c->stack;
  for (const part *p = c->parts.items + s.fill, *end = p + s.nfill; p < end; ++p) {
    tr_term t = p->what;
    switch (p->kind) {
    case SAME: break;
    case OPENED:
      if (p->what >= place->opened) return TC_CLOSED_OPEN;
      if (!c->name) make_marks(c);
      t = numbered(c, c->name, (uint64_t)place->first + p->what);
      break;
    case MADE:
      top -= p->count;
      t = tc_expression(c->terms, top, p->count);
      break;
    case TUPLE:
      top -= p->count;
      t = tuple_of(c, top, p->count);
      break;
    case KEEP:
      c->kept[p->what] = top[-1];
      continue;
    case AGAIN: t = c->kept[p->what]; break;
    default:
      t = place->values[p->what];
      if (!t) {
        *missing = p->what;
        return TC_CLOSED_OPEN;
      }
      if (p->kind == UNDER) t = body_under(c, t, p->count);
      if (p->kind == COMPUTED) {
        top -= p->count;
        t = applied(c, t, top, p->count);
      }
    }
    if (!t) return TC_CLOSED_OPEN;
    *top++ = t;
  }
  *out = c->stack[0];
  return TC_CLOSED_YES;
}

TcClosedAnswer tc_closed_same(TcClosed *c, tr_term a, tr_term b) {
  if (a == b) return TC_CLOSED_YES;
  return normal(c, a) && normal(c, b) ? TC_CLOSED_NO : TC_CLOSED_OPEN;
}
