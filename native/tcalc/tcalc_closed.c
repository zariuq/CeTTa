/* tcalc_closed.c: the schemes of an inference and closed terms, see tcalc_closed.h.
 *
 * A scheme is translated once into two lists of parts. Those of a match stand in the order in which a walk
 * from the root meets them, those of a fill in the order in which the terms are made: arguments first.
 * A scheme that is large when it is written out can have few different parts. The lists of such a one have each
 * part once and say where it stands again. The same term has to stand there, whatever the variables are. */
#include "tcalc_closed.h"
#include "tcalc_memory.h"
#include "tcalc_solver_internal.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
  SAME,     /* this very term */
  OPENED,   /* a name that the inference has opened */
  VARIABLE, /* a variable alone */
  FORM,     /* an operation at `count` arguments */
  BINDER,   /* an abstraction */
  APPLIED,  /* in a match: a variable at arguments, see `application` */
  COMPUTED, /* in a fill: a variable at the last `count` terms made */
  UNDER,    /* in a fill: a variable at the `count` innermost bound variables */
  KEEP,     /* the term of the part that follows, in a fill the last one made, gets the place `what` */
  AGAIN     /* the term that has this place */
} part_kind;

typedef struct {
  uint32_t kind;
  uint32_t what; /* the term, or the number of the name, the variable, the operation or the application */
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

/* A term that is made again with other leaves: its next part, and where the new parts begin. */
typedef struct {
  tr_term term;
  uint32_t below, next, count;
  size_t made;
  bool changed;
} rewriting;

/* A part of a match that is left for the end: a variable at arguments, and the term in its place. */
typedef struct {
  uint32_t application;
  tr_term value;
} later;

struct TcClosed {
  tr_ctx *ctx;
  scheme *schemes; /* none has the number 0 */
  size_t nschemes, scheme_cap;
  part_list parts;
  application *applications;
  size_t napplications, application_cap;
  tr_term *atoms;
  size_t natoms, atom_cap;
  slot *numbers; /* of the schemes, by their terms */
  size_t number_cap;
  uint8_t *applies; /* by operation: 1 applies its first argument to the others, 2 does not, 0 is not known */
  size_t applies_cap;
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
  later *waiting;
  size_t nwaiting, waiting_cap;
  uint32_t *taken; /* the variables that have got their value in this match */
  size_t ntaken, taken_cap;
  tr_term *kept; /* by place, in this match or fill */
  size_t kept_cap;
};

/* A scheme with more parts than this is no written one: its equal parts are looked for. */
#ifndef TC_CLOSED_MOST_PARTS
#define TC_CLOSED_MOST_PARTS (1 << 16)
#endif
enum { MOST_PARTS = TC_CLOSED_MOST_PARTS, LOOSE_UNKNOWN = 65535 };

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
  free(c->applies);
  free(c->normal);
  free(c->memo);
  free(c->stack);
  free(c->made);
  free(c->steps);
  free(c->named);
  free(c->waiting);
  free(c->taken);
  free(c->kept);
  free(c);
}

void tc_closed_clear(TcClosed *c) {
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

/* Terms. */

static bool is_application(TcClosed *c, tr_term term) {
  if (tr_term_kind(c->ctx, term) != TR_APP) return false;
  uint32_t operation = tr_term_symbol(c->ctx, term);
  note_room(&c->applies, &c->applies_cap, (size_t)operation + 1);
  if (!c->applies[operation]) c->applies[operation] = strcmp(tr_symbol_name(c->ctx, operation), "@apply") ? 2 : 1;
  return c->applies[operation] == 1;
}

/* The table keeps the number of binders that a term needs around it only up to a bound. If the number of a term is
 * known, those of its parts are known as well. */
static bool bound_known(const tr_ctx *ctx, tr_term term) { return tr_term_loose(ctx, term) < LOOSE_UNKNOWN; }

/* Whether no index of the term belongs to a binder further out than so many. */
static bool bound_within(const tr_ctx *ctx, tr_term term, uint32_t binders) {
  return bound_known(ctx, term) && tr_term_loose(ctx, term) <= binders;
}

/* Whether nothing in the term can be computed: no abstraction is applied, and no application is applied again. Each
 * term gets its note once, whichever term it was looked at for. */
static bool normal(TcClosed *c, tr_term root) {
  tr_ctx *ctx = c->ctx;
  if (tr_term_is_rigid(ctx, root)) return true;
  note_room(&c->normal, &c->normal_cap, tr_ctx_terms(ctx) + 1);
  size_t count = 0;
  if (!c->normal[root]) PUSH(c->made, count, c->made_cap, root);
  while (count) {
    size_t before = count;
    tr_term t = c->made[count - 1];
    uint32_t arity = tr_term_arity(ctx, t);
    uint8_t note = 1;
    if (is_application(c, t)) {
      tr_term head = arity < 2 ? TR_NONE : tr_term_arg(ctx, t, 0);
      if (!head || tr_term_kind(ctx, head) == TR_LAM || is_application(c, head)) note = 2;
    }
    for (uint32_t i = 0; note == 1 && i < arity; ++i) {
      tr_term argument = tr_term_arg(ctx, t, i);
      if (tr_term_is_rigid(ctx, argument)) continue;
      if (c->normal[argument] == 2) note = 2;
      else if (!c->normal[argument]) PUSH(c->made, count, c->made_cap, argument);
    }
    if (note == 1 && count > before) continue;
    c->normal[t] = note;
    count = before - 1;
  }
  return c->normal[root] == 1;
}

/* What stands in the place of a term, or TR_NONE if its parts have to be looked at. `failed` if nothing can. */
typedef tr_term (*new_leaf)(TcClosed *c, const void *data, tr_term term, uint32_t below, bool *failed);

/* The term made again from these parts. What is applied in it may have become an abstraction. */
static tr_term made_again(TcClosed *c, tr_term term, const tr_term *parts) {
  tr_ctx *ctx = c->ctx;
  if (tr_term_kind(ctx, term) == TR_LAM) return tr_lam(ctx, parts[0]);
  if (is_application(c, term) && parts[0] != tr_term_arg(ctx, term, 0))
    return tr_beta_reduce(ctx, parts[0], parts + 1, tr_term_arity(ctx, term) - 1);
  return tr_app(ctx, tr_term_symbol(ctx, term), parts);
}

/* The term with other leaves. It looks at each part once for each number of binders around it, and has a stack of
 * its own: neither shared nor deep terms are a danger. TR_NONE if a leaf has failed, or without memory. */
static tr_term with_leaves(TcClosed *c, tr_term root, new_leaf leaf, const void *data, bool *failed) {
  tr_ctx *ctx = c->ctx;
  tr_term out = leaf(c, data, root, 0, failed);
  if (out || *failed) return out;
  size_t nsteps = 0, nmade = 0;
  memo_begin(c);
  PUSH(c->steps, nsteps, c->step_cap, (rewriting){.term = root, .count = tr_term_arity(ctx, root)});
  for (;;) {
    rewriting *s = &c->steps[nsteps - 1];
    if (s->next < s->count) {
      tr_term argument = tr_term_arg(ctx, s->term, s->next);
      uint32_t below = s->below + (tr_term_kind(ctx, s->term) == TR_LAM);
      out = memo_get(c, argument, below);
      if (!out) {
        out = leaf(c, data, argument, below, failed);
        if (*failed) return TR_NONE;
        if (out && out != argument) memo_put(c, argument, below, out);
      }
      if (!out) {
        PUSH(c->steps, nsteps, c->step_cap,
             (rewriting){.term = argument, .below = below, .count = tr_term_arity(ctx, argument), .made = nmade});
        continue;
      }
    } else {
      out = s->changed ? made_again(c, s->term, c->made + s->made) : s->term;
      if (!out || nsteps == 1) return out;
      memo_put(c, s->term, s->below, out);
      nmade = s->made;
      s = &c->steps[--nsteps - 1];
    }
    s->changed |= out != tr_term_arg(ctx, s->term, s->next);
    ++s->next;
    PUSH(c->made, nmade, c->made_cap, out);
  }
}

/* Terms in the places of the innermost variables of an open term, that of the outermost one first. */
typedef struct {
  const tr_term *terms;
  uint32_t count;
} replacement;

static tr_term replaced(TcClosed *c, const void *data, tr_term term, uint32_t below, bool *failed) {
  const replacement *r = data;
  (void)failed;
  if (bound_within(c->ctx, term, below)) return term;
  if (tr_term_kind(c->ctx, term) != TR_BVAR) return TR_NONE;
  uint64_t index = tr_bvar_index(c->ctx, term);
  if (index < below) return term;
  index -= below;
  if (index >= r->count) return tr_bvar(c->ctx, index - r->count + below);
  return tr_shift_bvar(c->ctx, r->terms[r->count - 1 - index], (int32_t)below, 0);
}

/* A value at arguments, which can contain variables bound around the place. TR_NONE if there is still something
 * to compute in the end. */
static tr_term applied(TcClosed *c, tr_term value, const tr_term *arguments, uint32_t count) {
  tr_ctx *ctx = c->ctx;
  bool failed = false;
  replacement r = {arguments, 0};
  for (; r.count < count && tr_term_kind(ctx, value) == TR_LAM; ++r.count) value = tr_term_arg(ctx, value, 0);
  if (r.count) value = with_leaves(c, value, replaced, &r, &failed);
  if (value && r.count < count) value = tr_beta_reduce(ctx, value, arguments + r.count, count - r.count);
  return value && normal(c, value) ? value : TR_NONE;
}

/* The same at the innermost variables bound around the place. */
static tr_term body_under(TcClosed *c, tr_term value, uint32_t count) {
  tr_ctx *ctx = c->ctx;
  tr_term body = value;
  uint32_t i = 0;
  for (; i < count && tr_term_kind(ctx, body) == TR_LAM; ++i) body = tr_term_arg(ctx, body, 0);
  if (i == count) return body;
  ROOM(c->named, c->named_cap, count);
  for (i = 0; i < count; ++i) c->named[i] = tr_bvar(ctx, count - 1 - i);
  return applied(c, value, c->named, count);
}

/* New variables in the places of bound variables and of names. */
typedef struct {
  const tr_term *atoms;
  uint32_t count, least; /* the least of the names, UINT32_MAX without one */
} abstraction;

static tr_term abstracted(TcClosed *c, const void *data, tr_term term, uint32_t below, bool *failed) {
  const abstraction *a = data;
  tr_ctx *ctx = c->ctx;
  if (bound_within(ctx, term, below) && tr_term_names(ctx, term) <= a->least) return term;
  tr_kind kind = tr_term_kind(ctx, term);
  if (kind != TR_BVAR && kind != TR_NAME) return TR_NONE;
  uint64_t index = kind == TR_BVAR ? tr_bvar_index(ctx, term) : 0;
  if (kind == TR_BVAR && index < below) return term;
  for (uint32_t i = 0; i < a->count; ++i) {
    tr_term atom = a->atoms[i];
    if (tr_term_kind(ctx, atom) == kind && (kind == TR_NAME ? atom == term : tr_bvar_index(ctx, atom) == index - below))
      return tr_bvar(ctx, (uint64_t)below + a->count - 1 - i);
  }
  if (kind == TR_NAME) return term;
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

static bool names_seen(const TcClosed *c, const TcClosedPlace *place, uint32_t variable, tr_term value) {
  if (!place->opened || tr_term_names(c->ctx, value) <= place->first) return true;
  looking l = {place, variable};
  return tr_term_visit_names(c->ctx, value, place->first, name_seen, &l);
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

/* An operation or an abstraction. The operations with a meaning of their own are left to a solver. */
static bool form_part(const tr_ctx *ctx, tr_term t, part *p) {
  tr_kind kind = tr_term_kind(ctx, t);
  if (kind == TR_LAM) *p = (part){BINDER, 0, 1};
  else if (kind == TR_APP && *tr_symbol_name(ctx, tr_term_symbol(ctx, t)) != '@')
    *p = (part){FORM, tr_term_symbol(ctx, t), tr_term_arity(ctx, t)};
  else return false;
  return true;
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

/* Each list has every part as often as it stands in the scheme, up to MOST_PARTS, or with `kept` once. */

static bool match_parts(TcClosed *c, tr_term root, uint32_t number, part_list *out, places *kept) {
  tr_ctx *ctx = c->ctx;
  tr_term *todo = NULL;
  size_t count = 0, cap = 0;
  bool readable = true;
  PUSH(todo, count, cap, root);
  while (count && readable) {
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
    } else if (form_part(ctx, t, &p)) {
      for (uint32_t i = p.count; i-- > 0;) PUSH(todo, count, cap, tr_term_arg(ctx, t, i));
    } else readable = false;
    if (readable) PUSH(out->items, out->count, out->cap, p);
    readable = readable && (kept || out->count <= MOST_PARTS);
  }
  free(todo);
  return readable;
}

static bool fill_parts(TcClosed *c, tr_term root, part_list *out, places *kept) {
  tr_ctx *ctx = c->ctx;
  typedef struct { tr_term term; bool complete; } visit;
  visit *todo = NULL;
  size_t count = 0, cap = 0;
  bool readable = true;
  PUSH(todo, count, cap, (visit){root, false});
  while (count && readable) {
    visit v = todo[--count];
    tr_term t = v.term;
    uint32_t first = 0;
    part p;
    bool leaf = leaf_part(ctx, t, &p);
    if (!leaf && !v.complete && stands_again(kept, t, out)) continue;
    if (leaf) v.complete = true;
    else if (is_application(c, t)) {
      readable = applies_variable(ctx, t);
      if (!readable) break;
      bool innermost = at_innermost(ctx, t);
      p = (part){innermost ? UNDER : COMPUTED, tr_term_index(ctx, tr_term_arg(ctx, t, 0)), tr_term_arity(ctx, t) - 1};
      v.complete |= innermost;
      first = 1;
    } else readable = form_part(ctx, t, &p);
    if (!readable) break;
    if (v.complete) {
      PUSH(out->items, out->count, out->cap, p);
      if (kept && !leaf) keep(kept, t, out);
      readable = kept || out->count <= MOST_PARTS;
      continue;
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
  part_list match = {0}, fill = {0};
  places filled = {0}, matched = {0};
  bool readable = fill_parts(c, term, &fill, NULL) && match_parts(c, term, number, &match, NULL);
  if (!readable && (fill.count > MOST_PARTS || match.count > MOST_PARTS)) {
    fill.count = match.count = 0;
    readable = fill_parts(c, term, &fill, &filled) && match_parts(c, term, number, &match, &matched);
  }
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

static void take(TcClosed *c, const TcClosedPlace *place, uint32_t variable, tr_term value) {
  place->values[variable] = value;
  PUSH(c->taken, c->ntaken, c->taken_cap, variable);
}

/* The value with which a variable at a pattern is this term. OPEN if there are several. */
static TcClosedAnswer solution(TcClosed *c, const application *a, const TcClosedPlace *place, tr_term term,
                               tr_term *value) {
  tr_ctx *ctx = c->ctx;
  if (a->innermost) {
    if (!bound_within(ctx, term, a->count)) return TC_CLOSED_NO;
  } else {
    ROOM(c->named, c->named_cap, a->count);
    abstraction over = {c->named, a->count, UINT32_MAX};
    for (uint32_t i = 0; i < a->count; ++i) {
      tr_term atom = c->atoms[a->atoms + i];
      if (tr_term_kind(ctx, atom) == TR_FRESH) {
        uint32_t name = tr_term_index(ctx, atom);
        if (name >= place->opened || sees(place, a->variable, name)) return TC_CLOSED_OPEN;
        name += place->first;
        if (name < over.least) over.least = name;
        atom = tr_name(ctx, name);
      }
      c->named[i] = atom;
    }
    bool failed = false;
    term = with_leaves(c, term, abstracted, &over, &failed);
    if (!term) return failed ? TC_CLOSED_NO : TC_CLOSED_OPEN;
  }
  if (!names_seen(c, place, a->variable, term)) return TC_CLOSED_NO;
  /* n x, where x is the last of the new variables: n is a value as well, if it has no x in it */
  uint32_t arity = tr_term_arity(ctx, term);
  if (!place->one_arity && is_application(c, term)) {
    tr_term last = tr_term_arg(ctx, term, arity - 1);
    if (tr_term_kind(ctx, last) == TR_BVAR && !tr_bvar_index(ctx, last)) return TC_CLOSED_OPEN;
  }
  for (uint32_t i = 0; i < a->count; ++i) term = tr_lam(ctx, term);
  *value = term;
  return term ? TC_CLOSED_YES : TC_CLOSED_OPEN;
}

/* Go through the scheme and the term together. NO at the first place where they differ, and otherwise YES or, if
 * something waits for the values of the others, OPEN. */
static TcClosedAnswer compare(TcClosed *c, scheme s, const TcClosedPlace *place, tr_term root) {
  tr_ctx *ctx = c->ctx;
  size_t count = 0;
  ROOM(c->kept, c->kept_cap, s.places);
  PUSH(c->stack, count, c->stack_cap, root);
  for (size_t i = s.match; i < s.match + s.nmatch; ++i) {
    part p = c->parts.items[i];
    tr_term t = c->stack[--count];
    switch (p.kind) {
    case SAME:
      if (t != p.what) return TC_CLOSED_NO;
      break;
    case OPENED:
      if (tr_term_kind(ctx, t) != TR_NAME || tr_term_index(ctx, t) != place->first + p.what) return TC_CLOSED_NO;
      break;
    case VARIABLE: {
      tr_term known = place->values[p.what];
      if (known ? known != t : tr_term_loose(ctx, t) || !names_seen(c, place, p.what, t)) return TC_CLOSED_NO;
      if (!known) take(c, place, p.what, t);
      break;
    }
    case FORM:
      if (tr_term_kind(ctx, t) != TR_APP || tr_term_symbol(ctx, t) != p.what) return TC_CLOSED_NO;
      ROOM(c->stack, c->stack_cap, count + p.count);
      for (uint32_t j = p.count; j-- > 0;) c->stack[count++] = tr_term_arg(ctx, t, j);
      break;
    case BINDER:
      if (tr_term_kind(ctx, t) != TR_LAM) return TC_CLOSED_NO;
      c->stack[count++] = tr_term_arg(ctx, t, 0);
      break;
    case KEEP:
      c->kept[p.what] = t;
      ++count;
      break;
    case AGAIN:
      if (t != c->kept[p.what]) return TC_CLOSED_NO;
      break;
    default: {
      application a = c->applications[p.what];
      tr_term value = TR_NONE;
      TcClosedAnswer found = TC_CLOSED_OPEN;
      if (a.pattern && !place->values[a.variable]) found = solution(c, &a, place, t, &value);
      if (found == TC_CLOSED_NO) return TC_CLOSED_NO;
      if (found == TC_CLOSED_YES) take(c, place, a.variable, value);
      else PUSH(c->waiting, c->nwaiting, c->waiting_cap, (later){p.what, t});
    }
    }
  }
  return c->nwaiting ? TC_CLOSED_OPEN : TC_CLOSED_YES;
}

TcClosedAnswer tc_closed_match(TcClosed *c, uint32_t number, const TcClosedPlace *place, tr_term value) {
  if (!number || !bound_known(c->ctx, value) || !normal(c, value)) return TC_CLOSED_OPEN;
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

TcClosedAnswer tc_closed_fill(TcClosed *c, uint32_t number, const TcClosedPlace *place, tr_term *out,
                              uint32_t *missing) {
  tr_ctx *ctx = c->ctx;
  scheme s = c->schemes[number];
  size_t count = 0;
  *out = TR_NONE;
  *missing = UINT32_MAX;
  if (!number) return TC_CLOSED_OPEN;
  ROOM(c->kept, c->kept_cap, s.places);
  for (size_t i = s.fill; i < s.fill + s.nfill; ++i) {
    part p = c->parts.items[i];
    tr_term t = TR_NONE;
    if (p.kind == KEEP) {
      c->kept[p.what] = c->stack[count - 1];
      continue;
    }
    if (p.kind == VARIABLE || p.kind == UNDER || p.kind == COMPUTED) {
      t = place->values[p.what];
      if (!t) {
        *missing = p.what;
        return TC_CLOSED_OPEN;
      }
    }
    if (p.kind == FORM || p.kind == BINDER || p.kind == COMPUTED) count -= p.count;
    switch (p.kind) {
    case SAME: t = p.what; break;
    case OPENED: t = p.what < place->opened ? tr_name(ctx, place->first + p.what) : TR_NONE; break;
    case FORM: t = tr_app(ctx, p.what, c->stack + count); break;
    case BINDER: t = tr_lam(ctx, c->stack[count]); break;
    case UNDER: t = body_under(c, t, p.count); break;
    case COMPUTED: t = applied(c, t, c->stack + count, p.count); break;
    case AGAIN: t = c->kept[p.what]; break;
    default: break;
    }
    if (!t) return TC_CLOSED_OPEN;
    PUSH(c->stack, count, c->stack_cap, t);
  }
  *out = c->stack[0];
  return TC_CLOSED_YES;
}

TcClosedAnswer tc_closed_same(TcClosed *c, tr_term a, tr_term b) {
  if (a == b) return TC_CLOSED_YES;
  return normal(c, a) && normal(c, b) ? TC_CLOSED_NO : TC_CLOSED_OPEN;
}
