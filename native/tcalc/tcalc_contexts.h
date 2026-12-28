#ifndef CETTA_TCALC_CONTEXTS_H
#define CETTA_TCALC_CONTEXTS_H

#include "tcalc_calls.h"
#include "tcalc_numbers.h"

/* The contexts of a derivation as values. A premise stands in the context of
 * its conclusion, or in that one with a few assumptions more, so a derivation
 * has few different contexts for its many steps. Each list of assumptions is
 * made once: steps with the same list have the same value, and what follows
 * from an assumption of it is found once for all of them.
 *
 * A context is a set. A value is a list, so the same assumptions in another
 * order are another value: equal values are equal contexts, and different
 * values can be. As a set a context has the numbers of its assumptions. An
 * assumption is known by the list that has only this one, and its number is
 * the number of this list. A value and what it points to keep their places
 * until the table is freed. */
typedef struct { uint32_t name; const tc_assumption *binding; } tc_bound_name;

typedef struct tc_context tc_context;
struct tc_context {
  const tc_context *outer;      /* the list without its last assumption, NULL for the empty one */
  const tc_context *further;    /* an outer list from which the others are few steps away */
  const tc_context *last;       /* the list that has only its last assumption, NULL for the empty one */
  const tc_assumption *entries; /* the whole list */
  size_t count;
  TcNumberSet facts;            /* the numbers of its assumptions */
  TcNumberSet names;            /* the names in its terms */
  TcNumberSet judgments;        /* those that it assumes something of; a binding is nothing of this kind */
  TcNumberSet input_names;      /* the names in the input of its last assumption */
  const tc_bound_name *bound;   /* the names that it binds, increasing, with their first bindings */
  size_t nbound;
  bool distinct;                /* every binding binds a name, and no two of them the same one */
  uint32_t number;              /* from 1, greater than that of `outer` */
  bool closed;                  /* no term has an unknown or a loose index */
  bool sorts_of_terms;          /* each binding gives its name a sort of terms */
  TcNumberSet plain_facts;      /* nameless non-binding facts */
  uint32_t named_only;          /* canonical context number of bindings and named facts */
};

/* The table keeps its assumptions by the numbers of their terms. It must be
 * freed, or not be used any more, before the table of terms drops one of these. */
typedef struct tc_contexts tc_contexts;
tc_contexts *tc_contexts_new(tr_ctx *ctx);
/* The table for one more user. Each of them frees it, and it goes with the last one. */
tc_contexts *tc_contexts_shared(tc_contexts *table);
void tc_contexts_free(tc_contexts *table);

/* The sets of the table: numbers of assumptions, and names. */
TcNumbers *tc_contexts_numbers(const tc_contexts *table);

/* The list `outer` with these assumptions behind it. NULL is the empty list. */
const tc_context *tc_context_of(tc_contexts *table, const tc_context *outer, const tc_assumption *added, size_t count);

/* Whether a term of the context has this name. */
bool tc_context_mentions(const tc_contexts *table, const tc_context *context, uint32_t name);

/* The first binding of the name in the context, or NULL. */
const tc_assumption *tc_context_binding(const tc_context *context, uint32_t name);

/* The contexts of a derivation, in the order of its nodes. NULL if a node has
 * a number of assumptions but no list. The caller frees the array. */
const tc_context **tc_contexts_of(tc_contexts *table, const tc_call_evidence *nodes, size_t count);

/* A term or an assumption under the names of another question. `names` are the
 * names of the asking question that the asked one has, and the i-th of them is
 * the name i there (see tcalc_names.h). Zero stands for no renaming: the asked
 * question then has the names of the asking one. TR_NONE for a term with a
 * name that is none of these. */
tr_term tc_term_placed(tc_contexts *table, TcNumberSet names, tr_term term);

/* The derivation of a run in which each question has names of its own. A step
 * is found in it under the names of its question. By the number of a step:
 * its context as a value, and for each parent the names under which the step
 * cites it, or NULL if it cites all as they stand. */
typedef struct {
  tc_contexts *table;
  const tc_context **contexts;
  TcNumberSet **names;
  size_t count;
  /* Of an outermost question with unknowns: by answer, in the order of the report, what they are, as a tuple. */
  tr_term *asked;
  size_t nasked;
} TcDerivationScopes;
void tc_derivation_scopes_free(TcDerivationScopes *scopes);

/* The names under which a step cites a parent. */
static inline TcNumberSet tc_cited_names(const TcDerivationScopes *scopes, size_t node, size_t port) {
  return scopes && scopes->names && scopes->names[node] ? scopes->names[node][port] : 0;
}

#endif
