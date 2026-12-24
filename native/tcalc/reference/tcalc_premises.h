/* LogicalFramework's premise kinds as one shared vocabulary of the calculus (TCalcSpec/Sets.lean).
 *
 * A set is the term (set M1 ... Mn); (set a b), (set b a) and (set a b a) are one set. A computed
 * set is canonical: its members strictly increasing in the order of terms tc_term_cmp, so that two
 * sets are equal exactly when their terms are (canon_ext). The operations compute the canonical
 * set LogicalFramework's relations describe: union-of (unionOf_iff), remove-of (removeOf_iff),
 * singleton-of (singletonOf_iff). */
#ifndef TCALC_PREMISES_H
#define TCALC_PREMISES_H

#include "tcalc_calls.h"
#include "../tcalc_solver.h"

/* The order of terms (TCalcSpec.Sets.termCmp): by kind (application, number, string, name,
 * variable, local, fresh name, index, binder), then symbols and strings by their bytes, numbers
 * and indices by value, a binder by its body, an application by its head and then its arguments
 * in order, a shorter list of arguments first when one is a prefix of the other. -1, 0 or 1. */
int tc_term_cmp(const tr_ctx *ctx, tr_term a, tr_term b);

/* The canonical set of a set term's members (setOf); TR_NONE for a term that is no set. */
tr_term tc_set_of(tr_ctx *ctx, tr_term set);
/* The canonical union of two set terms (unionOf); TR_NONE if either is no set. */
tr_term tc_union_of(tr_ctx *ctx, tr_term g, tr_term d);
/* The canonical set of the members of g other than x (removeOf); TR_NONE if g is no set. */
tr_term tc_remove_of(tr_ctx *ctx, tr_term x, tr_term g);
/* The canonical singleton (set x). */
tr_term tc_singleton_of(tr_ctx *ctx, tr_term x);
/* x is a member of the set term g: 1 yes, 0 no, -1 g is no set. */
int tc_member_of(const tr_ctx *ctx, tr_term x, tr_term g);

/* The direct members of a carrier, in order, as the tuple (arguments M1 ... Mn)
 * (TCalcSpec.Sets.members): a set's in canonical order without repeats (members_set); a variadic
 * term's arguments as written; a spine's elements in order. Repeats stay in the last two. TR_NONE
 * for a term of another shape, or a spine that does not end in its nil. */
tr_term tc_members(tr_ctx *ctx, const tc_carrier *carrier, tr_term t);

/* Replacing closed terms, abstracting, opening (TCalcSpec/Substitution.lean). A substitution is
 * (subst (pair K1 V1) ... (pair Kk Vk)) with closed keys and values; TR_NONE where a term is not of
 * its kind or not closed. */
/* B with each subterm that is a key replaced, top-down, by the value of the first pair with that
 * key (substOf). */
tr_term tc_subst_of(tr_ctx *ctx, tr_term s, tr_term b);
/* The canonical set of the members of h with the substitution done in each (imageOf, imageOf_iff). */
tr_term tc_image_of(tr_ctx *ctx, tr_term s, tr_term h);
/* The binder (lam A) whose body A is the closed b with the closed x abstracted (abstractBinder). */
tr_term tc_abstract_of(tr_ctx *ctx, tr_term x, tr_term b);
/* The closed binder l = (lam B) opened with the closed v (openBinder; openBinder_abstractBinder:
 * opening what abstracting x made with x gives the term back). */
tr_term tc_open_of(tr_ctx *ctx, tr_term l, tr_term v);
/* x does not occur in b as a subterm (absentOk; abstractAt_absent: abstracting what is absent
 * changes nothing). */
bool tc_absent(const tr_ctx *ctx, tr_term x, tr_term b);
/* "atom-kind" asks tr_atom_kind (tcalc_solver.h; TCalcSpec Core.atomKindOk), the one predicate the
 * step's kind check TR_G_KIND asks too. */

/* Providers for tc_run_calls' TC_CALL_COMPUTE goals. A computation gives its result as the tuple
 * (arguments VALUE): "set-of" ((arguments G) -> canonical G), "union-of" ((arguments G D) -> U),
 * "remove-of" ((arguments X G) -> R), "singleton-of" ((arguments X) -> S), "is-subst"
 * ((arguments S B) -> B'), "image-of" ((arguments S H) -> H'), "is-abstract" ((arguments X B) ->
 * (lam A)), "is-open" ((arguments L V) -> B). A check gives the empty tuple (arguments) when it
 * holds and is refused when it does not: "member-of" ((arguments X G)), "absent" ((arguments X B)),
 * "atom-kind" ((arguments X K)). A provider refuses input not of its kind (TR_REFUSED) and gives its
 * input as its computation's witness. */
extern const tc_call_provider tc_set_providers[];
extern const size_t tc_set_nproviders;

#endif
