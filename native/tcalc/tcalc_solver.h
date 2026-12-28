/* tcalc_solver.h: the Transform Calculus step (RuleSyntax.step), first-order and Miller-pattern.
 *
 * Instantiates the formal calculus of transform-calculus.tex (Sections 2-4, 6-9)
 * and the Lean development ConstraintMultisetRewriting (with Lean's
 * RuleSyntax.step as the normative semantics) at a concrete first-order +
 * Miller higher-order pattern frame action:
 *
 *   terms   = hash-consed APP, CODE (int64), STRING, generative NAME, frame VAR,
 *             firing/schema LOCAL, minted FRESH, and de Bruijn binders (BVAR / LAM)
 *             with capture-avoiding substitution and Miller pattern unification
 *   state   = frame (declared variables, minted names, disequations, born ledger),
 *             settled bindings, space-located present occurrences, revision counter,
 *             accumulated grade, and optional equational-theory normalizer
 *   firing  = extension (locals, fresh names), selection (takes, reads, makes with
 *             optional stored-schema locals and target spaces), tells, told apart
 *             disequations, universal-over-all-solutions guards/queries/aggregates/
 *             maximality, AfterTells/BeforeTells ask cut, per-space rights/tickets,
 *             and optional explicit fuel budget. (Note: arbitrary host-callback
 *             checks can inspect raw syntax and are explicitly an escape hatch
 *             outside the pure solution-observing query contract.)
 *   verdict = ADMITTED | REFUSED (with exact reason) | NO_VERDICT | BUDGET_EXHAUSTED
 *
 * Execution backends (same real term/frame/disequation/occurrence store — no flat
 * restriction): TR_BACKEND_C (C11), TR_BACKEND_X86 (idiomatic x86-64 assembly),
 * or TR_BACKEND_CHECKED (lockstep C11 + x86-64 differential verification).
 */
#ifndef TCALC_SOLVER_H
#define TCALC_SOLVER_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* ---------------------------------------------------------------------------------------------
 * Terms: hash-consed (equal terms have equal ids).
 *
 *   APP     declared symbol of fixed arity applied to that many terms (constants: arity 0)
 *   CODE    structural 64-bit integer value (disjoint from generative NAME)
 *   NAME    generative name, meaningful only once minted by a frame extension
 *   VAR     metavariable of the frame
 *   LOCAL   in a firing: i-th fresh local; in a stored schema: i-th private variable opened
 *           at a fresh scope per port (captured frame VARs stay shared)
 *   FRESH   in a firing: j-th generative name minted by this firing
 *   STRING  hash-consed byte string
 *   BVAR    de Bruijn bound variable (0 = innermost enclosing LAM)
 *   LAM     de Bruijn binder abstraction (1 child: body)
 * ------------------------------------------------------------------------------------------- */

typedef uint32_t tr_term;
#define TR_NONE ((tr_term)0) /* never a term */

typedef enum {
  TR_APP = 0,
  TR_CODE = 1,
  TR_NAME = 2,
  TR_VAR = 3,
  TR_LOCAL = 4,
  TR_FRESH = 5,
  TR_STRING = 6,
  TR_BVAR = 7,
  TR_LAM = 8,
  /* a number outside 64 bits: its canonical decimal text (TCalcSpec: a `.code` of any size) */
  TR_BIGNAT = 9
} tr_kind;

typedef struct tr_ctx tr_ctx;

tr_ctx *tr_ctx_new(void);
void tr_ctx_free(tr_ctx *ctx);

/* A solver on the terms of a table that the caller keeps (tcalc_core.h), and frees after the solver.
 * Borrowing requires a standalone table with external items. An overlay or
 * packed table returns NULL. What it makes is made in the table. After a collection of the table it still knows the terms kept. A
 * state that is open then needs all terms that tr_state_visit_terms names, and no firing may be open.
 * By fields it reads a term as a rewrite rule does: an expression is the tuple of all its items, its
 * head among them, and a symbol is an atom like a string. The unknowns of the table are the locals of
 * a firing, and its locals are the variables of a frame.
 * By heads it reads a term as a judgment does: the symbol at the head of an expression is its
 * operator, and an unknown or a local of the table is a local. */
struct TcTerms;
tr_ctx *tr_ctx_on_fields(struct TcTerms *terms);
tr_ctx *tr_ctx_on_heads(struct TcTerms *terms);
struct TcTerms *tr_ctx_table(const tr_ctx *ctx);
/* The solver's term for a term of that table: the same one, unless it is written in another way, such
 * as "(f)" for f by heads. TR_NONE for one with a part that is no term of the solver, such as a
 * private name by heads. */
tr_term tr_term_of(tr_ctx *ctx, tr_term term);
/* The same for an operand a proof addresses, where "(f)" is the tuple of f. */
tr_term tr_operand_of(tr_ctx *ctx, tr_term term);
/* A term of the solver as the rest of the calculus writes it: tr_term_of reads it back as the same
 * term. TR_NONE for a term with a variable of a frame. */
tr_term tr_term_written(tr_ctx *ctx, tr_term term);
/* The same for a closed term (tr_term_closed_scope), TR_NONE for any other. */
tr_term tr_value_written(tr_ctx *ctx, tr_term term);
/* The same for a pattern, whose variables stand for themselves. */
tr_term tr_pattern_written(tr_ctx *ctx, tr_term term);
/* The same for an operand a proof addresses, which tr_operand_of reads back. */
tr_term tr_operand_written(tr_ctx *ctx, tr_term term);
/* The greatest number a term has: terms are numbered from 1, not all of them read or made here. */
size_t tr_ctx_terms(const tr_ctx *ctx);

uint32_t tr_symbol(tr_ctx *ctx, const char *name, uint32_t arity);
const char *tr_symbol_name(const tr_ctx *ctx, uint32_t symbol);

tr_term tr_app(tr_ctx *ctx, uint32_t symbol, const tr_term *args);
tr_term tr_const(tr_ctx *ctx, const char *name);
tr_term tr_code(tr_ctx *ctx, int64_t value);
/* A number of any size from its decimal text, an optional '-' and then digits: a TR_CODE when it
 * fits in 64 bits, else a TR_BIGNAT of its canonical text (no leading zero). TR_NONE for text that
 * is no number. */
tr_term tr_number(tr_ctx *ctx, const char *text, size_t len);
/* Counts and integers read from text: tcalc_counts.h. */
#include "reference/tcalc_counts.h"
tr_term tr_string(tr_ctx *ctx, const char *bytes, size_t len);
tr_term tr_name(tr_ctx *ctx, uint32_t index);
tr_term tr_var(tr_ctx *ctx, uint32_t index);
tr_term tr_local(tr_ctx *ctx, uint32_t index);
tr_term tr_fresh(tr_ctx *ctx, uint32_t index);
/* External BVAR indices span 0..INT64_MAX; larger inputs return TR_NONE.
 * Internally produced indices use the full unsigned node field. */
tr_term tr_bvar(tr_ctx *ctx, uint64_t index);
tr_term tr_lam(tr_ctx *ctx, tr_term body);
/* Higher-order beta application: (@apply fn args...) reduces when fn is LAM. */
tr_term tr_apply(tr_ctx *ctx, tr_term fn, const tr_term *args, uint32_t nargs);
/* The text marker around an unknown. Written below a binder, an unknown stands for a term from
 * outside the binder and its value is lifted; behind the marker the value is copied as it stands,
 * and an index in it is bound by whatever binder now encloses it. */
tr_term tr_text(tr_ctx *ctx, tr_term unknown);
tr_term tr_shift_bvar(tr_ctx *ctx, tr_term t, int32_t delta, uint32_t cutoff);
tr_term tr_subst_bvar(tr_ctx *ctx, tr_term t, uint32_t idx, tr_term replacement);
/* The same in at most `*steps` steps of the walk, TR_NONE where they do not suffice. */
tr_term tr_subst_bvar_within(tr_ctx *ctx, tr_term t, uint32_t idx, tr_term replacement, uint64_t *steps);
tr_term tr_beta_reduce(tr_ctx *ctx, tr_term fn, const tr_term *args, uint32_t nargs);

tr_kind tr_term_kind(const tr_ctx *ctx, tr_term t);
uint32_t tr_term_symbol(const tr_ctx *ctx, tr_term t);    /* APP */
uint32_t tr_term_arity(const tr_ctx *ctx, tr_term t);     /* APP, LAM (1) */
tr_term tr_term_arg(const tr_ctx *ctx, tr_term t, uint32_t i);
int64_t tr_term_code(const tr_ctx *ctx, tr_term t);       /* CODE */
const char *tr_term_string(const tr_ctx *ctx, tr_term t, size_t *len); /* STRING */
const char *tr_term_bignum(const tr_ctx *ctx, tr_term t, size_t *len); /* BIGNAT: its decimal text */
uint32_t tr_term_index(const tr_ctx *ctx, tr_term t);     /* NAME, VAR, LOCAL, FRESH */
uint64_t tr_bvar_index(const tr_ctx *ctx, tr_term t);     /* BVAR */
/* A closed term has no unsolved variables, fresh slots or loose indices.
 * On success, give the name frontier required to use it in another frame. */
bool tr_term_closed_scope(const tr_ctx *ctx, tr_term t, uint32_t *names);
/* How many binders around a term its indices reach: 0 for a term with no loose index, 1 for a binder
 * body whose only loose index is its binder's. UINT32_MAX means out of reach of any term table. */
uint32_t tr_term_loose(const tr_ctx *ctx, tr_term t);
/* One more than the greatest name in the term, 0 without a name: a state that has made as many names
 * knows them all. */
uint32_t tr_term_names(const tr_ctx *ctx, tr_term t);
/* Whether a variable of a frame occurs in the term, and whether a text marker does. */
bool tr_term_has_var(const tr_ctx *ctx, tr_term t);
bool tr_term_has_text(const tr_ctx *ctx, tr_term t);
/* Whether values that differ by eta alone match the first `matched` terms the same and fill the others
 * to the same terms: each unknown has one number of arguments in all that is to be matched, and no fewer
 * in a term that is filled. False as well where the walk reaches its bound. */
bool tr_terms_one_arity(tr_ctx *ctx, const tr_term *terms, size_t matched, size_t count);
/* Visit the generative names at or above `first` in an arena term. Each
 * reachable term is visited once, including under binders. */
bool tr_term_visit_names(const tr_ctx *ctx, tr_term term, uint32_t first,
                         bool (*visit)(uint32_t name, void *data), void *data);

/* The operator of a tuple, an expression that no symbol heads. No page can have a symbol of this name.
 * A tuple of a symbol a and b is written "((a) b)"; "(@tuple a b)" says the same. */
#define TR_TUPLE "@tuple"
/* Whether the calculus itself says what an operation of this name is, as with "@apply" and "@text":
 * a solution can change such a term, or it reads a text. A tuple is a form like any other. */
static inline bool tr_own_operation(const char *name) { return *name == '@' && strcmp(name, TR_TUPLE); }
/* The same of a name with this length. No zero ends it in the table of terms. */
static inline bool tr_own_name(const char *name, size_t length) {
  return length && *name == '@' && (length != sizeof TR_TUPLE - 1 || memcmp(name, TR_TUPLE, length));
}

/* Tokens and atoms of a kind (TCalcSpec/Tokens.lean and Core.lean), shared by the readers, the
 * premise (atom-kind X K) and the step's check TR_G_KIND.
 * - tr_number_token: decimal digits, after a minus sign or not: the token of a number of any size.
 * - tr_symbol_token: one symbol, written as a token that reads back as that symbol (symbolTok, which
 *   excludes "," as well: the specification's own notation marks a tuple with it): not empty, with no
 *   space, parenthesis or ';' in it and no '"' first, so "()" and a name no token writes are excluded;
 *   not "@...", the engine's markers; not a numeral or an index ^k with k below 2^61, which read back
 *   as a number and an index; not "$...", which reads back as an unknown.
 * - tr_atom_kind: x is an atom of the kind k (atomKindOk): symbol (a term of no arguments whose name
 *   is tr_symbol_token), number, string, or name (a name the state made). */
bool tr_number_token(const char *tok);
bool tr_symbol_token(const char *name);
bool tr_atom_kind(const tr_ctx *ctx, tr_term x, tr_term k);

/* ---------------------------------------------------------------------------------------------
 * Named spaces, permissions, backends, and equational theories.
 * ------------------------------------------------------------------------------------------- */

#define TR_SPACE_DEFAULT 0u
#define TR_SPACE_ANY UINT32_MAX

typedef struct {
  bool receive;     /* take from space */
  bool peek;        /* read from space */
  bool send;        /* make into space */
  bool observe;     /* query space (any, none, count, collect, region, aggregate, best) */
  bool has_tickets; /* if true, at most `tickets` makes into this space in one firing */
  uint32_t tickets;
} tr_perm;

static inline tr_perm tr_perm_all(void) {
  tr_perm p = {true, true, true, true, false, 0};
  return p;
}

typedef enum {
  TR_BACKEND_C = 0,       /* C11 reference implementation */
  TR_BACKEND_X86 = 1,     /* idiomatic x86-64 assembly over the real store */
  TR_BACKEND_CHECKED = 2, /* run both C11 and x86-64 in lockstep and assert equality */
  TR_BACKEND_VERICORE = 3 /* x86-64 decisions with no C11 fallback */
} tr_backend;

typedef enum {
  TR_ASK_AFTER_TELLS = 0, /* default (Core.lean): guards see the firing's own tells */
  TR_ASK_BEFORE_TELLS = 1 /* TellDependentGuards option: guards asked before tells */
} tr_ask_cut;

typedef tr_term (*tr_normalize_fn)(tr_ctx *ctx, tr_term t, void *env);

/* ---------------------------------------------------------------------------------------------
 * States (EffectCore.frame, knowledge, present, born ledger, spaces, revision, grade).
 * ------------------------------------------------------------------------------------------- */

typedef uint64_t tr_occ; /* 0 and UINT64_MAX are reserved, never occurrence identities */
typedef struct tr_state tr_state;

tr_state *tr_state_new(tr_ctx *ctx);
tr_state *tr_state_clone(const tr_state *s);
/* Fork the constraint frame while borrowing an immutable occurrence store.
 * The owner must outlive the fork. The fork refuses takes and makes. */
tr_state *tr_state_fork_frame(const tr_state *s);
void tr_state_free(tr_state *s);
tr_ctx *tr_state_ctx(const tr_state *s);

void tr_state_set_backend(tr_state *s, tr_backend backend);
tr_backend tr_state_backend(const tr_state *s);
void tr_state_set_eta(tr_state *s, bool enabled);
bool tr_state_eta(const tr_state *s);
void tr_state_set_pair_eta(tr_state *s, bool enabled);
bool tr_state_pair_eta(const tr_state *s);
void tr_state_set_rational(tr_state *s, bool enabled);
bool tr_state_rational(const tr_state *s);
void tr_state_add_bubble_eq(tr_state *s, tr_term left, tr_term right);
void tr_state_clear_bubbles(tr_state *s);
size_t tr_state_bubble_count(const tr_state *s);
void tr_state_set_var_level(tr_state *s, uint32_t var, uint32_t level);
uint32_t tr_state_var_level(const tr_state *s, uint32_t var);
void tr_state_set_name_level(tr_state *s, uint32_t name, uint32_t level);
uint32_t tr_state_name_level(const tr_state *s, uint32_t name);
/* The levels of `count` names from `first` on. The caller writes all of them,
 * each above 0, before it uses the state again. It can say then that the levels
 * of the names below `ordered` grow with the name: an unknown that sees the last
 * of them sees them all. */
uint32_t *tr_state_open_name_levels(tr_state *s, uint32_t first, uint32_t count);
void tr_state_order_names(tr_state *s, uint32_t ordered);
/* Install a conversion view and invalidate prepared matches. Call again if
 * the same callback is to observe a changed environment. */
void tr_state_set_theory(tr_state *s, tr_normalize_fn norm, void *env);
bool tr_state_has_theory(const tr_state *s);
void tr_state_set_born_ledger(tr_state *s, bool enforce);
bool tr_state_was_born(const tr_state *s, tr_occ id);
uint64_t tr_state_revision(const tr_state *s);
/* A prepared firing also pins the state lifetime and matching settings.
 * Borrowed read-only frames have no publication lifetime. */
typedef struct { uint64_t lifetime, revision, settings; } tr_state_cut;
tr_state_cut tr_state_capture(const tr_state *s);
bool tr_occ_space(const tr_state *s, tr_occ id, uint32_t *space);
uint32_t tr_occ_schema(const tr_state *s, tr_occ id);

bool tr_state_equal(const tr_state *a, const tr_state *b);

uint32_t tr_vars(const tr_state *s);
uint32_t tr_names(const tr_state *s);
size_t tr_present_count(const tr_state *s);
tr_occ tr_next_present(const tr_state *s, tr_occ after, tr_term *label);
/* The one that stands behind all others, or 0. What is made next stands behind it. */
tr_occ tr_last_present(const tr_state *s);
/* Every term that the state holds between two firings, as it stands there: the values of the unknowns, what is told and
 * what has to stay apart, and the atoms. False as soon as `visit` is. */
bool tr_state_visit_terms(const tr_state *s, bool (*visit)(tr_term term, void *data), void *data);
/* The occurrences that have the pattern's operation, or an unknown one. */
tr_occ tr_next_candidate(const tr_state *s, tr_term pattern, tr_occ after, tr_term *label);
/* The occurrences that can match a pattern, in the same order. An occurrence
 * that differs from it in a closed argument may be left out. A search begins
 * with a zero `tr_matches` and stays with its pattern and its state, whose
 * occurrences must not change meanwhile. */
typedef struct { tr_occ after; uint32_t known, open; uint8_t begun; } tr_matches;
tr_occ tr_next_match(const tr_state *s, tr_term pattern, tr_matches *search, tr_term *label);
/* The same by the first argument alone: the occurrences that can have it in
 * common with `atom`. */
tr_occ tr_next_entry(const tr_state *s, tr_term atom, tr_matches *search, tr_term *label);
bool tr_present(const tr_state *s, tr_occ id, tr_term *label);
tr_term tr_resolve(const tr_state *s, tr_term t);
bool tr_bound(const tr_state *s, uint32_t var);
size_t tr_apart_count(const tr_state *s);
/* Direct read of the i-th live/all disequation for reflection and inspection. */
size_t tr_diseq_raw_count(const tr_state *s);
bool tr_diseq_at(const tr_state *s, size_t idx, tr_term *left, tr_term *right);

/* ---------------------------------------------------------------------------------------------
 * Firings, Guards, Queries, Aggregates, and Maximality.
 * ------------------------------------------------------------------------------------------- */

typedef struct { tr_term pattern; tr_occ occ; } tr_use;
typedef struct { tr_term left, right; } tr_eq;
typedef struct {
  tr_term label;
  tr_occ id;              /* 0: auto; explicit IDs are reserved before assigning auto IDs */
  uint32_t schema_locals; /* > 0: stored schema with private LOCAL 0 .. n-1 */
} tr_make;

typedef struct tr_view tr_view;
typedef enum { TR_OUT = 0, TR_IN = 1, TR_DEPENDS = 2 } tr_member;

typedef enum {
  TR_G_EQUAL = 0,     /* ask: a = b at every solution */
  TR_G_ABSENT = 1,    /* none: no present occurrence in space equals pattern a */
  TR_G_NONE = 1,      /* synonym matching Lean's Quantifier.none */
  TR_G_COUNT = 2,     /* count: exactly `number` occurrences in space equal pattern a */
  TR_G_QUERY = 3,     /* region query: region's present occurrences equal `seen` */
  TR_G_HOST = 4,      /* host predicate decided at every solution */
  TR_G_ANY = 5,       /* any: at least one occurrence in space equals pattern a at every sol */
  TR_G_DIFFERENT = 6, /* different: no solution equates a and b; undecided (the firing gets no
                         verdict) where the solver finds none and the equation is not refuted */
  TR_G_LESS = 7,      /* exact integer a < b (codes or rule-level (+ A B) sums) */
  TR_G_LE = 8,        /* exact integer a <= b (codes or rule-level (+ A B) sums) */
  TR_G_COLLECT = 9,   /* exact identity set matching pattern a in space equals `seen` */
  TR_G_AGGREGATE = 10,/* exact region aggregate (SIZE, SUM, MIN, MAX, BAG) */
  TR_G_BEST = 11,     /* live maximality (isBest / argmax) over region */
  TR_G_KIND = 12      /* a is an atom of the kind b at every solution (tr_atom_kind; Core.cAtomKind):
                         decided on a as the solution writes it; anything else, an unknown among
                         them, refuses (the one-time reading, sound and incomplete) */
} tr_guard_kind;

typedef enum {
  TR_AGG_SIZE = 0,
  TR_AGG_SUM = 1,
  TR_AGG_MIN = 2,
  TR_AGG_MAX = 3,
  TR_AGG_BAG = 4
} tr_agg_kind;

typedef struct {
  tr_guard_kind kind;
  tr_term a, b;
  size_t number;
  tr_member (*region)(tr_view *view, tr_term label, void *env);
  const tr_occ *seen;
  size_t nseen;
  int (*entailed)(tr_view *view, void *env); /* 1 holds, 0 fails, -1 no verdict */
  void *env;
} tr_guard;

typedef struct {
  uint32_t space; /* space observed by ANY/NONE/COUNT/COLLECT/QUERY/AGGREGATE/BEST */
  tr_agg_kind agg_kind;
  int64_t agg_expected;
  const tr_term *agg_bag;
  size_t agg_nbag;
  bool (*score)(tr_view *view, tr_term label, int64_t *out, void *env);
  tr_occ candidate_occ;
  bool strict_unique; /* BEST: true => strictly beats all others; false => >= all others */
  bool has_score_arg; /* declarative M3 scoring: if true, use score_arg (-1 => label, k >= 0 => arg[k]) */
  int32_t score_arg;
} tr_guard_ext;

typedef struct {
  uint32_t locals, fresh;
  const tr_use *takes;    size_t ntakes;
  const tr_use *reads;    size_t nreads;
  const tr_make *makes;   size_t nmakes;
  const tr_eq *tells;     size_t ntells;
  const tr_eq *apart;     size_t napart;
  const tr_guard *guards; size_t nguards;
} tr_firing;

typedef struct {
  const uint32_t *make_spaces;  /* optional, length nmakes; NULL => TR_SPACE_DEFAULT */
  const tr_guard_ext *guards;   /* optional, length nguards; NULL => zeroed defaults */
  tr_ask_cut ask_cut;           /* TR_ASK_AFTER_TELLS (default) or TR_ASK_BEFORE_TELLS */
  tr_perm (*rights)(uint32_t space, void *rights_env);
  void *rights_env;
  bool has_budget;
  uint64_t budget;
  double grade_factor;          /* 0.0 treated as 1.0 */
  bool allow_read_of_taken;     /* synchronous entry-snapshot read of a taken occurrence */
  const uint32_t *local_levels; /* optional, length locals; NULL => level 0 */
  const uint32_t *fresh_levels; /* optional, length fresh; NULL => level 0 */
  bool general;                 /* the firing asks for a most general solution: admitted only if the
                                   check finds the solver's solution most general among the solutions
                                   of its equations, no verdict otherwise */
} tr_firing_ext;

typedef enum {
  TR_ADMITTED = 0,
  TR_REFUSED = 1,
  TR_NO_VERDICT = 2,
  TR_BUDGET_EXHAUSTED = 3
} tr_verdict;

/* A term under the bindings of a state, written out: TR_ADMITTED with *out the written-out term, or
 * TR_BUDGET_EXHAUSTED with *out TR_NONE when the writing reaches a limit (there is no partial
 * value, and tr_ctx_limit tells which); TR_NO_VERDICT for no term. */
tr_verdict tr_resolve_checked(const tr_state *s, tr_term in, tr_term *out);

typedef enum {
  TR_OK = 0,
  TR_SHAPES = 1,
  TR_FITS = 2,
  TR_UNSOLVABLE = 3,
  TR_GUARD = 4,
  TR_PERMISSIONS = 5,
  TR_BUDGET = 6,
  TR_NESTING = 7, /* a term nests deeper than the stack that can be had */
  TR_SIZE = 8,    /* one decision or resolve would go through more terms than it may */
  TR_MEMORY = 9,  /* the machine has refused memory (tcalc_memory.h) */
  TR_NUMBER = 10  /* a number would have more digits than one can have here */
} tr_reason;

/* Executor that decided solvability and guards. Preparation and publication
 * use the host on every route. */
typedef enum {
  TR_DECISION_NOT_RUN,
  TR_DECISION_HOST,
  TR_DECISION_HOST_RESUME,
  TR_DECISION_X86,
  TR_DECISION_CHECKED,
  TR_DECISION_VERICORE,
  TR_DECISION_VERICORE_DECLINED
} tr_decision_route;

typedef struct {
  tr_verdict verdict;
  tr_reason reason;
  size_t guard;
  tr_occ *made;
  tr_term *locals;
  uint32_t first_name;
  tr_decision_route decision_route;
  /* An unknown took one of several values: another one, with fewer binders, solves the
   * equations of this firing too, and a later firing can tell the two apart. */
  bool chosen;
  /* The text of a value with an unknown in it was copied. An admission then holds where that
   * unknown stands for a closed term: another value of it would be copied as text as well. */
  bool copied;
} tr_result;

/* The limit of the last TR_BUDGET_EXHAUSTED over this context: TR_BUDGET for a budget of the caller,
 * TR_NESTING, TR_SIZE or TR_MEMORY where no larger budget helps. A search or a replay notes its own at the end. */
tr_reason tr_ctx_limit(const tr_ctx *ctx);
void tr_ctx_set_limit(tr_ctx *ctx, tr_reason limit);

tr_verdict tr_admits(tr_state *s, const tr_firing *f, tr_result *r);
tr_verdict tr_fire(tr_state *s, const tr_firing *f, tr_result *r);
tr_verdict tr_admits_ext(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r);
tr_verdict tr_fire_ext(tr_state *s, const tr_firing *f, const tr_firing_ext *ext, tr_result *r);
uint64_t tr_state_last_fuel_remaining(const tr_state *s);
size_t tr_run(tr_state *s, const tr_firing *firings, size_t n);

/* For a host check: the present occurrence after `after` (0: the first), or 0, and its label. */
tr_occ tr_view_next_present(tr_view *v, tr_occ after, tr_term *label);

#endif
