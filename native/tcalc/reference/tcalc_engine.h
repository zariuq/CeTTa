/* tcalc_engine.h: Didactic multi-step Transform Calculus engine over tcalc_solver.
 *
 * Built on the first-order + Miller-pattern step of transform-calculus.tex
 * (Sections 2-4, 6-9; normative step defined by Lean RuleSyntax.step) over the
 * dual C11 / x86-64 core (tcalc_solver.h):
 *   - S-expression term parser & printer matching the formal grammar
 *   - Rules, programs, head-indexed candidate search, and StepOne (ONE, the
 *     calculus's step) plus six experimental firing-size lab disciplines
 *     (ROUND, SYNCHRONOUS, BAG, EVERY, MAXIMAL, UNIQUE), MULTISET/SET,
 *     OUTCOMES/RUN
 *   - Round serializability and hollow-cube (2-cell vs 3-cell) verification
 *   - Snapshots and commit validation under Advice, Current Eligibility,
 *     Live Maximality (isBest/argmax), and Exact Ranking contracts
 *   - Grades, purse metering, finite stochastic races (lambda_f / sum lambda_g),
 *     and explicit random-source draw ledgers (shared vs independent draws)
 *   - Multi-world constrained answer bags and caller constraint reflection
 */
#ifndef TCALC_ENGINE_H
#define TCALC_ENGINE_H

#include "../tcalc_solver.h"

/* ---------------------------------------------------------------------------------------------
 * S-expression term syntax (matches OCaml spec and paper grammar 1-to-1):
 *   (f a b), "str", 42, -3, ?0 (var), $0 (local), @0 (name), #0 (fresh),
 *   ^0 (bvar), (lam body), (@apply fn a b)
 * ------------------------------------------------------------------------------------------- */
tr_term tc_parse_sexpr(tr_ctx *ctx, const char *text);
void    tc_print_sexpr(FILE *out, const tr_ctx *ctx, tr_term t);

/* ---------------------------------------------------------------------------------------------
 * Notation (TCalcSpec/Notation.lean). The reader reads (x. body) as a binder binding x,
 * ($P a ...) as (@apply $P a ...), and a declared notation's head with its arguments as its
 * expansion; a symbol ending in a dot that is not a binder head of one argument has no reading
 * (TR_NONE). A declaration (notation HEAD RHS) or (notation (HEAD $p ...) RHS) is refused unless
 * every parameter occurs in the expansion, it overlaps no other, and it uses only earlier notations,
 * none as a plain symbol. The notation printer folds expansions back and names binders.
 * ------------------------------------------------------------------------------------------- */
typedef struct {
  char    *head;
  uint32_t arity;
  tr_term  body;
} tc_notation;
typedef struct {
  tc_notation *v;
  size_t       n, cap;
} tc_notations;
tr_term tc_parse_sexpr_n(tr_ctx *ctx, const tc_notations *nots, const char *text);
bool    tc_declare_notation(tr_ctx *ctx, tc_notations *nots, const char *text, const char **why);
void    tc_print_sexpr_n(FILE *out, tr_ctx *ctx, const tc_notations *nots, tr_term t);
void    tc_notations_free(tc_notations *nots);

/* ---------------------------------------------------------------------------------------------
 * Rules, programs, and step disciplines.
 * ------------------------------------------------------------------------------------------- */

typedef struct {
  uint32_t space;
  tr_term  pattern;
} tc_pat;

typedef struct {
  uint32_t space;
  tr_term  label;
  uint32_t schema_locals;
} tc_make_pat;

typedef struct {
  const char   *name;
  uint32_t      locals;
  uint32_t      fresh;
  const tc_pat *takes;  size_t ntakes;
  const tc_pat *reads;  size_t nreads;
  const tc_make_pat *makes; size_t nmakes;
  const tr_eq  *tells;  size_t ntells;
  const tr_eq  *apart;  size_t napart;
  const tr_guard *guards;
  const tr_guard_ext *guard_exts;
  size_t        nguards;
  tr_ask_cut    ask_cut;
  double        rate;   /* positive rate for stochastic races (0.0 => 1.0) */
  double        grade;  /* grade factor for Run.account (0.0 => 1.0) */
  uint64_t      cost;   /* metered purse cost per firing */
} tc_rule;

typedef struct {
  const tc_rule *rules;
  size_t         nrules;
} tc_program;

/* What a token reads as by itself, as the engine's reader reads it (TCalcSpec/Notation.lean,
 * atomTermL): ^k is an index if k is below 2^61; ?k, $k, @k and #k are a variable, a local, a name
 * and a fresh name if k is below 2^32; decimal digits, after a minus sign or not, are a number of
 * any size (tr_number); anything else is a symbol. Readers of other formats read their tokens
 * through it, so that no reader saturates or cuts a number short. The token of a number is
 * tr_number_token (tcalc_solver.h). */
tr_term tc_atom_term(tr_ctx *ctx, const char *tok, size_t len);

/* ---------------------------------------------------------------------------------------------
 * The step's own form, (rule NAME CLAUSE ...), read as tuples (TCalcSpec/Text.lean, readTuple).
 *
 * A list is a tuple: (h a b) is (, h a b), its first element ordinary data like the others, so an
 * unknown may stand first. Under the declared native binder (BINDER non-null):
 * - (BINDER B) is a binder;
 * - (@apply F A ...) is an application the step performs, and (@apply F) is F;
 * - (@text V) is a text marker;
 * - ^k is an index if k is below 2^61, as the engine's reader reads one; a longer ^k is a symbol.
 * A token of digits, perhaps after -, is a number of any size. A token starting with $ is an unknown,
 * numbered by its first occurrence in the rule. Any other token is a symbol; () is the empty tuple.
 *
 * Clauses:
 * - (take P ...), (read P ...), (make Q ...);
 * - (absent P ...), as guards that P is absent;
 * - (tell (= A B) ...);
 * - (check (= A B) (/= A B) (< A B) (<= A B) ...), where an order's side may be a sum (+ A B);
 * - (new $x ...), each listed unknown a name the step makes at the firing;
 * - guards of the step's own kinds, any number of each: (apart A B), the disequation (check (/= A B));
 *   (symbol $x), the kind check TR_G_KIND that $x is one symbol (tr_atom_kind, kind symbol); (name $x),
 *   that check and the guard that (reserved $x) is absent: the runner publishes a fact (reserved S)
 *   for each symbol a theory mentions and each name a lesson declares;
 * - and, kept beside the rule for the runner: (open), (freeze), (general), (still P) with P one of the
 *   reads.
 *
 * A tail, (a b . $r), is read as the rule once for each length 0..TC_MAX_REST: the tailed list with
 * that many new unknowns in place of the tail, and $r written elsewhere as the list
 * (more X1 (more ... end)). In (check (/= A B)) a tail means every length: one check for each.
 * ------------------------------------------------------------------------------------------- */
#define TC_MAX_REST 8

typedef struct {
  tc_rule rule;               /* name, locals, fresh, takes, reads, makes, tells, guards */
  bool open, freeze, general;
  tr_term still;              /* (still P): P, one of the reads; or TR_NONE */
  size_t still_read;          /* which read P is */
} tc_rule_form;

/* Read the rule form TEXT, under the native binder BINDER (or NULL): its readings, one for each
 * length of each tail, written to *OUT (free with tc_rule_forms_free). Returns how many. On a form
 * that is no rule the step reads, returns 0, with *ERR (if ERR is non-null) a message to free. */
size_t tc_read_rule(tr_ctx *ctx, const char *binder, const char *text, tc_rule_form **out, char **err);
void tc_rule_forms_free(tc_rule_form *forms, size_t n);
/* Read the term TEXT as the step's rule form reads its terms, under the native binder BINDER (or NULL),
 * its unknowns $x numbered by first occurrence: *NLOCALS of them. TR_NONE, with *ERR (if ERR is
 * non-null) a message to free, if it reads no term. */
tr_term tc_read_tuple(tr_ctx *ctx, const char *binder, const char *text, uint32_t *nlocals, char **err);

typedef enum {
  TC_STEP_ONE = 0,
  TC_STEP_ROUND = 1,
  TC_STEP_SYNCHRONOUS = 2,
  TC_STEP_BAG = 3,
  TC_STEP_EVERY = 4,
  TC_STEP_MAXIMAL = 5,
  TC_STEP_UNIQUE = 6
} tc_step_discipline;

typedef enum {
  TC_STORE_MULTISET = 0,
  TC_STORE_SET = 1
} tc_store_mode;

typedef struct {
  size_t    rule_idx;
  tr_occ   *take_ids; size_t ntakes;
  tr_occ   *read_ids; size_t nreads;
  tr_state *next;      /* resulting world after firing */
  tr_occ   *made_ids;  size_t nmakes;
  double    rate;
  double    prob;      /* filled by tc_compute_race: rate / total_rate */
} tc_match;

typedef struct {
  tc_match *items;
  size_t    count, cap;
} tc_match_list;

void tc_match_list_free(tc_match_list *list);

/* Enumerates all admitted firings of a rule or program using head-indexed lookup. */
void tc_find_rule_matches(const tr_state *s, const tc_rule *r, size_t rule_idx,
                          tc_match_list *out);
void tc_find_matches(const tr_state *s, const tc_program *prog, tc_match_list *out);

/* Executes one step under any of the 7 step disciplines (ONE..UNIQUE).
 * Uses multi-argument indexing, planned sideways-binding joins, and trail-only
 * admission without per-candidate state cloning. Returns true if a step occurred. */
bool tc_step_program(tr_state *s, const tc_program *prog, tc_step_discipline disc,
                     tc_store_mode store_mode);

/* All-incomparable-maximal-groups enumeration (MAXIMAL / SYNCHRONOUS) with explicit
 * budget tracking so budget exhaustion is distinguished from a finished empty search. */
typedef struct {
  bool     has_budget;
  uint64_t budget;       /* per-decision unification/guard fuel budget */
  bool     has_max_evals;
  uint64_t max_evals;    /* optional cap on candidate-group decision calls */
} tc_search_budget;

typedef struct {
  tr_state **states;
  size_t     count, cap;
  bool       finished;   /* false if stopped by TR_BUDGET_EXHAUSTED or max_evals */
} tc_outcome_list;

void tc_outcome_list_free(tc_outcome_list *out);

void tc_enumerate_maximal(const tr_state *s, const tc_program *prog,
                          bool allow_read_of_taken, tc_store_mode store_mode,
                          const tc_search_budget *budget, tc_outcome_list *out);

/* Incremental occurrence-driven multi-step session: maintains a persistent
 * multi-argument occurrence index and cached rule matches across steps, waking
 * only rules/legs affected by removed or newly made occurrences. */
typedef struct tc_session tc_session;

tc_session *tc_session_new(tr_state *s, const tc_program *prog);
void        tc_session_free(tc_session *sess);
bool        tc_session_step(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode);
size_t      tc_session_run(tc_session *sess, tc_step_discipline disc, tc_store_mode store_mode,
                           size_t max_steps);

/* ---------------------------------------------------------------------------------------------
 * Round serializability & hollow-cube (2-cell vs n-cell) checks.
 * ------------------------------------------------------------------------------------------- */
bool tc_run_seq_cloned(const tr_state *s, const tr_firing *fs, size_t n);
bool tc_pairwise_consistent(const tr_state *s, const tr_firing *f1, const tr_firing *f2);
bool tc_all_permutations_run(const tr_state *s, const tr_firing *fs, size_t n);

/* ---------------------------------------------------------------------------------------------
 * Snapshots & Commit Validation Contracts (§2: Advice, Eligibility, Maximality, Exact Ranking).
 * ------------------------------------------------------------------------------------------- */
typedef enum {
  TC_CONTRACT_ADVICE = 0,
  TC_CONTRACT_ELIGIBLE = 1,
  TC_CONTRACT_MAXIMAL = 2,
  TC_CONTRACT_EXACT_RANKING = 3
} tc_commit_contract;

typedef struct {
  tr_state *frozen;
  uint64_t  snapshot_rev;
  tr_occ   *seen_region;
  size_t    nseen_region;
} tc_snapshot;

typedef struct {
  const tr_use       *takes;      size_t ntakes;
  const tr_use       *reads;      size_t nreads;
  const tr_make      *makes;      size_t nmakes;
  uint32_t            space;
  tr_occ              candidate_occ;
  tr_member (*region)(tr_view *view, tr_term label, void *env);
  bool (*score)(tr_view *view, tr_term label, int64_t *out, void *env);
  void               *env;
  bool                strict_unique;
  /* Optional general firing clauses validated atomically against the live store. */
  uint32_t            locals;
  uint32_t            fresh;
  const tr_eq        *tells;      size_t ntells;
  const tr_eq        *apart;      size_t napart;
  const tr_guard     *guards;
  const tr_guard_ext *guard_exts; size_t nguards;
  tr_ask_cut          ask_cut;
} tc_proposal;

tc_snapshot *tc_snapshot_take(const tr_state *live, uint32_t space,
                              tr_member (*region)(tr_view *view, tr_term label, void *env),
                              void *env);
void         tc_snapshot_free(tc_snapshot *snap);
tr_verdict   tc_commit_proposal(tr_state *live, const tc_snapshot *snap,
                                const tc_proposal *prop, tc_commit_contract contract,
                                bool commit);

/* ---------------------------------------------------------------------------------------------
 * Grades, Purse Metering, Stochastic Races, and Explicit Random-Source Draws (§3).
 * ------------------------------------------------------------------------------------------- */
double tc_compute_race(const tr_state *s, const tc_program *prog, tc_match_list *out);

typedef struct {
  uint32_t *source_ids;
  int64_t  *values;
  size_t    count, cap;
} tc_draw_ledger;

void    tc_draw_ledger_free(tc_draw_ledger *l);
int64_t tc_draw_source(tc_draw_ledger *l, uint32_t source_id, int64_t sample_value);

bool tc_metered_run(tr_state *s, const tr_firing *fs, const uint64_t *costs,
                    size_t n, uint64_t purse, uint64_t *spent_out);

/* ---------------------------------------------------------------------------------------------
 * Multi-World Constrained Answer Bags & Caller Reflection (§4 / E8 / E10).
 * ------------------------------------------------------------------------------------------- */
typedef struct {
  tr_term   term;
  tr_state *world; /* preserves frame bindings, fresh vars, disequations, and captures */
} tc_answer;

typedef struct {
  tc_answer *items;
  size_t     count, cap;
} tc_answer_bag;

void tc_answer_bag_free(tc_answer_bag *bag);

/* Collects all admitted single-rule answers as distinct constrained worlds. */
void tc_collect_answers(const tr_state *s, const tc_rule *r, tr_term answer_template,
                        tc_answer_bag *out);

/* Reflects an answer bag into a caller's frame (conjoining caller + answer bindings and
 * disequations on caller_var). Returns number of surviving consistent answers. */
size_t tc_reflect_bag(const tr_state *caller, uint32_t caller_var,
                      const tc_answer_bag *bag, tc_answer_bag *surviving_out);

#endif
