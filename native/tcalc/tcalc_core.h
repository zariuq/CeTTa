/* tcalc_core.h - the transform calculus as a library: terms, rules, programs,
 * and the outcomes of a program under a stated interpretation.
 *
 * This header is the whole interface of a tcalc core.  The CLI, the MeTTa
 * module and any other implementation of the calculus (a verified machine-code
 * core, for one) meet here, so that their outcomes can be compared program by
 * program.  The calculus itself is described at the top of tcalc_core.c. */
#ifndef CETTA_TCALC_CORE_H
#define CETTA_TCALC_CORE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* ---- Terms ---------------------------------------------------------------
 * Terms are hash-consed: two equal terms have one id.  Id 0 is no term. */

typedef uint32_t TcTerm;

/* Display names belong to occurrences. A spelling describes the labels
 * on a particular use of an interned expression. Zero denotes a use
 * without authored labels. The handles never enter the term key. */
typedef uint32_t TcSpelling;

typedef enum {
    TC_SYMBOL,     /* a name, alone or at the head of an expression          */
    TC_INTEGER,    /* a 64-bit integer                                        */
    TC_STRING,     /* a string of bytes                                       */
    TC_LOCAL,      /* in a rule: one of the rule's own unknowns              */
    TC_UNKNOWN,    /* in a state: an unknown that nothing has determined yet */
    TC_EXPRESSION, /* an ordered tuple (t1 ... tn), n >= 0                    */
    TC_BINDING,    /* the private head of a binding form                         */
    TC_BIG_INTEGER, /* canonical signed decimal, outside the 64-bit range       */
    TC_ISSUED,     /* a rigid name in this run, with no constructor in input   */
} TcKind;

static inline bool tc_kind_has_bytes(TcKind kind) {
    return kind == TC_SYMBOL || kind == TC_STRING || kind == TC_BIG_INTEGER;
}

typedef struct TcTerms TcTerms;

TcTerms *tc_terms_new(void);
/* Read-only-prefix overlay over a frozen base table: existing base terms keep
 * their exact IDs (< base extent) without copying or mutating base; newly
 * interned scratch terms receive worker-local IDs >= base extent. */
TcTerms *tc_terms_new_overlay(const TcTerms *base);
void tc_terms_overlay_reset(TcTerms *overlay);
void tc_terms_free(TcTerms *terms);

TcTerm tc_symbol(TcTerms *terms, const char *bytes, size_t length);
TcTerm tc_integer(TcTerms *terms, int64_t value);
/* An optional minus and decimal digits. A numeral fitting int64_t is always
 * TC_INTEGER, even if written with leading zeroes. A non-number is classified
 * as TC_SYMBOL and gives no term from tc_number. */
TcKind tc_number_kind(const char *text, size_t length, int64_t *small);
TcTerm tc_number(TcTerms *terms, const char *text, size_t length);
TcTerm tc_string(TcTerms *terms, const char *bytes, size_t length);
TcTerm tc_local(TcTerms *terms, uint32_t index);
TcTerm tc_unknown(TcTerms *terms, uint32_t index);
TcTerm tc_binding(TcTerms *terms, int64_t operation);
TcTerm tc_expression(TcTerms *terms, const TcTerm *items, uint32_t count);

TcKind tc_kind(const TcTerms *terms, TcTerm term);
bool tc_ground(const TcTerms *terms, TcTerm term);
bool tc_has_binding(const TcTerms *terms, TcTerm term);
bool tc_terms_have_binding(const TcTerms *terms);
void tc_terms_track_param_head(TcTerms *terms, TcTerm head, const TcTerm *keys, unsigned count);
uint8_t tc_param_mask(const TcTerms *terms, TcTerm term);
uint32_t tc_length(const TcTerms *terms, TcTerm term);     /* expression  */
TcTerm tc_item(const TcTerms *terms, TcTerm term, uint32_t i);
const char *tc_bytes(const TcTerms *terms, TcTerm term, size_t *length); /* byte atoms */
int64_t tc_value(const TcTerms *terms, TcTerm term);        /* TC_INTEGER  */
uint32_t tc_index(const TcTerms *terms, TcTerm term);       /* local, unknown */

/* Writes a term in MeTTa's notation: a local as $i, an unknown as ?i. */
void tc_print(const TcTerms *terms, TcTerm term, FILE *out);
/* A structural order on terms: by kind (both integer forms together), then by value,
 * bytes or items, the shorter first; never by term id.  -1, 0 or 1. */
int tc_term_order(const TcTerms *terms, TcTerm a, TcTerm b);

/* ---- Rules and programs (RuleSyntax/Core.lean: Rule, Program) ------------
 * A rule's unknowns are its locals 0 .. locals-1. */

typedef enum {
    TC_CHECK_EQUAL,  /* left = right at every solution                     */
    TC_CHECK_ABSENT, /* no present atom matches left at any solution       */
    TC_CHECK_COUNT,  /* exactly count atoms match left, at every solution  */
    TC_CHECK_QUERY,  /* a predicate query: the atoms that match left are the
                        same atoms at every solution (Core.lean: a collect
                        pattern and the occurrences it claims to see)      */
    TC_CHECK_ANY,    /* some present occurrence matches at every solution */
    TC_CHECK_PROJECT, /* collect (x. P) into right, once per occurrence   */
    TC_CHECK_ISSUE, /* left receives a reservation from the step's ledger */
    /* The guards: a predicate on the values the rule's patterns bind, which
     * reads no atom.  Each holds at every solution or the match is not
     * admitted. */
    TC_CHECK_DIFFERENT,  /* left /= right: no solution makes them one term (on
                            ground terms, term disequality)               */
    TC_CHECK_LESS,       /* left < right, as integers                      */
    TC_CHECK_LESS_EQUAL, /* left <= right, as integers                     */
    TC_CHECK_FORMED,     /* the matched value has the given sort */
} TcCheckKind;

static inline bool tc_check_reads_space(TcCheckKind kind) {
    return kind == TC_CHECK_ABSENT || kind == TC_CHECK_COUNT || kind == TC_CHECK_QUERY ||
           kind == TC_CHECK_ANY || kind == TC_CHECK_PROJECT;
}
static inline bool tc_check_binds(TcCheckKind kind) {
    return kind == TC_CHECK_PROJECT || kind == TC_CHECK_ISSUE;
}
/* An operand of < or <= is an integer: a term whose value is an integer
 * term, or a sum written (+ A B) in the rule, of two such terms (A and B no
 * sums), computed exactly.  A value that is not an integer (an unknown, a
 * symbol, any other term) makes the guard fail: some solution, or every one,
 * gives it no integer value.  Only the rule's own writing makes a sum; a
 * value (+ 1 2) a pattern binds is a term, and no integer. */

typedef struct {
    TcCheckKind kind;
    TcTerm left, right;
    uint64_t count;
} TcCheck;

typedef enum { TC_REWRITE, TC_FORWARD, TC_REVERSE } TcDirection;

typedef struct {
    const char *name;
    const TcTerm *take;   uint32_t takes;   /* atoms consumed                   */
    const TcTerm *read;   uint32_t reads;   /* atoms read and kept              */
    const TcTerm *tell;   uint32_t tells;   /* equations: tell[2i] = tell[2i+1] */
    const TcCheck *check; uint32_t checks;
    const TcTerm *make;   uint32_t makes;   /* atoms made                       */
    uint32_t locals;
    bool quantified_guards; /* /= may test whether otherwise free locals can unify */
    bool contextual;       /* takes one part and replaces it at the same place */
    TcDirection direction;
    TcTerm sort;          /* input sort; zero for an untyped rule */
    TcTerm target_sort;   /* zero means the input sort */
    TcTerm argument_sorts;        /* (ports (port child ...) (in ...) (out ...)) */
} TcRule;

typedef struct TcProgram TcProgram;

/* The sorts of declarations, rules and goals are in the form of
 * tc_sort_form, in which a sort without arguments is its name. */

/* A structural permission to visit a constructor port. UINT32_MAX means
 * any member port of this carrier. Body ports enter an abstraction at
 * that port and carry its binder into the focus. With once, a part of a
 * flattened bag is no place for a rule that gives the same step at the
 * whole bag. */
typedef struct {
    TcTerm head;
    uint32_t port;
    bool body;
    TcTerm binder_sort;
    bool equational;
    bool once;
    TcTerm sort;
} TcContextPort;

typedef struct { TcTerm name, sort; } TcSortEntry;

typedef struct {
    TcTerm head, type;
    uint32_t fields;
    bool dependent;
} TcConstructor;

typedef enum { TC_NOT_COLLECTION, TC_VECTOR, TC_BAG, TC_SET } TcCollectionKind;

/* A carrier declaration supplies its kind independently of its name.
 * A homogeneous constructor can compose nested values and have a unit.
 * Its remainder is a value of the parameter's collection type. */
typedef struct {
    TcTerm head, rest, unit, sort;
    TcCollectionKind kind;
    bool flatten;
} TcCollectionLaw;

/* The equation outer(inner(x)) = x on two unary constructors. */
typedef struct { TcTerm outer, inner; } TcCancellation;

/* Construction-time normalization laws: unary cancellation outer(inner(x)) -> x
 * and canonical flattening/unit/commutative carriers. */
typedef struct {
    TcTerm outer;
    TcTerm inner;
} TcNormCancel;

typedef struct {
    TcTerm head;
    TcTerm unit;            /* 0 when none */
    TcCollectionKind kind;  /* TC_BAG, TC_SET or TC_VECTOR */
    bool flatten;
    bool open;
} TcNormCarrier;

/* Programs borrow a standalone table with external items until tc_program_free.
 * An incompatible layout or allocation failure returns NULL. */
TcProgram *tc_program_new(TcTerms *terms);
void tc_program_free(TcProgram *program);
/* Copies the rule.  A rule is refused (false) when a term mentions a local
 * outside 0 .. locals-1 or an unknown, or when tc_rule_refusal gives a reason.
 * Every bound index of a term has its binder in that term, which is not checked.
 * A program is a set of rules up to the names of their locals: a rule equal to
 * an earlier one up to renaming is that rule again, and adds no matches of its
 * own. */
bool tc_program_add_rule(TcProgram *program, const TcRule *rule);
/* Why a well-formed rule is refused, or NULL: a guard reads only values the
 * rule's take and read patterns bind, so a guard operand mentioning a local
 * that no pattern mentions refuses the rule (*check, *local: that guard and
 * local); and a sum (+ A B) is no summand of a sum (*check that guard, *local
 * UINT32_MAX). An invalid input declaration leaves both indices at UINT32_MAX. */
const char *tc_rule_refusal(const TcTerms *terms, const TcRule *rule, uint32_t *check,
                            uint32_t *local);
/* An atom of the initial state.  It may mention unknowns, never locals. */
bool tc_program_add_atom(TcProgram *program, TcTerm atom);
/* A halt atom, a fixed term: a state that holds it is an outcome, with no step. */
bool tc_program_add_halt(TcProgram *program, TcTerm atom);
uint32_t tc_program_rules(const TcProgram *program);
/* The program's atoms: its initial state, as added. */
const TcTerm *tc_program_atoms(const TcProgram *program, size_t *n);
/* The program's halt atoms, as added. */
const TcTerm *tc_program_halts(const TcProgram *program, size_t *n);
const char *tc_program_rule_name(const TcProgram *program, uint32_t rule);
TcTerms *tc_program_terms(TcProgram *program);
bool tc_program_set_cancellation(TcProgram *program, TcCancellation equation);
bool tc_program_has_contexts(const TcProgram *program);
/* Collection carriers affect matching but do not add contextual steps. */
bool tc_program_has_contextual_actions(const TcProgram *program);
bool tc_program_has_binding(const TcProgram *program);
bool tc_program_needs_general_matching(const TcProgram *program);

/* ---- Join plans ------------------------------------------------------------
 * How each rule is run, decided once for the program (tcalc_plan.c): for each
 * rule a plan entering by each of its patterns (the run by delta's
 * semi-naive split) and one of no entry, and the indexes the plans' probes
 * read.  Plain words, in terms of the program's terms and its rules'
 * positions (patterns: the takes, then the reads), for any backend to read:
 *
 *   [0] the rules planned R   [1] the offset of the indexes
 *   [2 .. 2+R) each rule's offset, 0 for a rule equal to an earlier one up
 *              to renaming (planned there)
 *   rule:    its plans E (its patterns + 1), E plan offsets (plan e < E - 1
 *            enters by pattern e; plan E - 1 has no entry), then a probe
 *            offset per check (0: an equation or a guard)
 *   plan:    its ops n, then n ops of four words: the op, then its operands
 *   probe:   the term probed; its relation (head symbol, length; head
 *            TC_PLAN_OPEN: no fixed relation, read off the term when it is
 *            met); its index (TC_PLAN_NONE: the relation's atoms); its level
 *            L; then TC_PLAN_KEYS words, the first L the terms the index's
 *            first L paths are keyed by
 *   indexes: their number I, I offsets, then each index: its relation (head,
 *            length), its paths m, the offset of its domain (0: none), its
 *            levels (bit l - 1 for each l whose first l keys a probe reads
 *            it by; bit m - 1 always), the m paths in order (a path: argument | (item + 1) << 10 | (item of
 *            the item + 1) << 20); a domain: its keys d, then d keys, sorted:
 *            the index keeps only the atoms holding one of them at its first
 *            path, the only keys its probes read it by there
 *
 * The ops, and their operands:
 *   PROBE p r    the atoms pattern p can meet, by probe r: its relation's atoms
 *                whose terms at the index's first L paths are the probe's
 *                keys, walked when it runs
 *   UNIFY p      pattern p equal to the atom met (after each PROBE of p)
 *   CHECK c      check c (an equation or a guard), its locals that patterns
 *                bind bound here
 *   ABSENT c r   check c (an absence, a count or a predicate query),
 *                placed as a check, its atoms read by probe r
 *   TELL e       the rule's equation e
 *   TAKE p       the atom pattern p met leaves
 *   MAKE m       made atom m arrives
 * A check placed at a step is decided there when the rule tells nothing and
 * the store holds fixed terms (the values it reads are then fixed); else
 * after the matching, where the protocol tc_fire asks the checks. */
enum { TC_PLAN_PROBE, TC_PLAN_UNIFY, TC_PLAN_CHECK, TC_PLAN_ABSENT, TC_PLAN_TELL, TC_PLAN_TAKE, TC_PLAN_MAKE };
#define TC_PLAN_KEYS 8u            /* the most paths an index orders */
#define TC_PLAN_OPEN UINT32_MAX    /* a probe of no fixed relation */
#define TC_PLAN_NONE UINT32_MAX    /* a probe of no index: its relation's atoms */

/* The program's plans, chosen when the program is first explored or asked
 * for here, and again when rules were added since: *words words owned by the
 * program, valid until it changes.  No words when memory ran out. */
const uint32_t *tc_program_plans(TcProgram *program, size_t *words);

/* ---- The interpretation of a run ------------------------------------------
 * tcalc is a moving target: a family of transform steps that differ in a few
 * choices (a bag or a set store; how many matches one step commits; checks
 * asked before or after the firing's own tells; rules beside the store or held
 * in it; one store or several worlds), of which each implementation is one
 * point.  An interpretation names the point a run is computed at.  This core
 * reaches the points where rules sit beside one store: what one step commits is
 * a discipline over bags of matches (the members of RuleSyntax/JointFirings);
 * whether the checks see the firing's own tells; whether the store is a
 * multiset or a set; and what counts as one match.  The axes and their
 * meanings are declared once, in tcalc_axes.data:
 *   TcStep:    ONE ROUND SYNCHRONOUS BAG EVERY MAXIMAL UNIQUE
 *   TcAsk:     AFTER_TELLS (Core.lean) BEFORE_TELLS
 *   TcStore:   MULTISET (Core.lean) SET
 *   TcMatches: SYMMETRIC KEYS (JointFirings)
 * Every axis is chosen explicitly; nothing has a hidden default.  The count of
 * matches decides every and unique only: two matches that differ by which of
 * two identical patterns took which occurrence are one match up to symmetry,
 * two keys. */
#include "tcalc_axes_enums.generated.h"
#include "../../src/generated/runner_axes.generated.h"

/* ---- Another decider of firings (backend x86-flat) -------------------------
 * A flat firing is packed as flat_fire takes it: the selected atoms, four words
 * each (term ids, unused words 0), each premise the offset of its atom among
 * them; the rule's constants, which follow the premises as if one more atom;
 * guards, each two (atom, item) selections packed into bytes as
 * atom | item << 8 | atom' << 16 | item' << 24, which must be equal words;
 * and make entries, each a selection atom | item << 8 whose word is copied
 * out.  A decider returns 1 with nmakes words in out, 0 when a guard fails, or
 * 2 when it does not take the descriptor. */
typedef uint64_t (*TcFlatDecider)(const uint32_t *source, size_t source_words,
                                  const uint32_t *premises, size_t npremises,
                                  const uint32_t *constants, size_t nconstants,
                                  const uint32_t *guards, size_t nguards,
                                  const uint32_t *makes, size_t nmakes, uint32_t *out);

/* Whether a flat decider can decide every firing of the program under step
 * one: its atoms are ground expressions of one to four items; each rule's
 * patterns and made atoms are such expressions whose items are ground terms or
 * the rule's locals, every local of a made atom occurring in a pattern; no rule
 * tells or checks; at most 24 patterns, 32 constants, 32 guards and 32 made
 * words a rule.  Otherwise the first reason it cannot is written to `why`. */
bool tc_program_flat(const TcProgram *program, char *why, size_t why_size);

/* Not part of the interpretation: the output is the same either way.  The
 * exploration's shortcuts are the second order of an independent pair of
 * firings looked up rather than fired (tcalc_core.c, section 5), and under
 * step every over a set store, for a program that only reads and makes run in
 * one store, a step that meets only the matches reading an atom the step before
 * added (tcalc_delta.c).  Firing every match, and meeting every match, is the
 * reference.  Checked computes both and compares them
 * (tc_outcomes_shortcuts_disagreed), and computes every successor also in
 * full: every atom listed, resolved and put in canonical form, compared with
 * the successor the shared store reaches by changing only the atoms that left
 * and arrived.  Sampled takes the shortcuts and compares as checked does at
 * the first observation of each kind (TcShortcutPoint) and then at every n-th
 * of a run, n the interpretation's shortcut_period; the outcomes are the full
 * computation's wherever it ran. */
typedef enum {
    TC_SHORTCUTS_TAKEN,
    TC_SHORTCUTS_NONE,
    TC_SHORTCUTS_CHECKED,
    TC_SHORTCUTS_SAMPLED,
} TcShortcuts;

/* The observations a comparison of shortcuts makes: a successor looked up (the
 * second order of an independent pair) against the one computed; a successor
 * state built by changing the atoms that left and arrived against the one
 * built in full; a step by delta against the step meeting every match. */
typedef enum {
    TC_SHORTCUT_SUCCESSOR,
    TC_SHORTCUT_STATE,
    TC_SHORTCUT_DELTA_STEP,
    TC_SHORTCUT_POINTS
} TcShortcutPoint;

/* Not part of the interpretation either: where the atoms of fixed terms of
 * the state being expanded are read.  The exploration's states, their
 * canonical forms and the steps among them are its own (tcalc_store.c); a
 * view store holds the atoms of fixed terms of the state the exploration
 * expands (tcalc_space.c: a native CeTTa space, read through its own
 * indexes).  The explorer moves it to each state it expands; each probe of
 * the rules' plans over that state then reads, from the view store, the
 * atoms of the probe's relation whose fixed terms at the paths the probe's
 * index keys are its keys, exactly the atoms its own maps would offer, which
 * it puts in canonical order itself.  Its atoms with unknowns, and the atoms
 * present partway through a round (section 6), are read from its own maps.
 * The run by delta and the decider of backend x86-flat read their own
 * stores (tc_explore_by_delta), and the resident batch is not run.  With
 * shortcuts checked each probe is also answered by the explorer's own maps,
 * and a disagreement is reported as a shortcut's. */
typedef struct TcViewOps {
    void *store;
    /* Make the store hold exactly the N atoms ATOM (fixed terms of T, each
     * once), the i-th COPIES[i] times.  False when it could not: it then
     * holds what its writes committed, and is not read until a move
     * succeeds. */
    bool (*move)(void *store, const TcTerms *t, const TcTerm *atom, const uint32_t *copies,
                 size_t n);
    /* The atoms the store holds of the relation (HEAD, LENGTH), or with
     * EVERY of any relation, whose fixed term at PATH[l] is KEY[l] for each
     * l < KEYS (a path as the plans write one, tcalc_core.h; a relation as
     * place_of_atom reads one: an atom with no symbol at its head is of
     * HEAD 0), each once, written to ATOM with its copies in COPIES, which
     * have room for CAP, their number in *COUNT.  When there are more than
     * CAP, nothing is written: the explorer asks again with room.  False
     * when the store cannot answer. */
    bool (*probe)(void *store, const TcTerms *t, bool every, TcTerm head, uint32_t length,
                  const uint32_t *path, const TcTerm *key, uint32_t keys, TcTerm *atom,
                  uint32_t *copies, size_t cap, size_t *count);
} TcViewOps;

typedef struct {
    TcStep step;
    TcAsk ask;
    TcStore store;
    TcMatches matches;
    uint64_t budget;        /* units of work: states expanded, bags examined,
                               orders tried; never exceeded                   */
    uint64_t again;         /* so many of them at most for the second search of
                               a question that first answers have left open    */
    const uint32_t *region; /* every: the rules it ranges over                 */
    uint32_t regions;       /* 0: every rule of the program                    */
    TcBackend backend;      /* x86-flat: `flat` decides each firing, under step
                               one, of a program tc_program_flat accepts      */
    TcFlatDecider flat;
    TcObserve observe;      /* run: the outcomes are instead the states of one
                               run, in order, its steps chosen by the
                               schedule; final: only the last state reached on
                               that same run (with the same states count, work,
                               finished, and cyclic flags); the run ends with
                               no step, at a state it has been in (cyclic), or
                               when the budget is spent                       */
    RunSchedule schedule;   /* the runner's, shared with rho (lib/runner_axes
                               .data).  Each step of a run takes, of its
                               successors in a structural order of states (atoms
                               compared as terms, never by identity): canonical,
                               the first; rotating, the n-th at the n-th step,
                               counted round                                  */
    TcShortcuts shortcuts;  /* not an axis: how successors are found          */
    uint32_t shortcut_period;   /* shortcuts sampled: compared at one
                               observation in this many (0 or 1: each)        */
    const TcViewOps *view;  /* not an axis: the store the state expanded is
                               read from (above); NULL: the explorer's own
                               maps                                           */
    TcInternalPolicy internal; /* conversions at recursive premise boundaries */
    TcTerm presentations; /* ordered choices in this interpretation's term arena */
    const struct TcConditions *conditions; /* borrowed for this exploration */
    TcTerm first;          /* outcomes only: stop at a terminal singleton
                               with this symbol as head. Zero lists all.
                               A hit never asserts exhaustive search. */
    bool shortest;         /* select by breadth first, finite witnesses before longer branches */
    bool record_steps;     /* keep choices to the selected singleton */
    bool keep_outcomes;    /* continue breadth-first enumeration after recording a selection */
    bool extend_steps;     /* enumerate the admitted members following the given prefix */
    TcTerm replay_steps;   /* (steps (index "label" [member]) ...) from the initial state */
} TcInterpretation;

/* ---- Outcomes ------------------------------------------------------------
 * An outcome is a state in which no step is admitted.  States are taken up to
 * the identities of their occurrences and the names of their unknowns, so two
 * outcomes are different states.  Atoms are listed in a canonical order, which
 * is an order of printing and nothing else: an outcome is a bag. */

typedef struct TcOutcomes TcOutcomes;

TcOutcomes *tc_explore(TcProgram *program, const TcInterpretation *how);
/* Keep the ordinary breadth-first runner between expansions. The program,
 * terms and interpretation resources belong to the caller for the entire
 * search. A visit returns true while further work remains. The borrowed
 * observation gives cumulative work, reached states and terminal counts.
 * Its final verdict is available only after a visit returns false. */
typedef struct TcExploration TcExploration;
/* A probe visit advances at most one plan operation. Decisions and the
 * publication of a completed expansion remain atomic to this observer. */
/* With a supplied state enumerate its immediate successors only. The
 * state must use the program's term arena and live through release. */
TcExploration *tc_exploration_open(TcProgram *program, const TcInterpretation *how, bool single_probe,
                                    const TcProgram *state);
bool tc_exploration_visit(TcExploration *search);
const TcOutcomes *tc_exploration_view(const TcExploration *search);
/* Release the owned fields. The caller frees the enclosing allocation
 * before releasing the program and the borrowed term arena. */
void tc_exploration_release(TcExploration *search);
/* Whether tc_explore runs the interpretation in one store, by delta (step
 * every over a set store, of a program that propagates, from atoms of fixed
 * terms; tcalc_core.c, section 7), rather than state by state. */
bool tc_explore_by_delta(TcProgram *program, const TcInterpretation *how);
/* One step instead of an exploration: the states that one step of the
 * interpretation's discipline reaches from the state `atoms` (atoms of the
 * program's terms, with unknowns of that state), each once, read with the
 * accessors below in place of outcomes.  None: the state is quiescent; under
 * unique an ambiguous state is listed by tc_ambiguous_atoms instead.  A set
 * store's firing that changes nothing is no step.  `observe` is not read.
 * NULL when an atom mentions a local or memory ran out. */
TcOutcomes *tc_successors(TcProgram *program, const TcInterpretation *how,
                          const TcTerm *atoms, size_t n);
/* Whether the state `atoms` is quiescent under the interpretation: no step of
 * its discipline is admitted there (under unique, an ambiguous state has no
 * step either).  1 or 0; -1 when an atom mentions a local or memory ran out. */
int tc_quiescent(TcProgram *program, const TcInterpretation *how,
                 const TcTerm *atoms, size_t n);
/* The canonical key of a state: its atoms (terms of `terms`, with unknowns of
 * the state) in canonical order, unknowns renamed in order of first appearance,
 * and under a set store each atom once.  Two states with one key are one state,
 * and so are their atoms' meanings; the exploration compares states by it.
 * A new array of *count atoms, to be freed by the caller; NULL when memory ran
 * out (or an atom mentions a local). */
TcTerm *tc_canonical_key(TcTerms *terms, const TcTerm *atoms, size_t n, TcStore store,
                         size_t *count);
void tc_outcomes_free(TcOutcomes *outcomes);

size_t tc_outcomes_count(const TcOutcomes *outcomes);
/* Nonzero only after a selected ground outcome was reached and its
 * choices recorded, or all the supplied choices checked exactly. */
TcTerm tc_outcomes_steps(const TcOutcomes *outcomes);
/* A selected edge or a terminal condition contradicts the supplied
 * choices. Running out of work is never evidence of a mismatch. */
bool tc_outcomes_invalid_steps(const TcOutcomes *outcomes);
const TcTerm *tc_outcome_atoms(const TcOutcomes *outcomes, size_t i, size_t *atoms);
/* Optional edits in chronological order for a ground run. All edits for
 * outcome i take effect together on outcome i-1. Amount is a signed
 * multiplicity. NULL means use tc_outcome_atoms for the complete lists.
 * This view borrows the same lifetime as those lists. */
typedef struct {
    size_t outcome;
    TcTerm atom;
    int32_t amount;
} TcRunEdit;

const TcRunEdit *tc_outcome_edits(const TcOutcomes *outcomes, size_t *count);
/* unique: states at which more than one match was admitted; each is listed
 * with the number of matches, and its successors were not explored. */
size_t tc_outcomes_ambiguous(const TcOutcomes *outcomes);
const TcTerm *tc_ambiguous_atoms(const TcOutcomes *outcomes, size_t i, size_t *atoms,
                                 size_t *matches);
/* False when the budget ran out: the outcomes listed are then a part. */
bool tc_outcomes_finished(const TcOutcomes *outcomes);
uint64_t tc_outcomes_states(const TcOutcomes *outcomes);
uint64_t tc_outcomes_work(const TcOutcomes *outcomes);
/* The work an exploration did, counted, for gates of its growth (not part of
 * the interpretation or the output; they read counts, not time): the
 * unifications asked, the atoms a pattern was unified with while matching,
 * the matches decided, the atoms held at the end (the entries of the maps of
 * atoms the states share, or of the one store of a run by delta,
 * tcalc_delta.c, and the atoms with unknowns each state keeps), the rule
 * patterns a matching started from, and the work of deciding whether two
 * states are one (map nodes compared, and atoms with unknowns hashed and
 * compared). */
uint64_t tc_outcomes_unifications(const TcOutcomes *outcomes);
uint64_t tc_outcomes_atoms_met(const TcOutcomes *outcomes);
uint64_t tc_outcomes_matches(const TcOutcomes *outcomes);
uint64_t tc_outcomes_atoms_stored(const TcOutcomes *outcomes);
uint64_t tc_outcomes_patterns_tried(const TcOutcomes *outcomes);
uint64_t tc_outcomes_identity_work(const TcOutcomes *outcomes);
/* The indexes the run kept: the indexes of the rules' plans that some probe
 * read (each kept as atoms arrive), for gates of their sharing. */
uint64_t tc_outcomes_indexes(const TcOutcomes *outcomes);
/* The probes of the rules' plans over states, those the view store answered
 * (TcViewOps) and those the explorer's own maps answered, for the evidence of
 * which store a run read (not part of the output). */
uint64_t tc_outcomes_view_probes(const TcOutcomes *outcomes);
uint64_t tc_outcomes_own_probes(const TcOutcomes *outcomes);
/* False when memory ran out; the outcomes are then incomplete as well. */
bool tc_outcomes_complete_memory(const TcOutcomes *outcomes);
/* True when the steps found among the states reached contain a cycle: some run
 * never ends.  (In a set store a firing that changes nothing is no step.) */
bool tc_outcomes_cyclic(const TcOutcomes *outcomes);
/* backend x86-flat: true when the decider gave no verdict on a firing (or the
 * interpretation was not one it decides); the outcomes are then incomplete. */
bool tc_outcomes_decider_failed(const TcOutcomes *outcomes);
/* Shortcuts checked or sampled: true when a shortcut found a successor other
 * than the full computation's (the outcomes are the full computation's), or
 * the full computation of a successor compared ran out of memory. */
bool tc_outcomes_shortcuts_disagreed(const TcOutcomes *outcomes);
/* Shortcuts checked or sampled: at each kind of observation, the comparisons
 * that agreed, that disagreed, and that were not made because the full
 * computation ran out of memory (never an agreement). */
uint64_t tc_outcomes_shortcuts_agreed(const TcOutcomes *outcomes, TcShortcutPoint point);
uint64_t tc_outcomes_shortcuts_disagreements(const TcOutcomes *outcomes, TcShortcutPoint point);
uint64_t tc_outcomes_shortcuts_uncovered(const TcOutcomes *outcomes, TcShortcutPoint point);

/* ---- A firing decided over a host's store ----------------------------------
 * The seam agreed with transform's owner (header v2, sha256 92d8e0b0...):
 *   - the host (transform) proposes a selection with its own cursors and query
 *     engine, lowers its notation to a tcalc rule (differences named, never
 *     conformed), and commits through its own hooks under its dialect's
 *     multiplicity policy;
 *   - tcalc decides the selection by the protocol tc_fire (Fire.module: mark
 *     the trail; tells and checks in the ask axis's order; admit, or discard),
 *     reading the store only through TcStoreOps.
 * Nothing copies a store: an atom is imported into tcalc's terms only when it is
 * selected or when a check (absent, count, query) meets it.
 *
 * The decision is per firing: no knowledge persists from one tc_decide to the
 * next.  Bindings the host already holds are in the lowered terms of the rule,
 * never discarded.  The host names this in its interpretation metadata;
 * TcInterpretation has no field for it. */

/* An occurrence, the host adapter's own handle: it names one presence of an
 * atom in the store and the pinned view it was read in, never a bare index
 * whose meaning depends on a later view.  Distinct occurrences are distinct
 * presences, whatever their terms. */
typedef uint64_t TcOccurrence;

/* The decision in progress, tcalc's. */
typedef struct TcDecideScope TcDecideScope;

/* A fresh unknown of the decision in progress.  The adapter makes every
 * imported atom's variables with it: a held schema's anew at each import, a
 * variable shared between atoms once per decision (through the adapter's own
 * map), so imported unknowns never collide with the rule's own variables.
 * 0 when memory runs out. */
TcTerm tc_decide_unknown(TcDecideScope *scope);

typedef enum {
    TC_STORE_READY = 1,        /* next: an occurrence; open, import: done */
    TC_STORE_END = 0,          /* next: no more occurrences */
    TC_STORE_INVALIDATED = -1, /* the pinned view is no longer valid; never read as END */
    TC_STORE_INTERRUPTED = -2, /* cancelled by the host (fuel, interruption) */
    TC_STORE_NO_MEMORY = -3
} TcStoreStatus;

typedef enum {
    TC_COMMIT_DONE = 1,
    TC_COMMIT_REFUSED = 0,      /* the host's policy refused it; the store is unchanged */
    TC_COMMIT_HOST_ERROR = -1,  /* failed after host effects may have happened: no retry,
                                   no fallback; the host keeps its own error payload */
    TC_COMMIT_INTERRUPTED = -2, /* cancelled; same rule as HOST_ERROR once effects began */
    TC_COMMIT_NO_MEMORY = -3    /* before any effect: the store is unchanged */
} TcCommitStatus;

/* During a decision T's table is lent to it: the TcTerms each callback below
 * receives is the decision's active table, not the T the caller passed.  A
 * callback reads and writes terms through the table it is given; T holds the
 * table again, with every term made meanwhile, when tc_decide returns. */
typedef struct TcStoreOps {
    void *store;
    /* The occurrences that may meet PATTERN (a term of T, unknowns allowed); a
     * superset is fine, tcalc unifies.  The host's read view is pinned from
     * open to close.  TC_STORE_READY and *CURSOR on success. */
    TcStoreStatus (*open)(void *store, const TcTerms *t, TcTerm pattern, void **cursor);
    /* TC_STORE_READY and the next occurrence, TC_STORE_END, or a failure, which
     * ends the decision without effects (exhaustion never hides it). */
    TcStoreStatus (*next)(void *cursor, TcOccurrence *occurrence);
    void (*close)(void *cursor);
    /* The occurrence's atom, imported into T with unknowns from SCOPE. */
    TcStoreStatus (*import)(void *store, TcDecideScope *scope, TcTerms *t,
                            TcOccurrence occurrence, TcTerm *atom);
    /* Commit one admitted firing: TAKEN (distinct) removed, MADE (terms of T)
     * added, in the host's order (publications before removals) and under the
     * host's multiplicity policy.  Host mutation is sequential: there is no
     * rollback after an effect, and tcalc never retries. */
    TcCommitStatus (*commit)(void *store, const TcTerms *t, const TcOccurrence *taken, size_t ntaken,
                             const TcTerm *made, size_t nmade);
    /* Optional (NULL for none): asked before each unit of work (an atom a check
     * examines, a selected atom unified); 0 cancels, and the decision ends
     * INTERRUPTED, before any effect. */
    int (*spend)(void *store, uint64_t units);
    /* Optional (NULL: an occurrence is one copy), read by tc_find_firings: the
     * copies of the atom an occurrence names, its cursors listing each atom
     * once.  A take may then select an atom as often as it has copies left, a
     * read an atom that has a copy no take holds, and a count counts copies; a
     * commit's taken list names an occurrence once for each copy taken. */
    uint64_t (*copies)(void *store, TcOccurrence occurrence);
} TcStoreOps;

typedef enum {
    TC_DECIDED_ADMITTED,      /* committed: TC_COMMIT_DONE */
    TC_DECIDED_DECLINED,      /* the protocol declined: not enabled, unsolvable, or a check failed */
    TC_DECIDED_STORE_REFUSED, /* admitted by tcalc, refused by the host's policy; no effect */
    TC_DECIDED_INVALIDATED,   /* a cursor's view was invalidated before any effect */
    TC_DECIDED_INTERRUPTED,   /* cancelled: before any effect, or reported by commit */
    TC_DECIDED_HOST_ERROR,    /* the commit failed after effects may have happened: no
                                 retry, no fallback, the host's payload stands */
    TC_DECIDED_NO_MEMORY      /* before any effect */
} TcDecision;

/* One visit of an exploration opened for a shortest=HEAD,record=steps
 * selection. It ends with its first answer and the steps to it. An admitted
 * advance with no word has more states to expand. */
TcDecision tc_selection_next(TcExploration *search, uint64_t *remaining, TcTerm *steps);

typedef enum {
    TC_PROOF_ENDPOINTS,    /* one proof per value at the requested sort */
    TC_PROOF_OUTGOING,     /* one proof per pair of target sort and value */
    TC_PROOF_DERIVATIONS,  /* every distinct rewrite witness, at every target sort */
    TC_PROOF_WITNESSES,    /* distinct witnesses between the requested endpoints */
    TC_PROOF_REPRESENTATIVES /* one conversion claim per value of the source sort */
} TcProofObservation;

static inline bool tc_observe_proofs(TcProofObservation observation) {
    return observation == TC_PROOF_DERIVATIONS || observation == TC_PROOF_WITNESSES;
}

static inline bool tc_observe_sorts(TcProofObservation observation) {
    return observation == TC_PROOF_DERIVATIONS || observation == TC_PROOF_OUTGOING;
}

/* A compatible observation may inspect any well-formed place. A
 * premise of an authored rule always uses the language's own frames. */
typedef enum {
    TC_DECLARED_PLACES,
    TC_COMPATIBLE_PLACES
} TcPlaces;

typedef struct {
    TcTerm sort, source, target;   /* target zero observes checked successors when step is set */
    bool step, readback, path;
    TcTerm witness;
    TcTerm target_sort;   /* zero means the input sort */
    TcProofObservation observation;
    TcPlaces places;
    TcSpelling source_names, target_names;
    TcTerm avoiding;  /* optional typed states omitted from top-level discovery only */
} TcGoal;

static inline bool tc_goal_listing(TcGoal goal) {
    return (goal.step && !goal.target) || goal.observation == TC_PROOF_WITNESSES ||
           goal.observation == TC_PROOF_REPRESENTATIVES;
}

static inline bool tc_lists_claims(TcGoal goal) {
    return goal.path || tc_observe_sorts(goal.observation) || goal.observation == TC_PROOF_WITNESSES ||
           goal.observation == TC_PROOF_REPRESENTATIVES;
}

TcDecision tc_prove(TcProgram *program, const TcInterpretation *how, TcGoal goal,
                    uint64_t *remaining, FILE *out);

TcDecision tc_program_add_collection_law(TcProgram *program, TcCollectionLaw law);
TcDecision tc_program_add_context_port(TcProgram *program, TcContextPort port);
TcDecision tc_program_add_constructor(TcProgram *program, TcConstructor constructor);
/* One that the program does not declare yet, or DECLINED. Terms that were
 * formed without it stay formed, and what is remembered of them stays. */
TcDecision tc_program_extend(TcProgram *program, TcConstructor constructor);
/* Take the last constructor back. */
void tc_program_withdraw(TcProgram *program);
TcDecision tc_program_add_relation_table(TcProgram *program, TcTerm table);
TcDecision tc_program_check_relation_tables(TcProgram *program);
TcDecision tc_program_check_value_laws(const TcProgram *program);
TcDecision tc_program_add_norm_cancel(TcProgram *program, TcNormCancel law);
TcDecision tc_program_add_norm_carrier(TcProgram *program, TcNormCarrier law);
TcDecision tc_program_check_normals(TcProgram *program, TcStore store, char *why, size_t why_size);
TcDecision tc_program_check_query_pattern(const TcProgram *program, TcTerm pattern, char *why, size_t why_size);
bool tc_program_has_normals(const TcProgram *program);

/* Decide RULE of P at SELECTED (one occurrence per take and read pattern, in
 * the rule's order) under HOW, by tc_fire as one match (the step is one):
 * open the rule apart, import the selected atoms, unify, tell, check at every
 * solution (absence, counts and predicate queries read the store through
 * OPS), then commit through OPS or discard.  Takes must be distinct
 * occurrences and a read is never a taken one, or the selection is not
 * enabled (DECLINED).
 *
 * P's terms are T: P was built in T, and T also receives the imported atoms
 * and the atoms made.  On TC_DECIDED_ADMITTED, *MADE and *NMADE give the atoms
 * made, terms of T in a buffer T owns, valid until the next tc_decide with T
 * or until T is released.  ADMITTED commits; HOST_ERROR, and INTERRUPTED
 * reported by the commit, may have changed the store; every other outcome
 * leaves it unchanged. */
TcDecision tc_decide(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                     const TcStoreOps *ops, const TcOccurrence *selected, size_t nselected,
                     TcTerms *t, const TcTerm **made, size_t *nmade);

/* Find the first admitted selection of a rule. Patterns are searched in
 * take/read order and occurrences in cursor order. A non-null FIRST fixes
 * the occurrence for the first pattern. COMMIT runs after the search closes
 * its cursors. */
TcDecision tc_find_firing(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                          const TcStoreOps *ops, const TcOccurrence *first);

/* The same search with space for the selected occurrences supplied by
 * the caller. On entry to commit, SELECTED contains every take followed
 * by every read in port order. Only that callback and an admitted return
 * may inspect the selection. The array never owns the store's atoms. */
TcDecision tc_find_firing_selected(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                   const TcStoreOps *ops, const TcOccurrence *first,
                                   TcOccurrence *selected, size_t count);

/* The optional stream receives the selected take and read occurrences and
 * the solver's local and unknown slots on admission. Writing the witness
 * does not resolve terms or change the decision. */
TcDecision tc_find_firing_traced(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                 const TcStoreOps *ops, const TcOccurrence *first, FILE *trace);

/* Every admitted selection of a rule, each committed through OPS when the
 * search meets it, in tc_find_firing's order; the search goes on after each
 * commit, so the host's store must read the same until it ends (a host that
 * explores records the firing and leaves its store as it was).  A step is
 * one match and a state a bag of terms: at each pattern one copy of each atom
 * term is tried, the first of the copies a cursor lists one after another.
 * A rule equal to an earlier one up to renaming has its firings met there.
 * *COUNT: the selections committed.  ADMITTED when the search ended having
 * committed some, DECLINED when it ended with none; any other decision is
 * the failure that ended it. */
TcDecision tc_find_firings(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                           const TcStoreOps *ops, uint64_t *count);
/* Charge the supplied allowance for semantic solver work within this scan. */
TcDecision tc_find_firings_budgeted(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                    const TcStoreOps *ops, uint64_t *count, uint64_t *remaining);

#endif
