/* tcalc_syntax.h - the reader of .tcalc programs.
 *
 * A program is a sequence of S-expressions in MeTTa's lexical conventions
 * (';' starts a comment).  The forms whose head is one of the reserved words
 * below are declarations; every other top-level form is an atom of the initial
 * state, exactly as in a MeTTa file.
 *
 *   (tcalc 0.1)            the version of the calculus the program is written for
 *   (step one)             one round synchronous bag every maximal unique
 *   (ask after-tells)      or before-tells
 *   (store multiset)       or set
 *   (matches symmetric)    or keys
 *   (backend c)            or x86-flat
 *   (observe outcomes)     or run
 *   (schedule canonical)   run: how its steps are chosen
 *   (budget N)             units of work for the exploration
 *   (region NAME ...)      every and unique: the rules they range over
 *   (rule NAME CLAUSE ...) a rule; its clauses, each any number of times:
 *        (take P ...) (read P ...) (make P ...)
 *        (tell (= A B) ...)  (absent P)  (count N P)  (query P)
 *        (check C ...), each C an equation (= A B) or a guard (/= A B), (< A B),
 *        (<= A B); an operand of < and <= may be a sum (+ A B).  A guard reads
 *        only variables of the rule's take and read patterns (tcalc_core.h).
 *   (put T)                an atom whose head is a reserved word
 *   (native-binder lam)    spelling for an abstraction, also written (x. T)
 *   (rewrite NAME P ~> Q) one take-and-make rule at the selected place
 *   (equation NAME (at SORT P = Q) ...) typed equations at a place
 *   A rule's endpoint sorts can use its variables. Formation checks each
 *   sort in the selected rule instance, with the same substitution as P and Q.
 *   (telescope HEAD TYPE) constructor formation. Each (Pi SORT (x. REST))
 *        checks the next field and binds it in REST. The final (result SORT)
 *        gives the formed constructor its sort.
 *   (congruence HEAD PORT SORT [body]) typed structural equality at a port
 *   (prove SORT P = Q) or (prove SORT P ~> Q) search for a finite witness
 *   (context HEAD PORT [body])   congruence at a port, optionally into its binder body
 *   (mode J (in ...) (out ...))   ports of an interpreted judgment
 *   (infer NAME PREMISE ... --- CONCLUSION)
 *   (query J INPUT ...)    return the ordered evidenced answers of a judgment
 * A premise can call a declared judgment, introduce a fresh name, extend or
 * reset its assumption context, or check a condition in that context.
 *
 * Each declaration is made at most once, and rule names are distinct.  In a
 * rule, $name is one of the rule's own unknowns.  In an atom, $name is an unknown
 * of the initial state, shared by the atoms that mention it. */
#ifndef CETTA_TCALC_SYNTAX_H
#define CETTA_TCALC_SYNTAX_H

#include "tcalc_core.h"

typedef struct TcJudgments TcJudgments;

/* Scope and the choice of allowed positions qualify every observation. */
void tc_print_goal_status(FILE *out, TcGoal goal, bool conditional, bool canonical,
                          const char *answer, uint64_t used);

/* A host supplies one entry view and receives an admitted replacement.
 * `size` counts distinct occurrence handles, and `copies` gives their counts. */
typedef struct {
    TcStoreOps ops;
    size_t (*size)(void *store);
    uint64_t (*revision)(void *store);
    /* At one revision, repeated imports and copy counts are pure and
     * independent of the client. False preserves callback-by-callback reads. */
    bool stable_imports;
} TcJudgmentStore;

typedef struct {
    bool has_version, has_step, has_ask, has_store, has_matches, has_backend, has_observe,
        has_schedule, has_budget, has_region;
    char version[32];
    TcStep step;
    TcAsk ask;
    TcStore store;
    TcMatches matches;
    TcBackend backend;
    TcObserve observe;
    RunSchedule schedule;
    uint64_t budget;
    uint32_t *region;   /* rule indices; owned, free() it */
    uint32_t regions;
    TcJudgments *judgments;
    TcGoal goal;
    TcTerm proof_claim;
    TcTerm proof_assumptions;
    TcTerm proof_suggestions;
    size_t proof_rank;   /* a finite observation of the proof family */
    TcTerm presentations;
    bool check_proof, shared_proof_reading, proof_occurrences, proof_selections;
    TcTerm proof_constructors;
} TcDeclarations;

typedef struct {
    size_t line, column;   /* 1-based position of the offending form */
    char message[200];
} TcSyntaxError;

/* Reads a program.  NULL on a syntax error (described in *error) or when memory
 * runs out (error->line is then 0). */
TcProgram *tc_read_program(TcTerms *terms, const char *text, size_t length,
                           TcDeclarations *declarations, TcSyntaxError *error);
/* Compare declarations in one term arena, using alpha-normalized locals
 * for each contextual rule while retaining each occurrence and its label. */
TcProgram *tc_read_program_for_rule_comparison(TcTerms *terms, const char *text, size_t length,
                                               TcDeclarations *declarations, TcSyntaxError *error);
void tc_judgments_free(TcJudgments *judgments);
int tc_judgments_run(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how, FILE *out, FILE *err);
int tc_judgments_run_on(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how,
                        const TcJudgmentStore *host, FILE *out, FILE *err);

typedef struct TcJudgmentRead TcJudgmentRead;
typedef enum {
    TC_JUDGMENT_READ_PAUSED,
    TC_JUDGMENT_READ_FINISHED,
    TC_JUDGMENT_READ_INVALIDATED,
    TC_JUDGMENT_READ_FAILED
} TcJudgmentReadStatus;

/* A parsed read-only query over a captured host revision. The declarations,
 * program and host store stay alive until close. The store supplies a new
 * revision for every change. Query is a zero-based index in the parsed sequence. The cursor owns its opened scopes,
 * retained candidates and evidence. Advance offers frontier turns and
 * reports the actual source work spent from the interpretation's budget.
 * The terminal report can be written once, using the usual query notation. */
TcJudgmentRead *tc_judgment_read_open(TcJudgments *judgments, TcProgram *program,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     size_t query);
TcJudgmentReadStatus tc_judgment_read_advance(TcJudgmentRead *read, size_t turns, size_t *work_used);
/* A closed derive request over an already parsed judgment. Terms belong
 * to the program's arena. Spellings, when supplied, label the argument
 * tuple in declaration order. The cursor has the same lifetime as above. */
typedef struct {
    const char *name;
    const TcTerm *arguments, *suggested;
    uint32_t count, suggestions;
    TcSpelling spellings;
    bool shared;
} TcJudgmentGoal;

TcJudgmentRead *tc_judgment_read_goal(TcJudgments *judgments, TcProgram *program,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     const TcJudgmentGoal *goal);
/* A finished query may have proved answers and still be incomplete.
 * Indices in the answer vector are zero-based. Evidence ordinals are
 * one-based and retain the full proof history, including equal replies. */
typedef enum {
    TC_JUDGMENT_ANSWERED, TC_JUDGMENT_REFUSED, TC_JUDGMENT_INCOMPLETE,
    TC_JUDGMENT_UNDECIDED, TC_JUDGMENT_FORMED
} TcJudgmentVerdict;

typedef struct {
    TcJudgmentVerdict verdict;
    size_t answers, evidence;
} TcJudgmentResult;

typedef struct {
    TcTerm arguments;
    size_t evidence;
} TcJudgmentAnswer;

/* Non-owning links into one finished proof history. Parents and source
 * occurrences use the same one-based addresses as the authored receipts. */
typedef struct {
    const size_t *parents;
    size_t parent_count;
    const TcOccurrence *reads;
    size_t read_count, absence_count;
    uint32_t first_name, fresh_count;
    bool assumed;
} TcJudgmentEvidence;

/* Readback borrows the program's term pool. Recheck live authority on each
 * observation, including after the last advance. No observation steps search. */
bool tc_judgment_read_current(const TcJudgmentRead *read);
bool tc_judgment_read_result(const TcJudgmentRead *read, TcJudgmentResult *result);
bool tc_judgment_read_answer(const TcJudgmentRead *read, size_t index, TcJudgmentAnswer *answer);
bool tc_judgment_read_evidence(const TcJudgmentRead *read, size_t ordinal, TcJudgmentEvidence *out);
/* Serialize just one rooted DAG. Parent and read ordinals have the
 * same meaning as in a parsed (derive ... (shared)) request. */
bool tc_judgment_write_answer(const TcJudgmentRead *read, size_t index, FILE *out);
bool tc_judgment_read_print(TcJudgmentRead *read, FILE *out);
void tc_judgment_read_close(TcJudgmentRead *read);

/* The spellings of the axes, shared by the reader, the CLI and the output. */
const char *tc_step_name(TcStep step);
const char *tc_ask_name(TcAsk ask);
const char *tc_store_name(TcStore store);
const char *tc_matches_name(TcMatches matches);
const char *tc_backend_name(TcBackend backend);
bool tc_backend_from_name(const char *name, size_t length, TcBackend *backend);
const char *tc_observe_name(TcObserve observe);
bool tc_observe_from_name(const char *name, size_t length, TcObserve *observe);
const char *tc_internal_name(TcInternalPolicy policy);
bool tc_internal_from_name(const char *name, size_t length, TcInternalPolicy *policy);
bool tc_step_from_name(const char *name, size_t length, TcStep *step);
bool tc_ask_from_name(const char *name, size_t length, TcAsk *ask);
bool tc_store_from_name(const char *name, size_t length, TcStore *store);
bool tc_matches_from_name(const char *name, size_t length, TcMatches *matches);

#endif
