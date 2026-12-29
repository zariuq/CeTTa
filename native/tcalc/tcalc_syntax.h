/* tcalc_syntax.h - the reader of .tcalc programs.
 *
 * A program uses S-expressions in MeTTa's lexical conventions. A single
 * (tcalc SECTION ...) separates roles by position. Its sections are
 * (space KIND ATOM ...), (transforms (NAME CLAUSE ...) ...), (theory DECL ...),
 * (policy OPTION ...) and (queries GOAL ...). Only the space supplies initial atoms.
 * In the flat form, declarations have the heads below and any other
 * top-level expression is an initial atom.
 *
 *   (step one)             one round synchronous bag every maximal unique
 *   (ask after-tells)      or before-tells
 *   (space multiset)       or set
 *   (matches symmetric)    or keys
 *   (backend c)            or x86-flat
 *   (observe outcomes)     or run
 *   (schedule canonical)   run: how its steps are chosen
 *   (budget N)             units of work for the exploration
 *   (region NAME ...)      every and unique: the rules they range over
 *   (transform NAME CLAUSE ...) a transform with any number of clauses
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

/* A change of a store: it took a copy from each handle in `taken`, which
 * names a handle once for each copy, and what it put has handles after all
 * others. A handle keeps its atom, also when no copy of it is left. */
typedef struct {
    uint64_t revision; /* after the change, another one than before */
    const TcOccurrence *taken;
    size_t ntaken;
} TcStoreChange;

/* A host supplies one entry view and receives an admitted replacement.
 * `size` counts distinct occurrence handles, and `copies` gives their counts,
 * which may be none. */
typedef struct {
    TcStoreOps ops;
    size_t (*size)(void *store);
    uint64_t (*revision)(void *store);
    /* Optional. The number by which a derivation cites the first copy at a
     * handle that has one. The next copies have the next numbers, and those of
     * a later handle are greater. An atom keeps its number while others come
     * and go. Without it the copies are counted from one, as they are now. */
    uint64_t (*number)(void *store, TcOccurrence handle);
    /* Optional, for a store with numbers. The change that followed an earlier
     * revision, to be read before the next call, or false when the store cannot
     * tell it. A reader follows the changes since it last read and keeps the
     * rest of what it has read; without them it reads every atom again. */
    bool (*change)(void *store, uint64_t revision, TcStoreChange *change);
    /* At one revision, repeated imports and copy counts are pure and
     * independent of the client. False preserves callback-by-callback reads. */
    bool stable_imports;
} TcJudgmentStore;

typedef struct {
    bool has_step, has_ask, has_store, has_matches, has_backend, has_observe,
        has_schedule, has_budget, has_region;
    TcStep step;
    TcAsk ask;
    TcStore store;
    TcMatches matches;
    TcBackend backend;
    TcObserve observe;
    RunSchedule schedule;
    uint64_t budget, again;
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

/* Run settings shared by the program reader and the notation adapters. */
bool tc_policy_option_name(const char *text, size_t length);

/* Reads a program.  NULL on a syntax error (described in *error) or when memory
 * runs out (error->line is then 0). */
TcProgram *tc_read_program(TcTerms *terms, const char *text, size_t length,
                           TcDeclarations *declarations, TcSyntaxError *error);
/* Only a session command can project its terminal states by head.
 * A put form still supplies the enclosed atom as ordinary data. */
TcProgram *tc_read_session_state(TcTerms *terms, const char *text, size_t length,
                                 TcDeclarations *declarations, TcSyntaxError *error, TcTerm *projection);
/* Compare declarations in one term arena, using alpha-normalized locals
 * for each contextual rule while retaining each occurrence and its label. */
TcProgram *tc_read_program_for_rule_comparison(TcTerms *terms, const char *text, size_t length,
                                               TcDeclarations *declarations, TcSyntaxError *error);
void tc_judgments_free(TcJudgments *judgments);
int tc_judgments_run(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how, FILE *out, FILE *err);
int tc_judgments_run_on(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how,
                        const TcJudgmentStore *host, FILE *out, FILE *err);
/* Open a query-file session and execute individual queries by index (used by
 * opt-in parallel-prefix wave execution for read-only query waves). */
struct TcJudgmentSession;
struct TcJudgmentSession *tc_judgments_open_queries(TcJudgments *judgments, TcProgram *program,
                                                    const TcInterpretation *how, FILE *out, FILE *err, int *status);
size_t tc_judgments_query_count(const TcJudgments *judgments);
bool tc_judgments_query_is_command(const TcJudgments *judgments, size_t index);
int tc_judgment_session_run_query(struct TcJudgmentSession *session, size_t index, FILE *out, FILE *err);
/* Writes for each inference and each question of a program with sorts whether the steps by it are checked. */
int tc_judgments_plans(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how, FILE *out, FILE *err);

/* A program that has been read and answers one operation after the other. It
 * keeps tables of terms, to which entries are only added, and lines. A line is
 * a sequent under a label, which later derivations cite as an inference
 *   (line LABEL VALUE ...)   with a value for each of its names and a step for
 *                            each of its hypotheses.
 * `given` takes a line as it stands, and questions are answered with it too.
 * `lemma` makes the last sequent of a checked derivation a line, which adds
 * nothing to what can be derived. So no question looks for it. `extend` adds a
 * constructor to the program with all that is said about it.
 *
 * Each argument is one form of its own text. Where an operation is false, the
 * error is in the text and nothing has changed. The verdicts are kept apart
 * from that: a derivation that does not hold is an answer. */
typedef struct TcJudgmentSession TcJudgmentSession;

typedef struct {
    size_t   calls;
    size_t   resets;
    size_t   fallbacks;
    uint64_t nodes_dropped;
    uint64_t peak_nodes;
} TcRegionStats;

/* Query single-worker TcTerms overlay region-drop stats for a session. */
void tc_session_region_stats(const struct TcJudgmentSession *session, TcRegionStats *out);

typedef struct {
    const char *bytes;
    size_t length;
} TcText;

typedef enum {
    TC_CHECKED,
    TC_INVALID,
    TC_UNDECIDED,
    TC_INCOMPLETE,        /* the budget ran out */
    TC_NEEDS_OBLIGATIONS  /* it holds here, not at all values of its names */
} TcVerdict;
const char *tc_verdict_name(TcVerdict verdict);

/* The one form that a writer submits. `foreign` tells an error of that text
 * from one of the other arguments. */
typedef enum { TC_SUBMITTED_TERMS, TC_SUBMITTED_LEMMA, TC_SUBMITTED_PROOF } TcSubmissionKind;
typedef struct {
    TcSubmissionKind kind;
    bool foreign;
    uint64_t next;      /* the number of the next entry */
    TcTerm label;
    TcVerdict verdict;  /* of a lemma or a proof */
} TcSubmission;

/* The session keeps what it is given until it is closed. NULL with the exit
 * status where the declarations of the program do not hold. */
TcJudgmentSession *tc_judgment_session_open(TcJudgments *judgments, TcProgram *program, const TcInterpretation *how,
                                            const TcJudgmentStore *host, FILE *out, FILE *err, int *status);
/* Nobody but the session keeps a term that is made in the table of the program from now on. Then the session drops, before
 * an operation, those that it does not need any more: when the terms take twice as many bytes as after the last time, and
 * at least LEAST. With 0 that is before each operation. A term that an operation has told, as the label of a submission, is
 * known until the next one. Without this call nothing is dropped. */
void tc_session_drops_terms(TcJudgmentSession *session, size_t least);
/* Include the selected derivation when writing a closed answer. The
 * choice and search policy of a query are unchanged. Only sessions
 * independent of a host store can export these self-contained proofs. */
bool tc_session_show_selected(TcJudgmentSession *session, bool enabled);
void tc_judgment_session_close(TcJudgmentSession *session);
/* Typed term and line tables for a Transform program. The separate
 * signature can declare constructors, ports and proof layouts only. */
TcJudgmentSession *tc_transform_tables(TcProgram *executor, const TcInterpretation *how,
                                        const char *text, size_t length, TcSyntaxError *error);
void tc_transform_tables_free(TcJudgmentSession *tables);
int tc_transform_ask(TcJudgmentSession *tables, TcText table, TcText question, FILE *out, TcSyntaxError *error);
bool tc_session_terms(TcJudgmentSession *session, TcText table, TcText first, TcText entries, uint64_t *next,
                      TcSyntaxError *error);
/* The entries of this table with these numbers, (N ...), stand for nothing from
 * now on. Their numbers stay taken, and what was made with them stays. */
bool tc_session_release(TcJudgmentSession *session, TcText table, TcText numbers, TcSyntaxError *error);
/* The answers to a question, which is a judgment or (sequent CONTEXT JUDGMENT)
 * with or without the outputs of the judgment, or to a command, or the questions
 * that are refused when this one is asked. The values are entries of this table,
 * and `out` gets the verdict, the new entries and the place of each value. The
 * exit status as for tc_session_command. */
typedef enum { TC_ASK_ANSWERS, TC_ASK_ATOMS, TC_ASK_REFUSED } TcAsked;
int tc_session_ask(TcJudgmentSession *session, TcText table, TcText question, TcAsked asked, FILE *out, FILE *err,
                   TcSyntaxError *error);
/* A judgment without names, or (sequent CONTEXT JUDGMENT). */
bool tc_session_given(TcJudgmentSession *session, TcText label, TcText statement, TcSyntaxError *error);
/* (telescope HEAD TYPE) or (result-sort HEAD SORT) for a constructor that the
 * program does not have, and a list of statements as for `given`. Each has the
 * constructor in the inputs of its judgment, and the label (said HEAD N) with
 * its number from one. */
bool tc_session_extend(TcJudgmentSession *session, TcText constructor, TcText statements, TcSyntaxError *error);
bool tc_session_lemma(TcJudgmentSession *session, TcText label, TcText derivation, TcVerdict *verdict,
                      TcSyntaxError *error);
bool tc_session_prove(TcJudgmentSession *session, TcText judgment, TcText derivation, TcVerdict *verdict,
                      TcSyntaxError *error);
/* Verify a supplied closed derivation and render its checked answer and
 * citations to out. Only TC_CHECKED can produce an answer report. */
bool tc_session_prove_report(TcJudgmentSession *session, TcText judgment, TcText derivation, TcVerdict *verdict,
                             FILE *out, TcSyntaxError *error);
/* What somebody else has written: entries for this table, a lemma, or a proof
 * of this judgment, () where none is expected. */
bool tc_session_submit(TcJudgmentSession *session, TcText table, TcText judgment, TcText text,
                       TcSubmission *answer, TcSyntaxError *error);
void tc_session_print_label(const TcJudgmentSession *session, TcTerm label, FILE *out);
/* Writes what the line says, or `none`. */
bool tc_session_line(TcJudgmentSession *session, TcText label, FILE *out, TcSyntaxError *error);
/* Writes the atoms of the store. The exit status, with the reason in `err` if they cannot be read. */
int tc_session_facts(TcJudgmentSession *session, FILE *out, FILE *err);
/* A question, a command, or one of the operations above as a form:
 *   (terms TABLE FIRST ENTRY ...) (release TABLE NUMBER ...)
 *   (given LABEL STATEMENT) (extend CONSTRUCTOR (STATEMENT ...))
 *   (lemma LABEL DERIVATION) (proof JUDGMENT DERIVATION) (line LABEL)
 *   (ask TABLE QUESTION) (ask-command TABLE COMMAND)
 * The exit status, with the answer written to `out`. An error in the text has
 * its place in `error`. */
int tc_session_command(TcJudgmentSession *session, TcText text, FILE *out, FILE *err, TcSyntaxError *error);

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
/* Serialize just one rooted DAG of a derive request. Parent and read ordinals
 * have the same meaning as in a parsed (derive ... (shared)) request. */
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
