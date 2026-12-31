#ifndef CETTA_TCALC_FRONTIER_H
#define CETTA_TCALC_FRONTIER_H

#include "tcalc_calls.h"
#include "tcalc_contexts.h"
#include "tcalc_core.h"
#include "tcalc_term_memo.h"

/* Compute an operand domain once at its suspended choice. A zero domain
 * means some required input is still open. The grammar still owns the
 * rank, including slots which are empty at this domain. */
typedef struct {
    tr_verdict (*domain)(void *data, size_t rule, const tr_state *world,
                         const tr_term *locals, uint32_t before, size_t *work, TcTerm *sort);
    tr_verdict (*at)(void *data, size_t index, TcTerm sort, bool contextual,
                     size_t *work, tr_term *closed);
    /* Any closed term of the sort. REFUSED if none is known. */
    tr_verdict (*some)(void *data, TcTerm sort, size_t *work, tr_term *closed);
    /* A nonempty tuple containing every closed value, when available. */
    tr_verdict (*finite)(void *data, TcTerm sort, tr_term parent, uint32_t field, size_t *work, tr_term *all);
    /* Discard the work already paid for by a search whose entire
     * allowance is being restored. A stateless listing needs no reset. */
    void (*restart)(void *data);
} TcArgumentStream;

/* A complete family of closed values for a particular parameter.
 * The provider owns the family for the lifetime of the query. A null
 * family means no coverage claim. A family of size zero proves emptiness.
 * Request values one at a time, even for a very large finite product. */
typedef struct TcArgumentCover {
    size_t count;
    tr_verdict (*member)(const struct TcArgumentCover *, tr_ctx *, size_t index,
                         size_t *work, tr_term *value);
} TcArgumentCover;

/* With TR_NONE, enumerate operands for all endpoints of a listing. */
bool tc_query_enumerate_arguments(tc_query_cursor *cursor, tr_term target,
                                  TcArgumentStream source, void *data);

/* One step of a derivation, as far as the formation of its terms goes. */
typedef struct {
    const tc_context *context;
    const TcNumbers *numbers;    /* the table of its sets */
    TcNumberSet visible;         /* the names of its question */
    uint32_t outside;            /* the names of the snapshot are those below this one */
    const uint32_t *asked;       /* the numbers of its context and of the steps that it cites */
    size_t nasked;
    const tc_assumption *stated; /* what stands here for the first time: statements and bindings */
    size_t nstated;
    size_t rule;                 /* of an inference whose parameters have sorts, with their values */
    const tr_term *values;
    uint32_t nvalues;
} TcFormationStep;

/* What a list of inferences says about its questions: which inferences can
 * answer one, and what its answers can depend on. Who asks several questions
 * over a list keeps it between them, and then it is found once. The list can
 * grow behind its end: the next question takes in what has come. Where it gets
 * shorter the index has to be told before anything else comes in that place.
 * What stands in the list must not change, nor may the list itself while a
 * question is open. */
typedef struct TcInferenceIndex TcInferenceIndex;
/* NULL without memory. */
TcInferenceIndex *tc_inference_index_new(void);
void tc_inference_index_free(TcInferenceIndex *index);
/* Of the first `before` inferences only the first `count` are left. */
void tc_inference_index_shorten(TcInferenceIndex *index, size_t count, size_t before);

/* In place of an inference, see `only_answers`. No replay takes such a step. */
#define TC_INFERENCE_NOT_KEPT (SIZE_MAX - 1)

/* In place of an inference: the answer is computed, see `computed`. The step has no premises, and a replay computes the
 * answer again. */
#define TC_CALL_COMPUTED (SIZE_MAX - 2)

/* The stack of a run drops the terms that it has made and that nobody needs any more (tcalc_stack_drops.inc). This says
 * how many of them may stay. All runs of an operation have the same one. The caller gives each operation a new one, with
 * its size and its credit. */
typedef struct {
    size_t bytes;   /* all calls of a stack together may leave so many without need, until that turns out to be too few */
    size_t needed;  /* or twice as many as the table has needed at one time without these (free_room) */
    size_t behind;  /* they have left so many */
    size_t credit;  /* a run gets the units of the questions back that are dropped: so many can still be given back */
    size_t dropped; /* so much work was in these questions */
    size_t again;   /* and about so much in those that were asked again, as a sample tells */
    size_t passed;  /* the work since the last question of the sample */
} TcTermRoom;

/* The questions of a search that have no answer, without doubt, each once. The inferences derive none of them. What an
 * absence asks is among them, too, although it holds then. The question of a premise has the names and the assumptions that
 * it can reach, see `own_names` below. */
typedef struct {
    uint32_t judgment;
    tr_term input;
    tc_assumption *context;
    size_t ncontext;
} TcRefusedQuestion;
typedef struct {
    TcRefusedQuestion *question;
    size_t count, capacity;
    TcTripleMemo known; /* the place of each, + 1, by its judgment, its input and the number of its context */
} TcRefusedQuestions;
void tc_refused_questions_free(TcRefusedQuestions *);

/* The terms of a judgment are values: each collection has its canonical
 * form. A claim that is to be computed keeps its written form, in which
 * its proof counts places. `computation` is the judgment of these claims. */
typedef struct {
    void *data;
    uint32_t computation;
    /* The value of a term without unknowns. */
    tr_verdict (*value_of)(void *data, tr_term *value, size_t *work);
    /* An instance of a term can need another form than the term: a collection
     * has an unknown, a name or a bound index. An atom, a proposed term or a
     * reply can bring the first such collection. */
    const bool *regroups;
    /* A derivation can write a term in another form than its value. The steps
     * agree on values, whatever the form is. `written` says that some step
     * does so: then an unknown takes the value of what stands in its place. */
    bool written;
    /* Whether a collection in this pattern waits for an unknown, so that a
     * value can match it in several ways. `whole`: the pattern is itself one. */
    tr_verdict (*grouped)(void *data, tr_term pattern, bool *whole, size_t *work);
    /* The next arrangement of a value whose parts can stand where such a
     * pattern has them. It proposes bindings. Only the value enters a proof. */
    tr_verdict (*next)(void *data, tr_term pattern, tr_term value, size_t *work,
                       void **cursor, tr_term *view);
    void (*close)(void *cursor);
    /* A value that is not written as a collection of this name can still be
     * one: its only member, or the unit, which has none. */
    tr_verdict (*alone)(void *data, const char *name, tr_term value, uint32_t *members);
    /* Put the sort of a fresh name, or the annotation of a question to the
     * computation, in the form in which requests are compared. With an open
     * pattern write it as that pattern can match it. */
    tr_verdict (*sorts)(void *data, bool question, tr_term pattern, tr_term *value);
    /* In a schematic question, distinct inputs can still coincide at
     * an instance. Check stability on the resolved operands. */
    tr_verdict (*apart)(void *data, tr_term left, tr_term right, size_t *work);
    /* If this is given, a replay asks so only in the steps that are marked here. */
    const bool *apart_at;
    /* The sorts that an inference declares for its parameters, each as a
     * term of the parameters before it. False: they cannot be told. */
    bool (*parameter_sorts)(void *data, size_t rule, tr_term *sorts);
    /* In a store that is a set, and one space, the occurrence that has this atom, or 0. NULL: copies count. */
    tr_occ (*held)(void *data, tr_term atom);
    /* Check the formation of one step. The number says what the step and all
     * that it rests on ask of the steps around it, and equal numbers ask the
     * same. NO_VERDICT with a number: something waits there for what a step
     * around knows. A context is asked in the same way, as a step that has
     * its outer list behind it and states the last assumption. Without this
     * view terms are not checked for formation. */
    tr_verdict (*asks)(void *data, const TcFormationStep *step, size_t *work, uint32_t *number);
    /* Whether the text of this inference shows that it keeps the sorts. Then a
     * question that is formed and asks nothing gets only such answers from it,
     * and its premises ask only such questions, as long as its values are found
     * by matching and no answer that it cites asks anything. None of these steps
     * has to be checked. The answer can turn from yes to no during a run, so it
     * counts where the step is taken.
     * `asks_nothing` is the number for a step that asks nothing. Without this
     * view every step is checked. */
    bool (*keeps_sorts)(void *data, size_t rule);
    uint32_t asks_nothing;
    /* The outermost question can have unknowns: so many, the locals 0, 1, ... of its input and of what is asked of its
     * output, `expected`, or NONE. An answer then has what they are in the input of its step. What is left unknown
     * there is a name for every value of its sort, and the context of the step binds it. */
    uint32_t unknowns;
    tr_term expected;
    /* The sorts that a statement gives to some of the names in it, each as the assumption that binds the name. */
    tr_verdict (*binds)(void *data, const tc_context *context, const tc_assumption *stated, const tr_term *names,
                        uint32_t count, tc_assumption *bindings, size_t *work);
    /* The output of a question that has nothing to return. One such answer is
     * enough. With zero every question keeps all its answers. */
    tr_term nothing;
    /* The source of proofs can be asked with an unknown end. Its answers are then claims with the ends that it finds. */
    bool lists_ends;
    /* Terms to choose from for an unknown that nothing determines and that has to have a value in a derivation. */
    TcArgumentStream values;
    /* Each derivation counts, also of the questions inside, and not only what they answer. */
    bool every_derivation;
    /* Whether the first answer to questions of this judgment is enough, their
     * inferences being taken in the order of the program. Such an answer is
     * one of those that the question has without this. Where another one could
     * have led elsewhere, a miss is no refutation. */
    bool (*first)(void *data, uint32_t judgment);
    /* On the first pass, wait for the caller or an earlier premise to
     * supply each input. A second pass may search for missing values. */
    bool supplied_first;
    /* The units of a second search, for a question that is still open when the one for first answers has ended, or zero
     * for none. It takes every answer, and the outermost question alone ends with its first one. It has no more units
     * than are left, and what it does not decide stays open, with the answers of both. */
    size_t again;
    /* The units that this inference may use before the later ones for the same
     * question are taken, or zero for no limit. What it has begun is laid
     * aside then and goes on later: this decides the order of the work, never
     * whether there is an answer. Only where the first answer is enough. */
    size_t (*allowance)(void *data, size_t rule);
    /* Questions that are answered without an inference. ADMITTED with the only answer, REFUSED if there is none,
     * BUDGET_EXHAUSTED at a limit, which the context names (tr_ctx_limit), and NO_VERDICT for a question that is left to
     * the inferences. This says how an answer is found and nothing else: the inferences derive the same one. NULL: there
     * are no such questions. */
    tr_verdict (*computed)(void *data, uint32_t judgment, tr_term input, size_t *work, tr_term *output);
    /* Whether questions of this judgment are, and an answer that is found so can have this value in one of its places.
     * Where something else is expected of the answer, the inferences alone answer the question and all that it leads
     * to. `by_inferences` says this of the outermost question. */
    bool (*computes)(void *data, uint32_t judgment, tr_term value);
    bool by_inferences;
    /* The question of a premise gets names of its own and keeps of its context
     * what it can reach. The same question in another context, or below other
     * names, is then asked once. The steps of the derivation have these names:
     * who reads them takes the names under which they are cited with the
     * report (tc_query_take_scopes). */
    bool own_names;
    /* Nothing is taken for granted that a shorter way could tell: every step is
     * looked at by itself, and every question goes through the queue. Without
     * an `index` it also finds out by itself what it needs of the inferences. */
    bool step_by_step;
    /* The caller reads of the report the verdict and the answers of the outermost question. Then the search writes no
     * other steps, and keeps a few words of each answer. The steps of these answers do not say on what they rest, so
     * they cannot be replayed, and one that does not tell its inference has TC_INFERENCE_NOT_KEPT in its place. A
     * producer that asks questions can read the proofs of the answers: with one of these all steps are written. */
    bool only_answers;
    /* If this is given, the search tells it what it has refused. Then it may not have `only_answers`: a search that takes
     * what earlier ones have found does not ask the questions behind it. */
    TcRefusedQuestions *refused;
    /* The index of the inferences that the caller keeps for all questions over
     * them. Without it each question makes its own. */
    TcInferenceIndex *index;
    /* A number for all else that these views say. As long as a caller gives the same one with the same `index`, its
     * questions take what the ones before have found, as far as the inferences and the atoms that have come or gone
     * leave it. Views with and without `first` and `asks` can have one number. Nothing is kept with zero, or where all
     * steps are written. A question that is still open with what others have found, or at the end of its units, is asked
     * once more without it, with as many units as at first: so its verdict is that of a question before which there was
     * none. But where one answer is enough, it can be another one of several. */
    uint64_t edition;
    /* So many inferences at the end of the list are lines that a session has
     * added. A step with one of them has the values of all its parameters.
     * Whether a line, counted among all inferences from zero, can only be
     * cited: a derivation can use it, and no question looks for it. */
    size_t lines;
    bool (*only_cited)(void *data, size_t inference);
    /* Whether the proof behind this inference uses this premise, counted among
     * its goals, below more assumptions or names than the inference has. */
    bool (*deeper)(void *data, size_t inference, size_t premise);
    /* A negative premise is reconstructed from the rule during replay.
     * The observation borrows the effective context. Use it only after
     * replay admits every node of the derivation. */
    bool (*checked_absence)(void *data, size_t node, const tc_call_absence *absence);
    /* NULL: the table keeps all terms as long as a run goes on. */
    TcTermRoom *room;
    /* A finite domain for a typed parameter used at a closed input.
     * Unlike suggestions, visiting all of it can settle a negative. */
    const TcArgumentCover *(*cover)(void *data, size_t rule, const tr_state *world,
                                    const tr_term *locals, uint32_t before, size_t *work);
} TcInputViews;

/* A cursor reads its inputs through these views from its first question on: they decide which
 * inferences can answer it. */
tc_query_cursor *tc_query_open_views(const tr_state *frame, const tc_call_rule *rules, size_t nrules,
                                     uint32_t judgment, tr_term input, const tc_assumption *context,
                                     size_t ncontext, size_t work, const tc_call_reader *reader,
                                     const tc_call_provider *providers, size_t nproviders,
                                     bool (*current)(void *view), tc_query_candidates candidates,
                                     TcInputViews views);
/* Seek this output only. The query can end when it has it. */
bool tc_query_expect(tc_query_cursor *cursor, tr_term target);
/* The names and the contexts of the steps in the report of a query that has
 * ended. The caller frees them after the report, whose contexts can be those
 * of this table. Without own names the table is NULL, and all steps are cited
 * as they stand. */
bool tc_query_take_scopes(tc_query_cursor *cursor, TcDerivationScopes *scopes);
/* The same for the answers that a producer reads (tc_producer_proof), as long
 * as it reads them. */
const TcDerivationScopes *tc_producer_scopes(const tc_producer_table *table);
/* The contexts of the nodes are given as values of the table, in the same
 * order, with the names under which each node cites its parents, or NULL if
 * all are cited as they stand. With `fewer` a step can assume less than the premise that cites it.
 * A caller whose terms have to be formed then gives the view that checks it,
 * since what the inference assumes can be in no step. Otherwise a step has
 * the context of its premise. */
tr_verdict tc_replay_with_views(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                const tc_call_evidence *nodes, tc_contexts *table,
                                const tc_context *const *contexts, TcNumberSet *const *names, size_t count,
                                const tc_assumption *context, size_t ncontext,
                                const tc_call_provider *providers, size_t nproviders,
                                tc_check_computation computed, void *data, size_t *work,
                                const tc_replay_observer *observer, TcInputViews views, bool fewer);
/* The same as tc_prepare_admission, with these views for its question. The
 * steps of the report are read with `scopes`, which the caller frees after the
 * report. */
tc_admission_status tc_prepare_admission_with_views(tr_state *state, const tc_call_rule *rules,
                                                    size_t nrules, uint32_t judgment, tr_term input,
                                                    size_t work, const tc_admission_options *options,
                                                    TcInputViews views, tc_prepared_admission **proposal,
                                                    tc_call_report *report, TcDerivationScopes *scopes);

/* A producer that asks questions keeps its cursor to the end. It can tell
 * the question it read last by its number among its questions, and at its
 * next turn those that got a reply since. */
size_t tc_producer_question(const tc_producer_table *table);
bool tc_producer_news(tc_producer_table *table, size_t *question);
/* It can give several answers in one turn. With an answer it says that there
 * is room for MORE. Then it is called again at once, and the turn GOES ON. */
void tc_producer_more(tc_producer_table *table);
bool tc_producer_goes_on(const tc_producer_table *table);

/* An optional index on a borrowed source. The reader may consume up to
 * limit consecutive occurrences whose outer constructors are refuted in
 * the supplied world. Zero asks for an ordinary read. */
typedef size_t (*TcSkipOccurrences)(void *cursor, const tr_state *world,
                                    tr_term pattern, size_t limit);
void tc_query_use_index(tc_query_cursor *cursor, TcSkipOccurrences skip);

/* Index only a rigid constructor whose identity is preserved by
 * comparison in this world. Other heads take the ordinary read path. */
uint32_t tc_rigid_stored_head(const tr_ctx *ctx, tr_term label);
bool tc_rigid_read_head(const tr_state *world, tr_term pattern, uint32_t *head);

#endif
