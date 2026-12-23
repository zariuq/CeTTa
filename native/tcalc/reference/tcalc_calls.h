#ifndef TCALC_CALLS_H
#define TCALC_CALLS_H

#include "../tcalc_solver.h"

/* A read-only program over one theory snapshot. Tuple terms can carry any
 * number of inputs or returns. LOCAL and FRESH are scoped to one rule. */
typedef enum {
  TC_CALL_PREMISE,
  TC_CALL_EQUATION,
  TC_CALL_GUARD,
  TC_CALL_READ,
  TC_CALL_TERM_KIND,
  TC_CALL_COMPUTE,
  /* (empty (F ...)): the families have no assumption in scope */
  TC_CALL_EMPTY,
  /* the engine's bound is reached here: the run has no verdict (a cutoff, not a refusal) */
  TC_CALL_CUTOFF,
  /* (each X CARRIER P): the premise P once per direct member of the carrier, in member order, the
   * local X standing for the member (TCalcSpec.Sets.members, Theory.eachPrems_derivable) */
  TC_CALL_EACH,
  /* The scoped call completes with no answer matching as.call.output.
   * TR_NONE accepts every answer for this test. The call's dependencies
   * cannot reach the caller. */
  TC_CALL_ABSENT,
  /* A persistent read from a collection value in the caller's frame. */
  TC_CALL_READ_MEMBER,
  /* Structural apartness of two resolved values, carried in as.equation.
   * A missing local is an open request, just as in an ordinary premise. */
  TC_CALL_APART
} tc_call_kind;

/* The shape of a carrier (TCalcSpec.Sets.Carrier): a set (set M1 ... Mn), whose members come in
 * canonical order without repeats; a variadic term (HEAD E1 ... En), such as a substitution, whose
 * members are its arguments as written; or a list spine (HEAD E1 (HEAD E2 ... NIL)), whose members
 * are its elements in order. Repeats stay in the last two. */
typedef enum { TC_CARRIER_SET, TC_CARRIER_ARGS, TC_CARRIER_SPINE } tc_carrier_kind;
typedef struct {
  tc_carrier_kind kind;
  const char *head, *nil;
} tc_carrier;

/* An assumption in scope, in a family: it answers a call of `judgment` at
 * `input` with `output`. A premise can run with one more, (with ...), or with
 * the assumptions of some families cleared, (reset ...): the derivability of
 * TCalcSpec/Contexts.lean (SDerivable). A call is remembered with its context. */
typedef struct {
  uint32_t family;
  uint32_t judgment;
  tr_term input, output;
} tc_assumption;

typedef enum { TC_SCOPE_WITH, TC_SCOPE_RESET } tc_scope_kind;

/* One change to the context a premise runs in. A premise's changes apply in
 * order, the first outermost. The terms of `with` are templates of the rule,
 * opened like the premise's input. */
typedef struct {
  tc_scope_kind kind;
  tc_assumption with;
  const uint32_t *families;
  size_t nfamilies;
} tc_scope;

typedef struct {
  tc_call_kind kind;
  union {
    struct { uint32_t judgment; tr_term input, output; const tc_scope *scope; size_t nscope; } call;
    tr_eq equation;
    struct { tr_guard guard; tr_guard_ext ext; } test;
    struct { uint32_t space; tr_term pattern; } read;
    struct { tr_term pattern, collection; tc_carrier carrier; } member;
    struct { tr_kind kind; tr_term term; } shape;
    struct { const char *name; tr_term input, output; } compute;
    struct { const uint32_t *families; size_t nfamilies; } empty;
    /* The goal is the premises (judgment, input, output, scope), one per member of the carrier the
     * collection is, in member order, the local `member` standing for the member: other locals are
     * bound and checked as in consecutive premises, and the member local is the goal's own, unbound
     * before and after it. A carrier of another shape refuses the goal; an empty one holds at once.
     * A set's canonical members come from the run's "set-of" provider (no provider, or a value that is
     * no (arguments (set ...)), gives no verdict). A spine is walked a unit of work per element. */
    struct {
      tc_carrier carrier;
      tr_term collection;
      uint32_t member;
      uint32_t judgment;
      tr_term input, output;
      const tc_scope *scope;
      size_t nscope;
    } each;
  } as;
  /* Lexical fresh slots in scope at an invoking goal, outermost first. */
  const uint32_t *openings;
  size_t nopenings;
} tc_call_goal;

typedef enum {
  TC_PRODUCER_ANSWER,
  TC_PRODUCER_PENDING,
  TC_PRODUCER_COMPLETE,
  TC_PRODUCER_UNDECIDED,
  TC_PRODUCER_EXHAUSTED
} tc_producer_status;

typedef struct tc_producer_table tc_producer_table;

/* The local names of a producer's question extend the caller's context
 * by declarations only. No new judgment is assumed by opening a name. */
#define TC_CALL_BINDING UINT32_MAX

typedef struct {
  tr_term output;
  size_t citation;
} tc_table_reply;

/* A read obtains the current finite prefix and subscribes the producer
 * to later replies. The prefix is borrowed for this turn. A new prefix
 * starts a fresh traversal alongside the unfinished ones. */
tr_term tc_producer_name(const tc_producer_table *table, uint32_t index);
bool tc_producer_read(tc_producer_table *table, uint32_t judgment, tr_term input,
                      const tr_term *sorts, uint32_t nsorts,
                      const tc_table_reply **answers, size_t *count);
/* Cite each use, including repeated uses, in premise order. */
bool tc_producer_cite(tc_producer_table *table, size_t citation);

typedef struct {
  const tr_state *snapshot;
  tr_term input;
  const tc_assumption *context;
  size_t ncontext;
  const tr_firing_ext *authority;
  bool derivations;
  /* Zero asks for an ordinary reply. A positive rank asks the
   * producer to keep alternatives through that finite depth. */
  size_t proof_rank;
  tc_producer_table *table;  /* non-null for a producer with declared calls */
} tc_producer_request;

typedef struct {
  tc_producer_status status;
  tr_term output, witness;
} tc_producer_answer;

/* A read-only answer source gets one turn at a time in the call queue.
 * One cursor belongs to a rule at one tabled request. PENDING and ANSWER
 * keep it live. COMPLETE certifies that there are no further answers.
 * The request record is borrowed for the turn. */
typedef struct {
  tc_producer_answer (*next)(const tc_producer_request *, void **cursor, size_t *work, void *data);
  void (*close)(void *cursor);
  void *data;
  /* The judgments this producer may ask. They participate in the
   * same stratification test as premises written in an inference. */
  const uint32_t *calls;
  size_t ncalls;
} tc_call_producer;

typedef struct {
  uint32_t judgment;
  uint32_t locals, fresh;
  /* Scope of each local, default zero. With fresh_parents this is its
   * lexical ancestor. Otherwise it counts a prefix of fresh names. */
  const uint32_t *local_depths;
  tr_term input, output;
  const tc_call_goal *goals;
  size_t ngoals;
  /* Admissions consume the first ntakes store reads and publish the
   * fields of their return tuple in one checked firing. */
  bool admission;
  size_t ntakes;
  /* Paper admission premises read the entry snapshot, including atoms
   * explicitly consumed by the outgoing firing. */
  bool reads_from_entry;
  /* Positions in the return tuple whose atoms occupy a keyed store cell.
   * A cell is identified by its destination, head and first argument. */
  const uint32_t *map_makes;
  size_t nmap_makes;
  /* Optional identity of the static image that supplied this rule. */
  const void *origin;
  /* A producer supplies the rule's whole conclusion. It has no body or
   * locally allocated names and cannot admit a store change. */
  const tc_call_producer *producer;
  /* The first parameters locals are quantified outside all premises.
   * They can be instantiated before matching the conclusion. */
  uint32_t parameters;
  /* The declared formation of these parameters, checked at return and
   * replay, before sharing a result or observing an instance. */
  tr_verdict (*check_parameters)(const void *data, size_t rule,
                                  const tc_assumption *context, size_t ncontext,
                                  const tr_term *values, uint32_t count, size_t *work);
  const void *parameter_data;
  /* Optional lexical tree of the fresh declarations. Its root is zero.
   * Slot i opens scope i+1, with parent fresh_parents[i] at most i. */
  const uint32_t *fresh_parents;
} tc_call_rule;

/* IDs are one-based indexes in the report. Every parent precedes its user.
 * Parent order and repeated uses are preserved. Equal answers can have more
 * than one completed producer. */
/* An answer given by an assumption in scope: `assumed` is set and `rule` is
 * TC_CALL_ASSUMED. Every answer records the context its call ran in. */
#define TC_CALL_ASSUMED SIZE_MAX

/* A persistent read from a collection value. The position is zero-based
 * in the carrier's member order. Store occurrence IDs use `reads`. */
typedef struct {
  size_t goal;
  tr_term collection, member;
  uint32_t position;
} tc_call_member_read;

/* A premise use carries the declarations opened on the way to its parent
 * receipt. The parent slot is zero-based in the ordered `parents` array.
 * Declarations are outermost first. Matching resets leave this lexical
 * information available to the receiving proof checker. */
typedef struct {
  size_t parent;
  const tc_assumption *declarations;
  size_t ndecls;
  /* An EACH premise also binds its member locally. The iteration is
   * absent (member = TR_NONE) on an ordinary scoped premise. */
  tc_call_member_read iteration;
} tc_call_scope_use;

/* A consumed provider return, paired with the witness at the same
 * index in `computations`. Goal and provider ordinals are zero-based. */
typedef struct {
  size_t goal, provider;
  tr_term input, output;
} tc_call_computation;

typedef struct {
  size_t goal;
  uint32_t judgment;
  tr_term input;
  const tc_assumption *context;
  size_t ncontext;
} tc_call_absence;

/* A selected value of a formal, before opening the rule's local
 * binders. It is an operand to check, never a proof of a premise. */
typedef struct {
  uint32_t local;
  tr_term value;
} tc_call_binding;

typedef struct {
  size_t rule;
  tr_term input, output;
  size_t *parents;
  size_t nparents;
  tr_occ *reads;
  size_t nreads;
  tr_term *computations;
  size_t ncomputations;
  bool assumed;
  const tc_assumption *context;
  size_t ncontext;
  /* the judgment answered, and for an assumed answer the family of the assumption (w11 FC-8) */
  uint32_t judgment, family;
  /* The names the answering frame opened for its rule's fresh names, whether or not anything it
   * asked mentions them: first_name, first_name + 1, ..., nfresh of them. A frame takes its names
   * consecutively. An assumed answer opened none. */
  uint32_t first_name, nfresh;
  tc_call_scope_use *scope_uses;
  size_t nscope_uses;
  /* The exact cited assumption, one-based in `context`, or zero. */
  size_t assumption;
  tc_call_computation *computation_uses;
  tc_call_absence *absences;
  size_t nabsences;
  tc_call_member_read *member_reads;
  size_t nmember_reads;
  /* The witness of a producer's answer, or TR_NONE for an ordinary rule. */
  tr_term produced;
  tc_call_binding *bindings;
  size_t nbindings;
} tc_call_evidence;

/* A read-only view of one derivation, borrowing the current report.
 * Each child is reached by its occurrence in the ordered premise list.
 * A producer's view expires at the end of its turn. Inspecting a view
 * never cites a premise or advances the request. */
typedef struct {
  const tc_call_evidence *node;
  size_t position;
} tc_proof_view;

tc_proof_view tc_producer_proof(const tc_producer_table *table, size_t citation);
tc_proof_view tc_proof_child(tc_proof_view proof, size_t port);

/* Check a computed node against its actual declared relation and sequent. */
typedef tr_verdict (*tc_check_computation)(const tc_call_evidence *, size_t *work, void *data);

/* A host installs providers for declared operations at the theory boundary.
 * A provider runs under the call's read authority and returns the observed
 * computation evidence along with its value. */
typedef struct {
  const char *name;
  tr_verdict (*run)(const tr_state *, tr_term, tr_term *, tr_term *, size_t *,
                    const tr_firing_ext *, void *);
  void *data;
} tc_call_provider;

typedef struct {
  uint64_t before, after;
  /* Implicit replacement excludes occurrences already named by a take. */
  tr_occ *replaced, *made;
  size_t nreplaced, nmade;
} tc_call_commit;

typedef struct {
  tr_verdict verdict;
  tc_call_evidence *evidence;
  size_t nevidence;
  size_t *answers;
  size_t nanswers;
  size_t nrequests;
  /* The ordered declarations supplied at the root, before matching. */
  const tc_assumption *root_scope;
  size_t nroot_scope;
  /* Owned arrays for matching contexts and lexical declarations. */
  tc_assumption **contexts;
  size_t ncontexts;
  tc_call_commit commit;
  /* Borrowed rule inventory for receipt ordinals. Keep it alive and
   * immutable while interpreting the report. */
  const tc_call_rule *rules;
  size_t nrules;
  /* When observing derivations, entry i has the same answer and open
   * obligations as evidence number representative[i]. A cited parent
   * can use any producer in its class, independently at each use. */
  size_t *representative;
} tc_call_report;

typedef enum {
  TC_ADMISSION_PREPARED,
  TC_ADMISSION_PUBLISHED,
  TC_ADMISSION_REFUSED,
  TC_ADMISSION_UNAVAILABLE,
  TC_ADMISSION_STALE,
  TC_ADMISSION_EXHAUSTED
} tc_admission_status;

/* A judgment has the same formation tests wherever it is asked,
 * including a lower stratum searched for an absence and its replay.
 * Formation precedes answer sharing. A closed node can rely on the
 * checks of its children. Open nodes can impose constraints on callers. */
typedef struct {
  tr_verdict (*formed)(const tc_call_evidence *, size_t *work, const void *data);
  const void *data;
  /* Classify a proof under the names shared with its caller. Equal
   * outputs can be shared only when they impose equal requirements.
   * NO_VERDICT with a nonzero key is a residual constraint, available
   * to a parent but never a checked answer to the outermost query. */
  tr_verdict (*requirements)(const tc_call_evidence *history, size_t root,
                             const uint32_t *visible, size_t nvisible,
                             size_t *work, const void *data, uint32_t *key);
} tc_call_formation;

typedef struct tc_prepared_admission tc_prepared_admission;

typedef struct {
  const tr_firing_ext *authority;
  const tc_call_provider *providers;
  size_t nproviders;
  /* The caller holds the borrowed authority and provider environment through
   * review. A mutable environment supplies a non-reused version. */
  bool (*version)(void *, uint64_t *);
  void *version_data;
  tc_call_formation formation;
} tc_admission_options;

typedef struct {
  tr_state_cut entry;
  tr_firing firing;
  const uint32_t *make_spaces;
  size_t explicit_takes;
  const tr_occ *replaced;
  size_t nreplaced;
} tc_admission_view;

/* Inputs and returns are closed relative to the request's scope. Residual
 * unknowns give TR_NO_VERDICT. The work bound counts rule attempts and
 * resumed frames. Returns already supported by evidence survive a cut.
 * Callers supply admitted rules and pure guards over the snapshot. */
tc_call_report tc_run_calls(const tr_state *snapshot, const tc_call_rule *rules,
                            size_t nrules, uint32_t judgment, tr_term input,
                            size_t work);
/* The same, with assumptions in scope at the root call. */
tc_call_report tc_run_calls_in(const tr_state *snapshot, const tc_call_rule *rules,
                               size_t nrules, uint32_t judgment, tr_term input,
                               const tc_assumption *context, size_t ncontext, size_t work);
/* The same, with providers for COMPUTE goals and for the canonical members of a set an EACH goal
 * walks. */
tc_call_report tc_run_calls_with(const tr_state *snapshot, const tc_call_rule *rules,
                                 size_t nrules, uint32_t judgment, tr_term input,
                                 const tc_assumption *context, size_t ncontext, size_t work,
                                 const tc_call_provider *providers, size_t nproviders);

/* An occurrence cursor over the entry view of a read-only query.
 * The offered atoms include every possible match. The call machine checks
 * the pattern in the caller's frame. TR_REFUSED means the cursor ended.
 * A changed view gives TR_NO_VERDICT, and interruption gives
 * TR_BUDGET_EXHAUSTED. Occurrence identities belong to the entry view. */
typedef struct {
  void *view;
  tr_verdict (*open)(void *view, uint32_t space, tr_term pattern, void **cursor);
  tr_verdict (*next)(void *cursor, tr_occ *occurrence, tr_term *label);
  void (*close)(void *cursor);
} tc_call_reader;

tc_call_report tc_run_query(const tr_state *frame, const tc_call_rule *rules,
                            size_t nrules, uint32_t judgment, tr_term input, size_t work,
                            const tc_call_reader *reader, const tc_call_provider *providers,
                            size_t nproviders);

typedef struct tc_query_cursor tc_query_cursor;

typedef enum {
  TC_QUERY_PAUSED,
  TC_QUERY_FINISHED,
  TC_QUERY_STALE,
  TC_QUERY_UNAVAILABLE
} tc_query_status;

/* Retain a read-only query's frontier. Frame, rules, providers and reader
 * view remain valid until close. Frame and rules are immutable during the
 * query. current checks the captured source revision at entry, around each
 * turn offer, and before returning the report.
 *
 * A turn advances a pending rule, producer, occurrence, or negative
 * premise boundary. The original source work limit applies across all
 * offers. In particular a provider or rule body can spend several units
 * of source work in one turn. A finished report explains a source cutoff;
 * a paused cursor still has work to resume. */
tc_query_cursor *tc_query_open(const tr_state *frame, const tc_call_rule *rules,
                               size_t nrules, uint32_t judgment, tr_term input, size_t work,
                               const tc_call_reader *reader, const tc_call_provider *providers,
                               size_t nproviders, bool (*current)(void *view));
typedef struct {
  tr_term values;
  tc_call_formation formation;
  /* Observe each root inference, while recursive callers still table
   * the resulting sequent and its requirements. */
  bool derivations;
  /* A positive rank keeps the first rank slots of each term stream.
   * Hints are additional. For derivations it also bounds the depth of
   * new questions and the height of answers supplied to their callers.
   * A boundary that may hide further proofs leaves search pending. */
  size_t rank;
} tc_query_candidates;

/* Read-only search over a closed tuple of suggested values. Try
 * assignments of the declared rule parameters and resolve missing
 * operands of positive premises one at a time in separate frames.
 * A closed lambda can also abstract the incoming names in their
 * increasing order. The selected binding must replay in that scope.
 * The ordinary calls still have to prove the premise. Using the tuple
 * leaves exploration incomplete, including when it gives no answers.
 * A null reader and null current together denote an immutable snapshot. */
tc_query_cursor *tc_query_open_candidates(const tr_state *frame, const tc_call_rule *rules,
                                          size_t nrules, uint32_t judgment, tr_term input, size_t work,
                                          const tc_call_reader *reader, const tc_call_provider *providers,
                                          size_t nproviders, bool (*current)(void *view), tc_query_candidates candidates);
/* Same cursor under an ordered list of hypotheses and local names.
 * Names outside the snapshot are local to the query. A number between
 * two names in the context does not itself designate a visible name. */
tc_query_cursor *tc_query_open_under(const tr_state *frame, const tc_call_rule *rules, size_t nrules,
                                     uint32_t judgment, tr_term input, const tc_assumption *context,
                                     size_t ncontext, size_t work, const tc_call_reader *reader,
                                     const tc_call_provider *providers, size_t nproviders,
                                     bool (*current)(void *view), tc_query_candidates candidates);
/* For a particular positive answer the caller can offer a stream of
 * closed terms, indexed from zero. ADMITTED offers one value, REFUSED
 * skips just this index. NO_VERDICT suspends the family. Every offered
 * binding is still checked in its own frame and recorded for replay.
 * Attach before the first turn. The source remains owned by the caller. */
typedef tr_verdict (*tc_candidate_at)(size_t index, size_t *work, tr_term *value, void *data);
bool tc_query_enumerate(tc_query_cursor *cursor, tr_term target, tc_candidate_at at, void *data);

tc_query_status tc_query_advance(tc_query_cursor *cursor, size_t turns, size_t *work_used);
bool tc_query_take_report(tc_query_cursor *cursor, tc_call_report *report);
void tc_query_close(tc_query_cursor *cursor);

/* Prepare an ordered firing and its call evidence without writing the store.
 * A prepared view borrows the proposal's terms and arrays. The report and
 * proposal are owned separately by the caller. */
tc_admission_status tc_prepare_admission(tr_state *state, const tc_call_rule *rules,
                                        size_t nrules, uint32_t judgment, tr_term input,
                                        size_t work, const tc_admission_options *options,
                                        tc_prepared_admission **proposal, tc_call_report *report);
bool tc_admission_inspect(const tc_prepared_admission *proposal, tc_admission_view *view);
/* Recheck the selected firing with its original authority and source
 * revision before publishing to a store outside the reference frame. */
tc_admission_status tc_check_admission(tr_state *state, const tc_prepared_admission *proposal);
/* Hold the store's access lock during recheck and publication. A review
 * refusal or cutoff discards the proposed effects. A successful receipt
 * transfers its arrays to the caller, which can attach it to the report. */
tc_admission_status tc_publish_admission(tr_state *state, tc_prepared_admission *proposal,
                                        tr_verdict review, tc_call_commit *receipt);
void tc_prepared_admission_free(tc_prepared_admission *proposal);
tc_call_report tc_run_admission(tr_state *state, const tc_call_rule *rules,
                                size_t nrules, uint32_t judgment, tr_term input,
                                size_t work, const tr_firing_ext *authority);
tc_call_report tc_run_admission_with(tr_state *state, const tc_call_rule *rules,
                                     size_t nrules, uint32_t judgment, tr_term input,
                                     size_t work, const tr_firing_ext *authority,
                                     const tc_call_provider *providers, size_t nproviders);
void tc_call_report_free(tc_call_report *report);

/* The nodes form an ordered derivation DAG with one-based child references.
 * Its last node is the conclusion in the entry context. Check the selected
 * rule applications without searching for positive premises. */
tr_verdict tc_replay_derivation(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                               const tc_call_evidence *nodes, size_t count,
                               const tc_call_provider *providers, size_t nproviders,
                               tc_check_computation computed, void *data, size_t *work);

/* Observe the resolved locals of each replayed rule application. Positions
 * are zero-based. The values are borrowed for the call, and TR_NONE denotes
 * a local with no resolved value in this scope. Use the observations only
 * after replay admits the whole derivation. */
typedef bool (*tc_observe_instance)(void *data, size_t node, size_t rule,
                                    const tr_term *values, uint32_t count);
/* A cited open premise. Its lexical names are first_fresh + openings[i].
 * Scope changes remain in order. Each WITH has its resolved hypothesis in
 * the corresponding position of withs. The view borrows all three arrays. */
typedef struct {
  size_t node, port, cited;
  uint32_t first_fresh;
  const uint32_t *openings;
  size_t nopenings;
  const tc_scope *changes;
  size_t nchanges;
  const tc_assumption *withs;
  size_t nwiths;
} tc_premise_instance_view;
typedef struct {
  tc_observe_instance observe;
  void *data;
  bool (*premise)(void *data, const tc_premise_instance_view *view);
  tc_call_formation formation;
} tc_replay_observer;

tr_verdict tc_replay_derivation_observing(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                         const tc_call_evidence *nodes, size_t count,
                                         const tc_call_provider *providers, size_t nproviders,
                                         tc_check_computation computed, void *data, size_t *work,
                                         const tc_replay_observer *observer);

/* Check a conditional derivation in the caller's context. The root must
 * record that context, and its names must come from it or the snapshot. */
tr_verdict tc_replay_derivation_under(const tr_state *snapshot, const tc_call_rule *rules, size_t nrules,
                                     const tc_call_evidence *nodes, size_t count,
                                     const tc_assumption *context, size_t ncontext,
                                     const tc_call_provider *providers, size_t nproviders,
                                     tc_check_computation computed, void *data, size_t *work,
                                     const tc_replay_observer *observer);

/* Signature-derived traversal, (traverse J :over SORT :combine all|emit|any)
 * (w11's GSLT/LanguageDef/SignatureTraversal.lean: TraverseAll, expandAllRules,
 * traverseAll_iff_derivableByRules; opening a binder at a fresh name is
 * traverseAll_instantiateAt_iff; any is the dual, traverseCollect_empty_iff_traverseAll).
 * A constructor declares its result sort and, for each argument, how many
 * binders it is under and its sort. A call of J has the input
 * (arguments p_1 ... p_k t): t is walked, the p_i pass through. An argument
 * under binders must be that many binders (TC_CALL_TERM_KIND), and is opened at
 * fresh names. With ALL, J holds of t when it holds of every argument of the
 * target sort; the names a binder opened are assumed, in the traversal's
 * family, to satisfy J, and no other name does (w11 FC-2); the output is
 * (arguments). With EMIT, J answers what any argument of the target sort
 * answers; with ANY, J holds when it holds of some such argument. Heads listed
 * as written, in every arity, keep only the rules the author wrote. A head not
 * declared, of another sort, or with other arities or binder depths gets no
 * rule; a constructor declared twice counts once. The rules are returned for
 * the caller to append to its own. */
typedef struct { uint32_t depth, sort; } tc_field;
typedef struct { const char *head; uint32_t sort; const tc_field *fields; uint32_t nfields; } tc_ctor;
typedef enum { TC_COMBINE_ALL, TC_COMBINE_EMIT, TC_COMBINE_ANY } tc_combine;
typedef struct {
  uint32_t judgment, passed, target;
  tc_combine combine;
  const tc_ctor *ctors;
  size_t nctors;
  const char *const *written;
  size_t nwritten;
  /* ALL: the family of the assumptions that the opened names satisfy J; 0 is the reserved
   * family TC_TRAVERSAL_FAMILY, which no reset or empty of the caller names (w11: family 0 met
   * an empty(0) below binders) */
  uint32_t family;
} tc_traversal;

#define TC_TRAVERSAL_FAMILY UINT32_MAX

/* The binders a traversal opens in one argument: the engine's binder nesting bound (the reference
 * engine's TR_BINDER_DEPTH). An argument declared under more is checked for this many binders, which
 * refuses an argument with fewer as its shape; one that has them all reaches the bound, and the rule
 * ends in TC_CALL_CUTOFF. */
#define TC_TRAVERSAL_MAX_DEPTH 2048u

/* The generated rules (allocated; free with tc_traversal_rules_free). */
size_t tc_traversal_rules(tr_ctx *ctx, const tc_traversal *walk, tc_call_rule **rules);
void tc_traversal_rules_free(tc_call_rule *rules, size_t nrules);

#endif
