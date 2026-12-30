#ifndef CETTA_TRANSFORM_CORE_H
#define CETTA_TRANSFORM_CORE_H

#include "atom.h"
#include "space.h"
#include "native_query.h"
#include "read_log.h"
#include "rule_memory.h"
#include "symbol.h"

#include <stddef.h>

/* The public operation and its evaluator-private names.  Shape recognition
 * is separate from profile/library admission and never evaluates a call. */
typedef enum {
    CETTA_TRANSFORM_NAME_TRANSFORM = 0,
    CETTA_TRANSFORM_NAME_SPLIT,
    CETTA_TRANSFORM_NAME_PROPOSE,
    CETTA_TRANSFORM_NAME_FIRE,
    CETTA_TRANSFORM_NAME_FIRE_INTO,
    CETTA_TRANSFORM_NAME_RUN,
    CETTA_TRANSFORM_NAME_SATURATE,
    CETTA_TRANSFORM_NAME_POSITIVE_CLOSURE,
    CETTA_TRANSFORM_NAME_PREPARE_VIEW,
    /* When a firing is to happen, and the rules that wait for it: the names of
     * the library waiting (waiting_rules.h), which are a program's own until
     * it imports the library. */
    CETTA_TRANSFORM_NAME_AWAIT,
    CETTA_TRANSFORM_NAME_WHENEVER,
    CETTA_TRANSFORM_NAME_CHOOSE,
    CETTA_TRANSFORM_NAME_ELSE,
    CETTA_TRANSFORM_NAME_WAITING,
    CETTA_TRANSFORM_NAME_PAR,
    CETTA_TRANSFORM_NAME_WAKE,
    CETTA_TRANSFORM_NAMES
} CettaTransformName;

/* Symbol ids are cached per thread and per symbol-table incarnation.  Builtin
 * spellings and impossible arities never enter that cache. */
SymbolId cetta_transform_name_id(CettaTransformName name);
bool cetta_transform_call_head_slow(SymbolId head, CettaExprLen arity);
bool cetta_transform_native_call_head_slow(SymbolId head, CettaExprLen arity);
bool cetta_transform_run_call_head_slow(SymbolId head, CettaExprLen arity);
bool cetta_transform_name_head_slow(SymbolId head);
/* PeTTa code: alpha-rename its parameters and bind the renamed variables to
 * VALUES as data. Body syntax is preserved at every argument demand. */
Atom *cetta_transform_bind_code(Arena *arena, Atom *parameters,
                                 Atom *values, Atom *body);

/* Set once a program of the process has imported the library waiting, some of
 * whose names take one argument or any number. */
extern bool cetta_transform_waiting_names;
/* Whether the calling thread's program has. */
bool cetta_library_waiting_imported(void) __attribute__((weak));

static inline bool cetta_transform_arity(CettaExprLen arity) {
    return (arity >= 2u && arity <= 4u) ||
        __builtin_expect(cetta_transform_waiting_names, 0);
}

static inline bool cetta_transform_call_head(SymbolId head, CettaExprLen arity) {
    return cetta_transform_arity(arity) && head != SYMBOL_ID_NONE &&
        !symbol_id_is_builtin(head) &&
        !(symbol_flags(g_symbols, head) & CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME) &&
        cetta_transform_call_head_slow(head, arity);
}

static inline bool cetta_transform_native_call_head(SymbolId head,
                                                    CettaExprLen arity) {
    return cetta_transform_arity(arity) && head != SYMBOL_ID_NONE &&
        !symbol_id_is_builtin(head) &&
        !(symbol_flags(g_symbols, head) & CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME) &&
        cetta_transform_native_call_head_slow(head, arity);
}

static inline bool cetta_transform_run_call_head(SymbolId head,
                                                 CettaExprLen arity) {
    return arity == 4u && head != SYMBOL_ID_NONE &&
        !symbol_id_is_builtin(head) &&
        !(symbol_flags(g_symbols, head) & CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME) &&
        cetta_transform_run_call_head_slow(head, arity);
}

/* CALL is (await F), (whenever F), (choose F ...), (else F K), (par P ...),
 * (waiting S) or (tf:wake LIST RULE), in a program that has imported the library
 * waiting. */
bool cetta_transform_waits_head_slow(SymbolId head, CettaExprLen arity);
/* HEAD is a name of the library waiting in such a program. */
bool cetta_transform_waits_name(SymbolId head) __attribute__((weak));
static inline bool cetta_transform_waits_head(SymbolId head, CettaExprLen arity) {
    return __builtin_expect(cetta_transform_waiting_names, 0) &&
        cetta_transform_waits_head_slow(head, arity);
}

static inline bool cetta_transform_is_run_call(const Atom *call) {
    if (!call || call->kind != ATOM_EXPR || call->expr.len == 0u)
        return false;
    if (cetta_transform_waits_head(atom_head_symbol_id(call), call->expr.len - 1u))
        return true;
    if (call->expr.len != 4u && call->expr.len != 5u)
        return false;
    SymbolId head = atom_head_symbol_id(call);
    return head == cetta_transform_name_id(CETTA_TRANSFORM_NAME_TRANSFORM) ||
        cetta_transform_run_call_head(head, call->expr.len - 1u);
}

static inline bool cetta_transform_name_head(SymbolId head) {
    return head != SYMBOL_ID_NONE && !symbol_id_is_builtin(head) &&
        !(symbol_flags(g_symbols, head) & CETTA_SYMBOL_FLAG_NOT_TRANSFORM_NAME) &&
        cetta_transform_name_head_slow(head);
}

/* One firing of a transform: commit the first kernel candidate of the
 * sources, in proposal order, whose footprint validates, remove its takes and
 * answer (tf:fired INSTANCES).  Proposals use the spaces' occurrence cursors
 * and one trail-backed binding environment.  The native query engine joins
 * eligible legs.  There is no authored fallback: a declined call has no
 * second implementation to run. */

/* The library a firing realizes: the two dialects' libraries differ in how a
 * commit removes a taken atom and in what an error a mutation answers does. */
typedef enum {
    /* lib/petta/lib_transform.metta: takes consume the required equal
     * occurrences; a mutation's error is raised. */
    CETTA_TRANSFORM_DIALECT_PETTA = 0,
    /* lib/lib_transform.metta: remove-atom removes one copy, so a take removes
     * exactly the copies it takes; mutation errors propagate as HE values. */
    CETTA_TRANSFORM_DIALECT_HE,
} CettaTransformDialect;

/* Positive and computed ports in the search and admission interpreters
 * must use the same matching observation of the dialect. */
bool cetta_transform_unify_port(CettaTransformDialect dialect, Arena *arena,
    Atom *left, Atom *right, BindingsBuilder *builder);

typedef enum {
    CETTA_TRANSFORM_DECLINED = 0,
    CETTA_TRANSFORM_FIRED,
    CETTA_TRANSFORM_NONE,
    CETTA_TRANSFORM_ERROR,
    CETTA_TRANSFORM_INTERRUPTED,
} CettaTransformOutcome;

/* Whether ERROR is the error of a firing that did not commit and could not
 * undo all it had done: (Error TEMPLATE (TransformUndoIncomplete CAUSE
 * (lost (SPACE ATOM COPIES) ...) (left (SPACE ATOM COPIES) ...))).  CAUSE is
 * the error the firing met; `lost` lists the copies it took that their space
 * did not take back, `left` the atoms it made that the destination did not
 * give up.  A firing answers it in place of CAUSE alone, so that no atom
 * leaves or stays unnamed; a host that raises errors raises this one. */
bool cetta_transform_error_undo_incomplete(const Atom *error);

/* Process configuration, sampled once per thread.
 * Whether the protocol's decisions are checked is the entry transform.tcalc of
 * checked execution (src/checked.h). */
bool cetta_transform_tcalc_receipts(void);
bool cetta_transform_tcalc_terms(void);

/* The occurrence number survives movement between storage forms.
 * The view guards revalidation. A position is local to the cursor
 * whenever the scan includes a packed relation. */
typedef struct {
    Space *space;
    SpaceReadToken view;
    CettaIndex position;
    Atom *opened;
    bool kept;
    uint64_t number;
} CettaTransformWitness;

typedef struct {
    Space *space;
    SpaceReadToken view;
    Atom *space_ref;
    Atom *pattern;
    Atom *receipt;
    bool take;
    bool exact;
    bool writes; /* the participants of the observed region include takes */
    /* A read of an already answered location. The immutable row is
     * scoped to this call. Rechecking it never invokes the producer. */
    enum {
        CETTA_TRANSFORM_STORED,
        CETTA_TRANSFORM_CALL,
        CETTA_TRANSFORM_ABSENCE,
        CETTA_TRANSFORM_SINGLETON,
        CETTA_TRANSFORM_COLLECTION
    } answered;
    const CettaTransformWitness *witness;
} CettaTransformPort;

typedef struct {
    Atom *left;
    Atom *right;
} CettaTransformEquation;

typedef struct {
    CettaTransformEquation equation;
    bool left_held;
    bool right_held;
} CettaTransformCheck;

typedef struct {
    CettaTransformDialect dialect;
    /* A static licence: every equation of this firing is an already solved
     * matching equation, so no additional tell can justify a check. */
    bool checks_before_tells;
    const CettaTransformPort *ports;
    size_t port_count;
    const CettaTransformEquation *equations;
    size_t equation_count;
    const CettaTransformCheck *checks;
    size_t check_count;
    Atom *publication;
    Atom *const *expected;
    size_t expected_count; /* zero for the common kernel of an empty extension */
    void *context;
    bool (*spend)(void *, uint64_t);
    /* A synchronous loan from the successful match of these exact witnessed
     * occurrences, under their captured Space versions. It establishes the
     * firing protocol's already-unified matching precondition. Nothing
     * retains it after the decision; callers may unwind afterwards. */
    const Bindings *principal;
} CettaTransformFiring;

/* A whole occurrence selected in a transaction's private space. A
 * position is meaningful only in the unchanged view that supplied it. */
typedef struct {
    Space *space;
    CettaIndex position;
    Atom *stored;
} CettaTransformSelection;

/* Private single-cut plans of whole reads/takes and absence tests.
 * One entry per conjunct: one-based logical slot, zero for absence.
 * Capture allocates slots in the answer arena, meaningful only on FIRED.
 * Replay pins positive enumeration. The host may certify a surviving
 * prefix of the same private bag under the same interpretation and
 * route; zero requires full guard scans. Not a user-supplied receipt. */
typedef struct {
    CettaIndex *slots;
    size_t len;
    bool replay;
    CettaCount old_prefix;
} CettaTransformRoute;

/* An optional binding theory for the same occurrence/guard/commit protocol.
 * Match results are 1 (solved), 0 (refuted), 2 (residual), -1 (interrupted).
 * Residual and interrupted results must record their cause in the host. */
typedef struct {
    int (*open_atom)(void *, Arena *, BindingsBuilder *, Atom *, Atom **);
    int (*unify)(void *, Arena *, BindingsBuilder *, Atom *, Atom *);
    /* The loaned builder is still under the candidate's checkpoint.
     * Refine before continuing. With a non-NULL scope settle the
     * conditions for that observation, either a local witness or the
     * complete publication. ERROR carries a language-level refusal. */
    int (*refine)(void *, Arena *, BindingsBuilder *, Atom *scope,
                  bool publication, Atom **error);
    Atom *(*capture)(void *, Arena *, Atom *, const Bindings *);
    /* Borrow each stored read/take occurrence of the selected firing before
     * its effects. SIZE_MAX denotes the common kernel, otherwise the index
     * is that of the retained extension in the publication. */
    bool (*selected_occurrence)(void *, Atom *, size_t);
    /* A pure admission check on several publications and their borrowed
     * footprint. It discards its observations on every outcome. */
    int (*compatible_publications)(void *, Atom *const *, size_t);
    /* Resource accounting uses live space identity and exact stored atoms. */
    bool exact_occurrences;
    /* Optional for hosts that stage the whole firing privately. The array
     * describes all whole takes together before any indices can shift.
     * Failure discards the entire staged image. */
    Atom *(*take_selected)(void *, const CettaTransformSelection *, size_t);
    CettaTransformRoute *route;
    /* A positive result licenses the resolved key only as a necessary
     * occurrence filter. Zero asks for an unrestricted scan, negative
     * means the host interrupted. All candidates still open and unify. */
    int (*indexable)(void *, Space *, const Bindings *, Atom *, Atom *);
} CettaTransformLogic;

/* A take of a firing, as the admission of its makes reads it: COPIES of
 * ATOM leave SPACE. */
typedef struct {
    Space *space;
    Atom *atom;
    size_t copies;
} CettaTransformTake;

/* What the destination does with a make, as its admission foresees it: add
 * the atom; add nothing, holding it (or a variant of it) already; or put it
 * in DISPLACED's place (a map's replace policy).  An undo of the make takes
 * away what it added, nothing, or puts DISPLACED back in that place. */
typedef enum {
    CETTA_TRANSFORM_MAKE_ADDS = 0,
    CETTA_TRANSFORM_MAKE_HOLDS,
    CETTA_TRANSFORM_MAKE_DISPLACES,
} CettaTransformMakeEffect;
typedef struct {
    CettaTransformMakeEffect effect;
    Atom *displaced;
} CettaTransformMake;

/* During proposal the continuation of an answer can itself touch the
 * store. Returning false ends the walk with the visitor's error. */
typedef bool (*CettaTransformReply)(void *data, Atom *value, Atom *given);

struct CettaEvalReadScope;

/* What became of a step (CettaTransformSteps.commit). */
typedef enum {
    CETTA_TRANSFORM_STEP_STANDS = 0, /* all it did is done, at one moment */
    CETTA_TRANSFORM_STEP_LOST,       /* what it read had changed: nothing is */
    CETTA_TRANSFORM_STEP_BROKEN,     /* the evaluation is ending: nothing is */
} CettaTransformStepFate;

/* A search for candidates, or a firing, whose questions run code, as one step
 * among other branches.  From enter to rest the thread is inside it: what the
 * code writes, names and prints is the step's own, seen by what the step reads
 * afterwards and by nobody else, until commit does all of it at one moment or
 * none of it.  A step that another branch came before is begun again, and so
 * no code's effect is seen more often than a decided step asked for it. */
typedef struct {
    /* A new step, not entered yet; NULL where the call needs none of its own:
     * no other branch runs, or the thread is inside a transaction, whose step
     * this belongs to.  GOES_ON: its code runs to its end even once the step
     * has been told, since what it finds is of use all the same. */
    void *(*open)(void *context, bool goes_on);
    /* Inside from here on, where it is not already.  False where the host
     * cannot begin the step, which it has recorded. */
    bool (*enter)(void *step);
    void (*rest)(void *step);
    /* What the step has asked so far; it has been entered. */
    CettaLook *(*look)(void *step);
    /* Whether another branch has changed an answer, and nothing else is
     * ending the evaluation. */
    bool (*told)(void *step);
    /* Whether it did anything that others do not see yet. */
    bool (*acted)(void *step);
    /* The step is decided, with the thread holding nothing, and at rest.  One
     * that is BROKEN and yet no end of the evaluation has an *ERROR, in ARENA,
     * that names SOURCE.  LANDED, where it is given, is called with CONTEXT if
     * the step stands: all of it is done, its copies are still there, and
     * nobody can change yet what the step asked.  False: out of memory. */
    CettaTransformStepFate (*commit)(void *step, Atom *source, Arena *arena,
                                     Atom **error, bool (*landed)(void *context),
                                     void *context);
    /* Nothing of it has happened, and enter begins it anew. */
    void (*again)(void *step);
    /* DROPPED, a step begun inside this one, will not be committed; what it
     * has done where no step can take it back is this one's now. */
    void (*take_over)(void *step, void *dropped);
    /* The step is over; what was not committed has not happened. */
    void (*close)(void *step);
} CettaTransformSteps;

/* What stands for a space in a step that has written to it
 * (CettaTransformHost.step_copy). */
typedef struct {
    Space *space;
    const SpaceEntry *changes;   /* all of them, since it was as the space is */
    bool changed;
    /* How often the program of the space has changed in it, and in those that
     * it is a copy of within the step. */
    uint64_t program;
} CettaTransformCopy;

typedef struct {
    void *context;
    CettaTransformDialect dialect;
    /* The session imported the module part (lib/part.metta): a read or a
     * take of (part:match P) or (part:match P A) reads parts.  Such a
     * conjunct meets every part of every stored atom of its space, at every
     * path a path may enter (term_parts.h), the atom itself first, in
     * preorder; P is matched against the part, and A against its address
     * (ATOM PATH), PATH the list of its positions counted as index-atom
     * counts them.  The match is one way: a variable of P or A binds only
     * to a value, and a stored variable is never bound.  A part that holds
     * a variable is not met, since meeting it would narrow an unknown
     * (narrowing is a choice of its own, never this match's default); its
     * own parts that hold none are met.  Where A is given, the address
     * binds the stored atom, so an atom that holds a variable is not met at
     * any part.  A part that holds none meets P as a read matches a stored
     * atom, by the dialect's equality: under HE 1 meets 1.0.  The stored
     * atoms are those the space's containment index says may hold a part
     * P meets, where P fixes a key (transform_core.c), in the order every
     * atom is read.  A read of a part reads its atom.  A take of a part
     * replaces it where it stands, by the atom the firing makes for it: a
     * firing's takes of parts, in the order its footprint holds them, are
     * filled one each by the atoms its template makes, and a firing whose
     * numbers differ, or that names a destination, answers an error.  The
     * parts it takes from equal atoms are parts of as few occurrences as
     * their paths allow, each joining the first whose parts are all apart
     * from it; each occurrence is one take of its atom (with the takes and
     * reads of that atom, it needs as many copies), edited at the commit,
     * after the takes, by one batch (space_edit_occurrence) in an occurrence
     * of the space's own; its refusals are asked first, with the firing's
     * other writes, as a take of the atom and a make of its new version, and
     * its occurrence is found then too.  Without the module, (part:match P)
     * is an ordinary pattern. */
    bool parts;
    /* The host can check all of this firing's takes and makes without
     * waiting on another branch. Keep these checks in the selection step,
     * so competing consumers see either the original state or the result.
     * By default the host's admissions run outside the firing's own space
     * guards, with owned values, before a final validation. */
    bool admit_in_step;
    /* Optional persistent caller knowledge. Candidate-local extensions are
     * still isolated by the common trail and never mutate this loan. */
    const Bindings *environment;
    const CettaTransformLogic *logic;
    /* Optional owned image of the winning kernel of an all-firing.
     * Its extension firings each carry their own full binding image. */
    Atom **extension_basis_out;
    /* Pure lookup of the space named by a conjunct. It may be queried during
     * planning and again after earlier bindings/effects. False for an operand
     * that names no space; true with *space_out NULL for a location that
     * holds no space yet, which reads as empty. */
    bool (*resolve_space)(void *context, Atom *space_ref, Space **space_out);
    /* Optional. While HOLD is in force resolve_space answers each name as it
     * did when the hold began, whatever another branch names meanwhile. */
    void (*hold_names)(void *context, bool hold);
    /* Optional. The space a write addressed to SPACE lands in, where that is
     * another one, as for a name import-as! gave a module. */
    Space *(*write_lands)(void *context, Space *space);
    /* Optional: the steps of a search or a firing whose code can act while
     * other branches do. */
    const CettaTransformSteps *steps;
    /* Optional. What stands for SPACE in the step or the transaction that the
     * thread is inside: what it reads there, or, where it WRITES, the copy its
     * writes go to, made now if there is none.  NULL where none can be made. */
    Space *(*step_space)(void *context, Space *space, bool writes);
    /* Optional. Whether a *COPY, which is not SPACE itself, stands for SPACE in
     * the thread's step; for NULL, whether the thread is in a step. */
    bool (*step_copy)(void *context, Space *space, CettaTransformCopy *copy);
    /* Use the caller's remove-atom and add-atom operations. Each returns
     * NULL on success or the error raised by the builtin. */
    Atom *(*remove_atom)(void *context, Atom *space_ref, Atom *atom);
    Atom *(*add_atom)(void *context, Atom *space_ref, Atom *atom);
    /* Optional. Check whether add-atom would refuse ATOM before writing.
     * Return NULL if no refusal can be detected yet. A firing checks
     * every proposed addition before taking any atoms. If an addition
     * then fails, the firing attempts to restore the previous contents. */
    Atom *(*admit_add)(void *context, Atom *space_ref, Atom *atom);
    /* Optional. Check whether remove-atom would refuse ATOM before
     * removing it. Return NULL if no refusal can be detected yet.
     * All takes pass this check before the first removal. A refusal here
     * leaves the same occurrences in the same positions. On a later
     * failure, add_atom restores copies already taken. The firing's error
     * names any copies that could not be restored
     * (cetta_transform_error_undo_incomplete). */
    Atom *(*admit_take)(void *context, Atom *space_ref, Atom *atom);
    /* Optional. After admit_add passes each addition, check them together
     * before removing anything. Apply add-atom's rules to the contents
     * SPACE would have after TAKES and each preceding addition. For
     * example, a map space refuses a key another atom already holds
     * (space_admits_firing). Return NULL if no refusal is detectable.
     * EFFECTS, one for each make and each
     * CETTA_TRANSFORM_MAKE_ADDS when asked, says what an admitted make will
     * do, so that an undo restores exactly what it changed. */
    Atom *(*admit_makes)(void *context, Atom *space_ref, Atom *const *made,
                         size_t made_count, const CettaTransformTake *takes,
                         size_t take_count, CettaTransformMake *effects);
    /* A firing's exact take, independent of the public pattern selector:
     * COPIES stored atoms that are ATOM
     * leave SPACE, the first by position.  A stored atom is ATOM when it is
     * the same atom or, for an atom with variables, the same but for their
     * names; one ATOM only unifies with stays.  NULL, or the error answered
     * when SPACE holds fewer, with nothing removed. */
    Atom *(*take_atom)(void *context, Atom *space_ref, Atom *atom,
                       size_t copies);
    /* Optional prepared take.  True retains a completed selection of COPIES
     * stored atoms that are ATOM, with how many SPACE holds, through an
     * uninterrupted first publication; false declines reuse and keeps the
     * ordinary validate/take path.  Commit consumes the handle; discard
     * releases an unused or invalid candidate. */
    bool (*prepare_take)(void *context, Atom *space_ref, Atom *atom,
                         size_t copies, void **prepared_out,
                         size_t *stored_out);
    Atom *(*commit_take)(void *context, void *prepared);
    void (*discard_take)(void *context, void *prepared);
    /* Results of a let's code, in order. HE Error values stay in the list
     * for its normal-value preference and error multiplicity; a PeTTa raise
     * or interrupted host evaluation returns false with *error_out set.
     * The caller frees the returned result and givens arrays; their Atom
     * payloads belong to the supplied arena.
     * Bound source variables arrive protected, as the dialect requires. */
    bool (*evaluate)(void *context, Arena *a, Atom *expression,
                     Atom ***results_out, size_t *len_out, Atom **error_out);
    /* Optional.  The same results for the code as the transform holds it,
     * its variables read from BINDINGS, where evaluate is given the code
     * with their values written in.  The code is then one term for every
     * candidate of a firing, which the host need translate once.
     * VARIABLES, when not NULL, is the tuple of the variables the code holds
     * that BINDINGS leaves unbound, which its evaluation may bind: then
     * *givens_out holds, for each result, that tuple as its evaluation left
     * it. */
    bool (*evaluate_bound)(void *context, Arena *a, Atom *expression,
                           const Bindings *bindings, Atom *variables,
                           Atom ***results_out, Atom ***givens_out,
                           size_t *len_out, Atom **error_out);
    /* Optional. Like evaluate_bound, but call REPLY for each solution
     * before seeking its successor. Preserve joint variable identity
     * between the returned value and its tuple of input bindings. */
    bool (*visit_bound)(void *context, Arena *a, Atom *expression,
                        const Bindings *bindings, Atom *variables,
                        CettaTransformReply reply, void *data, Atom **error_out);
    /* Optional. Ask a let's code again, as visit_bound asked it, when its
     * firing is about to commit and something it read has changed: call
     * REPLY for each answer it has now, until REPLY returns false. The
     * question asked may only look (CettaEvalReadScope.looks): where the
     * code would do something it is stopped, and has no answer. False, with
     * *error_out set, only when the evaluation was interrupted. */
    bool (*ask_again)(void *context, Arena *a, Atom *expression,
                      const Bindings *bindings, Atom *variables,
                      CettaTransformReply reply, void *data, Atom **error_out);
    /* Optional.  A let that is a test of integers, as the comparison a
     * join of the conjuncts before it can make while it joins
     * (CettaNativeQueryFilter): the let passes exactly where the
     * comparison is met, wherever every value compared is an integer the
     * join can read; for any other value the join declines and the let is
     * evaluated.  False for a let that is no such test. */
    bool (*guard_filter)(void *context, Arena *a, Atom *pattern,
                         Atom *expression, CettaNativeQueryFilter *filter);
    /* Optional native-work meter. Refusal records an incomplete episode in
     * the host; it is never an empty answer or permission to retry elsewhere.
     * A firing reserves its commit step before any store mutation. */
    bool (*spend)(void *context, uint64_t work);
    /* With no quantitative fuel bound, the decision carrier may do its own
     * work while the spend callback still checks for cancellation. */
    bool spend_poll_only;
    /* An equation guard whose operands are held data and whose operation is
     * the unmodified equality builtin. False retains the general code path. */
    bool (*equation_check)(void *context, Atom *pattern, Atom *expression,
                           CettaTransformCheck *check);
    bool (*equation_value)(void *context, Atom *value, bool held);
    /* Optional admission backend. It checks the read selection and
     * publication under this request's configuration. FIRED certifies
     * admission only. The host owns publication and can check it separately.
     * DECLINED is a carrier refusal; INTERRUPTED decides no firing. */
    CettaTransformOutcome (*decide_firing)(void *context, Arena *arena,
        const CettaTransformFiring *firing, Atom **error);
    /* Optional borrowing hooks, paired around actual service execution.
     * The owner retains the program until the run closes. The hooks do
     * not grant authority to speculate or publish. */
    Space *program;
    void (*read_enter)(struct CettaEvalReadScope *);
    void (*read_leave)(struct CettaEvalReadScope *);
    /* Optional.  Asked before a firing takes or makes anything: false where the code
     * around it may only look. */
    bool (*may_write)(void);
    /* A nested Transform is a query of its source spaces, even when
     * no row is returned to its enclosing service. */
    void (*observe_query)(Space *space, Atom *ref, Atom *pattern);
    /* The table that the thread's named states are set in: its step's own until
     * that is decided, and no other thread's. */
    Registry *(*named_registry)(void);
    /* Where what functions remember stands (CettaEvalReadScope.remembered). */
    uint64_t (*memory)(void);
    /* Where an enclosing observer is told what each answer rests on, or NULL
     * (CettaEvalReadScope.log).  A firing rests on what it was validated
     * against: the copies of the stored atoms it met, its conditions and what
     * the code of its lets read on the way to it. */
    CettaReadLog *reads;
    /* An unselected rule. The search returns the actual occurrences
     * and its publication in the loan arena. The host still owns the
     * transaction and must revalidate the read cut before writing. */
    CettaTransformOutcome (*find_firing)(Arena *arena,
        const CettaTransformFiring *firing, CettaTransformWitness *selection, Atom **value);
    /* A call with no effect, error, or suspended answer if both supplied
     * operands are immediate signed 32-bit integers. Inspect only. */
    bool (*total_i32)(void *context, Arena *arena, Atom *call, Atom **operands);
} CettaTransformHost;

/* `call` is (tf:fire SPACE CONJUNCTS TEMPLATE), or (tf:fire-into SPACE
 * CONJUNCTS TEMPLATE DESTINATION), whose instances are added to DESTINATION
 * after the commit and whose answer is how many, with its arguments as data.
 * Nothing is evaluated or removed before the call is admitted. */
CettaTransformOutcome cetta_transform_fire(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out);

/* The same step from normalized sources. TARGET selects counted publication
 * into a space. Scoped hosts can receive the firing packet and publish it in
 * their own world. */
CettaTransformOutcome cetta_transform_step(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *target,
    const CettaTransformHost *host, Atom **answer_out);

/* Scoped hosts can keep one proposal per runnable branch. Recheck that
 * proposal against the current store at the same cut as a streamed run. */
CettaTransformOutcome cetta_transform_step_guided(
    Arena *a, Atom *space, Atom *sources, Atom *template_atom, Atom *guide,
    const CettaTransformHost *host, Atom **answer_out);

/* Project a normalized, single-space read plan onto its match pattern.
 * A NULL pattern leaves the plan with the general firing protocol. */
bool cetta_transform_read_pattern(Arena *a, Atom *sources, Atom **pattern);

/* The names cands and pin correspond to proposals/guided in
 * Languages/MeTTa/PeTTa/LibTransform.lean.
 * `call` is (tf:propose SPACE CONJUNCTS TEMPLATE): the kernel's matches
 * against the store at the call, *answer_out the expression of each
 * (tf:cand GUIDE), its read, take and unique entries (MODE SPACE ATOM) in
 * conjunct order.  The order of the proposals is free, as a space's answers
 * are.  FIRED, ERROR when code a `let` ran answered an error, or DECLINED. */
CettaTransformOutcome cetta_transform_propose(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out);
/* The explicit materializing walker, used by ineligible sources and as the
 * first-answer differential reference. */
CettaTransformOutcome cetta_transform_propose_eager(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    Atom **answer_out);

/* Evaluator-private resumable entry proposals.  Admission is restricted to a
 * static, effect-free run of read/take conjuncts.  Each FIRED result is one
 * independently owned (tf:cand GUIDE); NONE is exhaustion, DECLINED is a
 * pre-publication refusal, and ERROR/INTERRUPTED retain their usual meanings.
 * No cursor atom or other public language object is exposed. */
typedef struct CettaTransformCandidateCursor CettaTransformCandidateCursor;
bool cetta_transform_candidate_cursor_open(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    CettaTransformCandidateCursor **cursor_out);
CettaTransformOutcome cetta_transform_candidate_cursor_next(
    CettaTransformCandidateCursor *cursor, Atom **proposal_out);
void cetta_transform_candidate_cursor_close(
    CettaTransformCandidateCursor *cursor);

/* Whether SOURCES take a part, (take [S] (part:match P [A])), read as the
 * planner reads them where the module part is imported (CettaTransformHost
 * parts).  A firing of such a transform makes its template's instances as
 * data into the parts it takes, as a destination receives its atoms, so its
 * template is not protected for the caller (cetta_transform_prepare). */
bool cetta_transform_sources_take_parts(const Atom *sources);
/* A firing of SOURCES may take something. */
bool cetta_transform_sources_take(const Atom *sources);

/* The one of SOURCES that no transform reads, such as (take); NULL where each is
 * well formed. */
Atom *cetta_transform_malformed_source(Arena *work, Atom *sources);

/* Prepare a public transform for the native step.  `work` owns the returned
 * conjuncts and template. PeTTa protects caller templates and syntax-only
 * let evaluators; bound code reads its variables from the firing's value
 * environment. For a single protected template parameters_out, when
 * requested, receives its source variables in outer-to-inner let order.
 * HE keeps its conjuncts in the data wrapper tf:cs. */
bool cetta_transform_prepare(Arena *work, Atom *sources, Atom *template_atom,
                             CettaTransformDialect dialect, bool caller,
                             bool bound_code, Atom **parameters_out,
                             Atom **conjuncts_out, Atom **template_out,
                             Atom **error_out);

/* In PeTTa what a variable holds is data: a function's body that names it
 * doesn't run it, nor does match.  CALL is a call of transform, or of a word
 * that says when transforms fire, just before the variables around it are
 * replaced by what they hold, which READ tells.  In the code that is written
 * in it, the body and the questions, a variable that holds an expression gets
 * a let of its own, (let $v (quote $v) CODE), so that the value and the code
 * stay apart: the call may then fire at once or be kept in a space, as text,
 * and it means the same.  Some values may stand in their places by now; PLAN,
 * which describes the call as it was written, or NULL, tells which.  CALL
 * itself where nothing of the kind is there, NULL where memory ran out. */
struct PettaPlanNode;
Atom *cetta_transform_keep_values(Arena *a, Atom *call, const struct PettaPlanNode *plan,
                                  Atom *(*read)(void *context, Atom *variable),
                                  void *context);

/* The same for CODE itself, a text that PLAN describes, before it is rewritten or run without
 * that plan. */
Atom *cetta_code_keep_values(Arena *a, Atom *code, const struct PettaPlanNode *plan);

/* A prepared transform continues one publication at a time. Its inputs and
 * host outlive it. The return is borrowed until the next step or close.
 * TARGET is non-null only for a destination in the store. */
typedef struct CettaTransformRun CettaTransformRun;
typedef enum {
    CETTA_TRANSFORM_STREAM,
    CETTA_TRANSFORM_FIRST,
    CETTA_TRANSFORM_COLLECT,
    /* A directly observed PeTTa take or destination gets one firing.
     * The consumer can still ask for the first answer of that firing. */
    CETTA_TRANSFORM_FIRST_FIRING,
    /* One firing, whether it takes anything or not. */
    CETTA_TRANSFORM_ONE_FIRING,
} CettaTransformDemand;

typedef enum {
    CETTA_TRANSFORM_PENDING = 0,
    CETTA_TRANSFORM_EXHAUSTED,
    CETTA_TRANSFORM_SELECTED_FIRING_COMPLETE,
    CETTA_TRANSFORM_INCOMPLETE,
} CettaTransformCompletion;

typedef struct {
    CettaTransformDemand demand;
    CettaTransformCompletion completion;
    CettaTransformOutcome stop;
    bool undecided;   /* nothing fires, but something may yet of what others claim: who
                       * looks around the run looks again */
} CettaTransformObservation;

CettaTransformRun *cetta_transform_run_open(
    Atom *space, Atom *conjuncts, Atom *instance, Atom *target,
    const CettaTransformHost *host, CettaTransformDemand demand);
/* RUN, which has not begun, is the turn of a rule that waits as ATOM, which is
 * ROW of LIST: each of its firings also takes that very atom, or reads it where
 * the rule STAYS, so a rule that has been taken away does not fire, and one that
 * fires once is gone with its firing.  One that stays has a MEMORY of the
 * firings that took nothing, if it has its turn: none of them happens a second
 * time, and a run that takes nothing at all goes on to every one that is new. */
void cetta_transform_run_rule(CettaTransformRun *run, Atom *list, Atom *atom,
                              AtomId row, bool stays, RuleMemory *memory);
/* Whoever runs RUN, which has not begun, looks again himself, as often as LOOK, the look
 * of a rule or NULL, is told: the search does not stay for what another step keeps. */
void cetta_transform_run_rests(CettaTransformRun *run, CettaLook *look);
/* Whether RUN, asked to fire once, goes on after its first firing. */
bool cetta_transform_run_goes_on(const CettaTransformRun *run);
/* Whether the answer that RUN gave last is known to be its last. */
bool cetta_transform_run_has_answered(const CettaTransformRun *run);
CettaTransformOutcome cetta_transform_run_next(CettaTransformRun *run, Atom **value);
/* Observe the requested completion without advancing the cursor or spending
 * source work. An exhausted iteration retains its actual terminal reason. */
CettaTransformObservation cetta_transform_run_observation(const CettaTransformRun *run);
void cetta_transform_run_close(CettaTransformRun *run);

Atom *cetta_transform_split(Arena *a, Atom *call,
                            CettaTransformDialect dialect);

/* `call` is (transform SPACE SOURCES TEMPLATE) or (transform SPACE SOURCES
 * TEMPLATE DESTINATION) with DESTINATION a space, as tf:run runs it under an
 * observer that collects every answer: each branch in turn fires on the store
 * the branches before it left.  FIRED with *collection_out the expression of
 * the answers: TEMPLATE's instances, as data, or each branch's routed count;
 * NONE never; ERROR with *collection_out the error; DECLINED before any
 * branch fired. HE uses the ordinary evaluator's branch/error selection
 * over native candidates and firings instead of this PeTTa batch shortcut. */
CettaTransformOutcome cetta_transform_collect(
    Space *program, Arena *a, Atom *call, const CettaTransformHost *host,
    bool count_only, Atom **collection_out, uint64_t *count_out);

/* How the read-only step reads. */
typedef enum {
    /* Occurrence order: a caller that continues each answer before the next. */
    CETTA_STEP_READS_ORDERED = 0,
    /* A bag: the caller takes every answer, so their order is free; atoms the
     * native query engine declines are read by the occurrence cursors. */
    CETTA_STEP_READS_BAG,
    /* A bag the native query engine answers alone: anything it declines,
     * the step declines, for a caller whose ordinary path answers then. */
    CETTA_STEP_READS_ENGINE,
} CettaStepReads;

/* match as the step with reads only: (match SPACE PATTERN TEMPLATE)'s
 * answers, each read of PATTERN (or of each part of a conjunction) on the
 * store at the call answering TEMPLATE's instance as data.  FIRED, or
 * INTERRUPTED when its meter stops, or DECLINED before reading.
 * Count-only callers receive the number without an owned result bag. */
CettaTransformOutcome cetta_transform_reads(
    const CettaTransformHost *host, Arena *a, Atom *space, Atom *pattern,
    Atom *template_atom, CettaStepReads mode, bool count_only, Atom **collection_out,
    uint64_t *count_out);

#endif /* CETTA_TRANSFORM_CORE_H */
