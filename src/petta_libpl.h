#ifndef CETTA_PETTA_LIBPL_H
#define CETTA_PETTA_LIBPL_H

#include "delay_service.h"
#include "call_outcome.h"
#include "eval.h"
#include "lib_prolog.h"
#include "petta_semantics.h"

/* translatePredicate puts the predicate in the compiled goal sequence
 * without binding the expression's own result. callPredicate has an
 * explicit result argument containing the success value. */
static inline Atom *petta_libpl_predicate_result(Arena *arena, PeTTaForm form) {
    return form == PETTA_FORM_TRANSLATE_PREDICATE
        ? atom_var_with_id(arena, "$", fresh_var_id())
        : petta_semantics_success_value(arena);
}

/* A value already demanded as a Predicate carries the internal
 * compound tag. A woken goal can also have the source wrapper. */
static inline bool petta_libpl_predicate_body(Atom *value, Atom **body) {
    if (!value || !body)
        return false;
    if (atom_petta_prolog_compound_body(value, body) || atom_prolog_compound_body(value, body))
        return true;
    if (value->kind != ATOM_EXPR || value->expr.len != 2 ||
        !atom_is_symbol(value->expr.elems[0], "Predicate"))
        return false;
    *body = value->expr.elems[1];
    return *body != NULL;
}

static inline Atom *petta_libpl_error(Arena *arena, Atom *thrown) {
    Atom *head = atom_symbol(arena, "Error");
    if (!thrown || !head)
        return NULL;
    Atom *compound = NULL;
    if (atom_petta_prolog_compound_body(thrown, &compound) && compound)
        thrown = compound;
    if (thrown->kind == ATOM_EXPR && thrown->expr.len == 3u &&
        atom_is_symbol(thrown->expr.elems[0], "error")) {
        return atom_expr3(arena, head,
                          thrown->expr.elems[1], thrown->expr.elems[2]);
    }
    return atom_expr2(arena, head, thrown);
}

/* A predicate call inherits just the delayed goals connected to its
 * arguments. Each answer replaces those goals with its own residuals. */
typedef struct PettaLibplDelay {
    const CettaDelayService *service;
    Atom *carried;
    Atom **carried_vars;
    size_t carried_len;
} PettaLibplDelay;

bool petta_libpl_delay_collect(PettaLibplDelay *, Arena *, const Bindings *, Atom *);
bool petta_libpl_delay_packet(const PettaLibplDelay *, Arena *, Atom *, Atom **);
/* Pure observation of a captured answer under a proposed extension.
 * A decision is true (1), refuted (0), still open (2) or interrupted
 * (-1). No effectful goal is called while testing a proposal. */
Atom *petta_libpl_delay_checks(Arena *, Atom *components);
/* A posted predicate on a new binding. 0 rejects the binding, 1
 * discharges it, 2 requires the provider, -1 is resource failure. */
int petta_libpl_check_wake(Arena *, const Bindings *, Atom *);
int petta_libpl_delay_refine(Arena *, BindingsBuilder *, Atom *checks,
                             Atom *scope, bool publication, Atom **error);

PeTTaNamedArity petta_libpl_named_arity(
    CettaLibPrologRuntime *runtime, SymbolId head,
    CettaExprLen supplied);

/* petta_libpl_named_arity restricted to the reference library's functions
 * that have no effect (they read only their arguments): unknown for every
 * other name, including a reference name an explicit import took over. */
PeTTaNamedArity petta_libpl_effect_free_named_arity(
    CettaLibPrologRuntime *runtime, SymbolId head,
    CettaExprLen supplied);

/*
 * Monotone identity for the CeTTa-side foreign import and capability
 * namespace (import_prolog_function, consult/loaders, mutations of imported
 * or bridge predicates, bridge overrides, and imported arity-set changes).
 * Reading it does not initialize an SWI engine.
 */
uint64_t petta_libpl_capability_revision(
    const CettaLibPrologRuntime *runtime);
CettaLibPrologReadToken petta_libpl_capability_token(
    const CettaLibPrologRuntime *runtime);
/* The same identity as one number wherever it is asked.  Whoever holds a space may read
 * only what the engine has published, and petta_libpl_capability_revision counts that
 * then: such a number says nothing beside one that was taken before.  This one is for what
 * is asked first, and compared while spaces are held. */
uint64_t petta_libpl_namespace_revision(const CettaLibPrologRuntime *runtime);

/* A native continuation can move between an observer under a space guard
 * and the thread running the engine. Pin both clocks across that move.
 * Sampling them neither prepares nor enters the engine. */
typedef struct {
    uint64_t live_table;
    uint64_t publications;
} PettaLibplCaptureRevisions;
PettaLibplCaptureRevisions petta_libpl_capture_revisions(
    const CettaLibPrologRuntime *runtime);

/*
 * Monotone identity for the embedded Prolog engine's live predicate table.
 * Advances conservatively on Prolog calls and database mutations that may
 * change predicates in SWI without touching CeTTa's import namespace.
 * Caches that consult SWI's live table (probes including misses, live arity
 * reads, predicate_defined, standard_function_current) key on this revision.
 */
uint64_t petta_libpl_live_table_revision(
    const CettaLibPrologRuntime *runtime);

/*
 * Thread-local counter incremented whenever this thread reads SWI's live
 * predicate table (or reuses an intermediate cached verdict derived from it).
 * Comparing counts around compilation or admission decides whether the
 * produced cache entry depends on petta_libpl_live_table_revision.
 */
uint64_t petta_libpl_live_table_read_count(void);
void petta_libpl_record_live_table_read(void);

/* PeTTa's function table, fun/1, which the runtime keeps in its engine as
 * the reference's prelude does: every name CeTTa treats as a function is in
 * it while the program has not edited it.  The table's readers see the
 * names the program has taken out (petta_semantics_function_withdrawn).
 * NULL without an engine. */
PeTTaFunctionTable *petta_libpl_function_table(
    CettaLibPrologRuntime *runtime);

/* States of the Prolog eval/2 bridge allocated and not yet released, over
 * every runtime: zero whenever no eval/2 call is running or holds pending
 * answers.  Zero in a build without Prolog. */
uint64_t petta_libpl_eval_states_live(void);

/*
 * Plan-time resolution of a source application head against the live
 * engine, mirroring the reference translator: a name current_predicate/1
 * enumerates (or an arity/2 atom declares) is registered as an import on
 * first proof of existence, so every runtime seam afterwards sees it
 * through the ordinary registry.  Data positions never consult this — the
 * reference calls engine predicates only where it compiles calls.
 */
PeTTaNamedArity petta_libpl_named_arity_including_resolved(
    CettaLibPrologRuntime *runtime, SymbolId head,
    CettaExprLen supplied);
PeTTaNamedArity petta_libpl_named_arity_resolving(
    CettaLibPrologRuntime *runtime, SymbolId head,
    CettaExprLen supplied);

/* Ordered occurrences from one changed predicate. Each occurrence is either
 * a borrowed syntax atom or an immutable literal id in the sink's universe.
 * The two representations never stand for two occurrences. The sink owns
 * retained syntax before this synchronous visit returns. */
typedef struct {
    Arena *arena;
    Atom **atoms;
    const AtomId *literal_ids;
    uint32_t count;
} PettaLibplStaticAtoms;

/* Begin is delivered once before the clause query opens. A sink may supply
 * its universe to admit ground literal data directly; NULL requires syntax
 * for every atom. Equations, declarations, callables and non-literal terms
 * always use syntax. An open clause query owns the borrowed atom batch. */
typedef bool (*PettaLibplStaticPredicateVisit)(
    void *context, Atom *target, CettaExprLen length, bool multifile,
    bool begin, TermUniverse **literal_universe,
    const PettaLibplStaticAtoms *batch);

/* static-import! (SWI-PeTTa's lib_import): load `file`, relative to the
 * working directory, as the reference's importer does, from its .qlf, else its
 * .pl compiled to one, else its .metta converted to both, consulting it into
 * the one module that holds the session's imported files, so SWI's consult
 * rules decide the facts (a reload, a multifile predicate's facts gathered, a
 * redefinition); then visit each predicate the load changed (a file converted
 * for one space keeps that space), in synchronous batches. `end` is RAISED with the
 * error loading raised.  False when no Prolog is available, or a visit
 * declines. */
bool petta_libpl_static_import(
    CettaLibPrologRuntime *runtime, Arena *arena, SymbolId space,
    const char *file, PettaLibplStaticPredicateVisit visit, void *context,
    CettaCallOutcome *end);

/* Whether static-import! finds `file` as its load would, from its .qlf, its
 * .pl or its .metta, relative to the working directory, loading nothing;
 * `end` is RAISED with the error the load raises when none is there (the
 * .metta's existence error from open/3).  False when it is not found or no
 * Prolog is available. */
bool petta_libpl_static_import_source(
    CettaLibPrologRuntime *runtime, Arena *arena, const char *file,
    CettaCallOutcome *end);

/* SWI's warning that a load redefined the static procedure name/arity, as
 * its consult prints it: atoms a space held that a static-import! load
 * redefined. */
void petta_libpl_warn_redefined(
    CettaLibPrologRuntime *runtime, SymbolId name, size_t arity);

/* Whether the embedded Prolog defines the predicate name/arity now
 * (current_predicate/1), registering nothing.  An engine this runtime has
 * not started defines none, and is not started to say so. */
bool petta_libpl_predicate_defined(
    CettaLibPrologRuntime *runtime, SymbolId name, size_t arity);
/* Only a live, local dynamic definition can supply an absent equation. */
bool petta_libpl_dynamic_rows(CettaLibPrologRuntime *, SymbolId, size_t);

/* Whether NAME/ARITY is a function PeTTa's library defines, its predicate
 * still the library's own: no Prolog the program ran (a consult, an
 * assertion, a goal it called) has redefined it.  An engine this runtime
 * has not started has run none of the program's Prolog and is not started
 * to say so; a started one is asked once for each capability revision.
 * False without the library. */
bool petta_libpl_standard_function_current(
    CettaLibPrologRuntime *runtime, SymbolId name, size_t arity);

/*
 * Execute one optional foreign-predicate boundary.  `recognized` separates
 * an unavailable/unregistered form from a predicate whose valid result bag
 * happens to be empty.  The caller initializes and owns `outcomes`, and
 * `end` says how the call ended (call_outcome.h): FAILURE after its
 * answers, or RAISED with the Error term of the Prolog error the goal
 * raised, which adds no outcome; the caller propagates it.
 */
bool petta_libpl_call(
    CettaLibPrologRuntime *runtime, Arena *arena,
    Atom *expression, Atom *expected,
    const Bindings *environment, OutcomeSet *outcomes,
    bool *recognized, CettaCallOutcome *end,
    const CettaDelayView *delay);

/*
 * PeTTa arithmetic off CeTTa's native fast path.  The embedded Prolog
 * evaluates functor(args...) with is/2, or with no functor the single
 * argument, so the value, the float flags in force and any error are
 * exactly SWI-PeTTa's; a build without Prolog computes the same natively
 * under the reference's flags (petta_swi_arith.c).  *out is the number as a
 * VALUE, or the error is/2 raised as (Error Formal Context), RAISED.  False
 * where the question is declined: an argument that does not cross to Prolog,
 * or no embedded Prolog available in that build.
 */
bool petta_libpl_evaluate_arithmetic(
    Arena *arena, const char *functor, Atom **args, uint32_t nargs,
    CettaCallOutcome *out);

/* SWI arithmetic comparison, including rational/float promotion and its
 * overflow rules. The result is a PeTTa truth value or a raised payload. */
bool petta_libpl_compare_arithmetic(
    Arena *arena, const char *relation, Atom **args, CettaCallOutcome *out);

/* SWI's prefer_rationals flag in the embedded Prolog: whether PeTTa's /
 * gives a rational for integers that do not divide. */
bool petta_libpl_prefer_rationals(void);

/* SWI's cpu_count flag in the embedded Prolog, which sizes the worker pool
 * of concurrent_and and so of SWI-PeTTa's hyperpose.  False when no embedded
 * Prolog has started. */
bool petta_libpl_cpu_count(uint32_t *count);

#endif /* CETTA_PETTA_LIBPL_H */
