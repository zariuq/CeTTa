#ifndef CETTA_PETTA_SPECIALIZER_H
#define CETTA_PETTA_SPECIALIZER_H

#include "atom.h"
#include "gslt_term_view_v1.h"
#include "match.h"
#include "petta_program.h"
#include "space.h"

typedef enum {
    PETTA_SPECIALIZE_UNCHANGED = 0,
    /*
     * A proved necessary-condition filter established that this ready call
     * cannot supply any higher-order value to the source matcher.  This is
     * observably the unchanged case; the distinct result exists only so the
     * machine can attribute avoided specialization work.
     */
    PETTA_SPECIALIZE_UNCHANGED_FILTERED,
    /*
     * A revision-pinned analysis of the source relation proved that none of
     * its pattern variables can reach a higher-order call site.  Concrete
     * argument scanning is therefore unnecessary for every call in that
     * revision.
     */
    PETTA_SPECIALIZE_UNCHANGED_RELATION_FILTERED,
    /*
     * The bounded relevance precheck reached its node budget (or a prior
     * call of the same relation did), so the authoritative source matcher
     * handled the call.  The answer is still the ordinary unchanged case;
     * the distinct result exposes that the accelerator stayed bounded.
     */
    PETTA_SPECIALIZE_UNCHANGED_RELEVANCE_BOUNDED,
    PETTA_SPECIALIZE_REWRITTEN,
    PETTA_SPECIALIZE_INVALIDATED,
    /* The optional accelerator could not finish.  `*out_call` remains the
     * source call, whose canonical execution is still authoritative. */
    PETTA_SPECIALIZE_CAPACITY,
} PettaSpecializeResult;

/* A relation-level proof that no ready call of the named source can select
 * a higher-order specialization.  This is weaker than determinism and does
 * not select an equation: it licenses the ordinary Space/query executable
 * to bypass only the per-call specialization probe. */
typedef enum {
    PETTA_SPECIALIZER_RELATION_DEFER = 0,
    PETTA_SPECIALIZER_RELATION_IRRELEVANT,
    PETTA_SPECIALIZER_RELATION_INVALIDATED,
} PettaSpecializerRelationAdmission;

typedef struct PettaSpecializerPatternNode
    PettaSpecializerPatternNode;

/*
 * Derive the specialization selected by a concrete higher-order call before
 * a search machine pins any space cursor.  Successful specializations are
 * represented by ordinary equations and type declarations in `space`, while
 * `*out_call` names the derived head.  An unchanged result leaves `call`
 * authoritative.
 */
PettaSpecializeResult petta_specializer_prepare_call(
    Space *space, PettaProgram *program,
    Arena *persistent_arena, Arena *result_arena,
    Atom *call, Atom **out_call);

/* An explicit read of one program projection may span several evaluations.
 * While observed, its root/base/module closure uses canonical execution
 * instead of publishing optional specialization clauses into that program.
 * Authored edits remain permitted and invalidate the observer's own tokens.
 * Capture requires the source closure quiescent/alive; this owns metadata,
 * not source headers. Release never dereferences a saved source identity.
 * Retain/clone does not recapture or admit a newer projection. */
typedef struct PettaProgramReadBarrier PettaProgramReadBarrier;
PettaProgramReadBarrier *petta_program_read_barrier_new(const Space *root);
bool petta_program_read_barrier_retain(PettaProgramReadBarrier *barrier);
void petta_program_read_barrier_free(PettaProgramReadBarrier *barrier);
void petta_program_read_barrier_storage(const PettaProgramReadBarrier *barrier,
    CettaStorageCensus *census);
bool petta_program_read_barrier_active(const Space *space);
/* Validate each captured member through its current edge from a previously
 * validated live parent. In particular base equation appends are observed
 * even when a root prefix-continuation token alone remains current. */
bool petta_program_read_barrier_current(const PettaProgramReadBarrier *barrier,
    const Space *root);

PettaSpecializerRelationAdmission
petta_specializer_relation_execution_admission(
    Space *space, SymbolId source);

PettaSpecializerRelationAdmission
petta_specializer_query_execution_admission(
    Space *space, SymbolId source,
    Atom *const *arguments, CettaExprLen arity);

PettaSpecializerRelationAdmission
petta_specializer_query_view_execution_admission(
    Space *space, SymbolId source,
    const CettaGsltTermCursorV1 *arguments, CettaExprLen arity,
    CettaGsltTermCursorObserverV1 observer);

/* The same necessary-condition proof over explicit contextual values.  Each
 * argument retains its own lexical epoch; the observer follows root aliases
 * through `environment` without reifying a complete call expression. */
PettaSpecializerRelationAdmission
petta_specializer_query_value_execution_admission(
    Space *space, SymbolId source, Bindings *environment,
    const BindingValue *arguments, CettaExprLen arity);

/*
 * The call of its source that CALL, of a name the specializer derived, stands
 * for, in ARENA: the source's name with the same arguments, a closure that a
 * lifted name takes apart put together again.  NULL when CALL has no such
 * name, too few arguments, or memory ran out.
 *
 * A derived name is only a shorter way: its equations stand in a space while
 * they are what the source's equations there say, and leave it in the act
 * that changes one of the definitions they were made from.  A call already
 * under way under the name is then this one.
 */
Atom *petta_specializer_source_call(Arena *arena, Atom *call);

/*
 * Equation and function-type mutations invalidate every specialization
 * derived from the mutated source head, recursively.  Other atom mutations
 * cannot change specialization meaning.  SPACE may be a transaction's own
 * copy, whose derived equations then leave the copy alone.  The caller holds
 * the space from before the change until this returns, so that no reader finds
 * a changed definition beside what was derived from the old one.  A body that
 * is running may still have calls of an invalidated specialization to make:
 * on its owning thread, the space gives them back to the source function,
 * whose present equations answer.
 */
void petta_specializer_note_mutation(Space *space, Atom *atom);

/* An import adds equations of any head without reporting each one, so it
 * invalidates every specialization derived in its destination space. */
void petta_specializer_note_import(Space *space);

/* A working copy of a space, a transaction's or an import's, has the content
 * of the space, and when it is published the space has the content of the
 * copy.  The specializations are part of the content: DESTINATION has those
 * of SOURCE from now on, and no others.  What was not specialized is not
 * copied, and DESTINATION keeps what it knows of that. */
void petta_specializer_copy_space(const Space *source, Space *destination);
/* SPACE ends. */
void petta_specializer_forget_space(const Space *space);

/*
 * A generated equation keeps a parallel, non-semantic pattern map recording
 * application nodes introduced by substituting higher-order parameters.
 * Those nodes match structurally; authored callable applications in the same
 * head remain relational.  The map is derived metadata and disappears with
 * its specialization record.
 */
const PettaSpecializerPatternNode *
petta_specializer_pattern_root(Space *space, Atom *equation);
const PettaPlanNode *
petta_specializer_equation_plan(Space *space, Atom *equation);
bool petta_specializer_pattern_is_structural(
    const PettaSpecializerPatternNode *node);
const PettaSpecializerPatternNode *
petta_specializer_pattern_child(
    const PettaSpecializerPatternNode *node,
    CettaExprIndex index);

/* Release thread-local derivation metadata at evaluator-session teardown. */
void petta_specializer_reset_thread(void);

/* The derivations of the thread that starts workers and waits for them, for
 * those workers: what one of them changes takes the derived equations out of
 * the shared space there and then.  The records stay the starting thread's,
 * which retires them after the join. */
typedef struct PettaSpecializationRecords PettaSpecializationRecords;
const PettaSpecializationRecords *petta_specializer_lend(void);
/* Returns what the thread had borrowed before, to be given back after. */
const PettaSpecializationRecords *petta_specializer_borrow(
    const PettaSpecializationRecords *records);

/* Parent derivations are thread-local, while joined workers may publish to
 * their source Spaces. Borrow these live program projections across one joined
 * run, then retire derivations for every changed projection before resuming
 * the parent. The enclosing evaluator retains the Spaces until finish. */
typedef struct {
    PettaProgram *program;
    SpaceTheoryToken *reads;
    size_t len;
} PettaSpecializerPublicationWatch;
bool petta_specializer_capture_publications(PettaProgram *program,
    PettaSpecializerPublicationWatch *watch);
void petta_specializer_finish_publications(PettaSpecializerPublicationWatch *watch);

#endif /* CETTA_PETTA_SPECIALIZER_H */
