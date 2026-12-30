#ifndef CETTA_TMETTA_H
#define CETTA_TMETTA_H

#include "abt.h"
#include "eval.h"
#include "eval_query.h"

struct CettaLibraryContext;
struct CettaTmettaRuntime;
struct TmMachine;

struct TmMachine *cetta_relay_open(struct CettaLibraryContext *, Space *, Registry *,
                                   Atom *source, Atom *exports, bool ready);
CettaEvalQueryStep cetta_relay_advance(struct TmMachine *, Arena *, CettaEvalEpisode *,
                                       uint64_t allowance, EvalOutcome *,
                                       CettaEvalQueryAnswer *, uint64_t *transitions);
void cetta_relay_close(struct TmMachine *);
/* Whether Relay itself gives a name a meaning, with some number of
 * arguments. A module can define every other name. */
bool cetta_relay_operation_named(SymbolId name);
/* Whether Relay attaches any built-in meaning to a name, including default
 * operations that a program may redefine, judgments, eliminators and binders. */
bool cetta_relay_word_has_meaning(const AbtSignature *binders, SymbolId name);
/* At an answer constructor an exact fixed signature with no binding
 * fields merely names the fields. Zero requests the ordinary word test. */
bool cetta_relay_word_interpreted(const AbtSignature *binders, SymbolId name,
                                  CettaExprLen answer_arity);
/* Whether a space's stored atoms contain no contextual, notation or internal-tag
 * entries and the Relay runtime has no active captured-variable world. */
bool cetta_relay_space_plain_facts(const struct CettaLibraryContext *context, Space *space);
/* Shared entry and ordinary calls obey the same preparation switch. */
bool cetta_relay_pure_enabled(void);

struct PettaProgram;
/* Closed, unmetered bag observation in an immutable module. Its equation
 * catalog is private to the module. Declining publishes no answers. */
bool cetta_eval_module_equations(struct CettaLibraryContext *context, Space *space,
    Registry *names, const AbtSignature *binders, struct PettaProgram **catalog,
    Arena *arena, Atom *term, AnswerBank *answers, CettaEvalEpisode *parent);
bool cetta_eval_module_read_admitted(struct CettaLibraryContext *context, Space *space,
    const AbtSignature *binders, struct PettaProgram **catalog, Atom *term);

/* A shared execution service; the session selects a language, not an
 * alternate type checker or an implicit retry in another evaluator. */
void cetta_transform_machine_eval(struct CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel, bool ready, EvalOutcome *result);

void cetta_tmetta_eval(struct CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *expression, int fuel, EvalOutcome *result);

/* Advance the same evaluation in its original live session. A completed
 * frontier is consumed. Pending answers are delivered once the run completes. */
void cetta_tmetta_resume(struct CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *frontier, int fuel, EvalOutcome *result);

/* Deliver a closed value to branches watching a query input and advance the
 * frontier. Use the variable's original source identity or a qualified
 * captured identity. Return the number of branches that received the input.
 * A contextual match may still have residual equations after receiving it. */
size_t cetta_tmetta_resume_with_value(struct CettaLibraryContext *context, Space *space,
    Registry *registry, Arena *output, Atom *frontier, Atom *variable,
    Atom *value, int fuel, EvalOutcome *result);

typedef struct {
    size_t runnable;
    size_t suspended;
    size_t collecting;
    size_t completed;
    size_t observed_spaces;
} CettaTmettaFrontier;

/* A snapshot for a suspended Relay directive. Does not advance or consume
 * the frontier; a subsequent complete observation still returns all answers. */
bool cetta_relay_preview_pending(struct CettaLibraryContext *, Atom *frontier,
                                 Arena *output, ResultSet *values);

bool cetta_tmetta_frontier_info(struct CettaLibraryContext *context, Atom *frontier,
    CettaTmettaFrontier *info);
void cetta_tmetta_runtime_free(struct CettaTmettaRuntime *runtime);

#endif
