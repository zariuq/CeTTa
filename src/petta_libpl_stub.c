#include "petta_libpl.h"

/* This build has no foreign SWI engine or QLF loader. */
bool cetta_lib_prolog_runtime_set_working_dir(CettaLibPrologRuntime *runtime, const char *path) {
    return runtime && path && path[0];
}
bool cetta_lib_prolog_global_shutdown(void) {
    return true;
}
bool cetta_lib_prolog_runtime_available(CettaLibPrologRuntime *runtime) {
    (void)runtime;
    return false;
}

PeTTaFunctionTable *petta_libpl_function_table(CettaLibPrologRuntime *runtime) {
    (void)runtime;
    return NULL;
}

CettaLibPrologQueryStatus cetta_lib_prolog_query(CettaLibPrologRuntime *runtime, Arena *arena,
                                                 Atom *goal, Atom *projection, Atom **answers) {
    (void)runtime;
    (void)arena;
    (void)goal;
    (void)projection;
    if (answers)
        *answers = NULL;
    return CETTA_LIB_PROLOG_QUERY_UNAVAILABLE;
}

bool petta_libpl_static_import(CettaLibPrologRuntime *runtime, Arena *arena, SymbolId space,
                               const char *file, PettaLibplStaticPredicateVisit visit,
                               void *context, CettaCallOutcome *end) {
    (void)runtime;
    (void)arena;
    (void)space;
    (void)file;
    (void)visit;
    (void)context;
    if (end)
        *end = cetta_call_failure();
    return false;
}

bool petta_libpl_static_import_source(CettaLibPrologRuntime *runtime, Arena *arena,
                                      const char *file, CettaCallOutcome *end) {
    (void)runtime;
    (void)arena;
    (void)file;
    if (end)
        *end = cetta_call_failure();
    return false;
}

void petta_libpl_warn_redefined(CettaLibPrologRuntime *runtime, SymbolId name, size_t arity) {
    (void)runtime;
    (void)name;
    (void)arity;
}

bool petta_libpl_standard_function_current(CettaLibPrologRuntime *runtime, SymbolId name,
                                           size_t arity) {
    (void)runtime;
    (void)name;
    (void)arity;
    return false;
}

uint64_t petta_libpl_eval_states_live(void) {
    return 0u;
}

/* The native provider may install new clauses for an imported name.
 * A pure observer must never grant it the authority of the prelude. */
PeTTaNamedArity petta_libpl_effect_free_named_arity(
    CettaLibPrologRuntime *runtime, SymbolId head, CettaExprLen supplied) {
    (void)runtime;
    (void)head;
    (void)supplied;
    return (PeTTaNamedArity){0};
}
