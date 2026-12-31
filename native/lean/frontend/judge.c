/* The kernel as a judge of declarations that arrive one after the other. Lean's front end asks it while it reads
 * a file, and no declaration before the ones it rests on. */
#include "native/lean/frontend/facts.h"
#include "native/lean/frontend/objects.h"
#include "symbol.h"

/* The kernel that checks everything, and the quick one, which relies on the record. */
static LeanHistory *histories[2];
static bool (*given_up)(void);

/* The kernel asks this now and then while it works. */
bool eval_native_interrupted(void) { return given_up && given_up(); }
static const CettaLeanCliOpts options = {
    .profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = CETTA_LEAN_DECLARATION_WORK, .per_declaration = true,
    .num_threads = 1
};

/* The reader of text knows the words of a line as symbols. */
void lean_judge_symbols(void) {
    static SymbolTable symbols;
    if (g_symbols) return;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
}

/* The next question goes to a kernel that knows nothing yet. */
void cetta_lean_forget(bool quick) {
    if (!histories[quick]) return;
    lean_facts_free(histories[quick]->kernel.facts);
    lean_history_free(histories[quick]);
    histories[quick] = NULL;
}

/* How many blocks were accepted, and how many of them were on record. The rest is nothing if these are all, otherwise
 * the reason why the next one is not accepted. DECIDED says whether it was refused. STOP says whether the answer is
 * not wanted any more. */
const char *cetta_lean_judge(bool quick, void *blocks, bool (*stop)(void), size_t *accepted, size_t *recalled, bool *decided) {
    LeanHistory *history = histories[quick];
    const char *error = NULL;
    *accepted = *recalled = 0;
    *decided = false;
    lean_judge_symbols();
    if (!history) {
        if (!(history = lean_history_new(&options, &error))) return error ? error : "no kernel";
        history->kernel.facts = lean_facts_of(&history->kernel);
        histories[quick] = history;
    }
    LeanKernel *kernel = &history->kernel;
    const size_t before = kernel->count;
    given_up = stop;
    LeanVerdict verdict = lean_history_take(history, lean_objects_open, blocks, &options);
    given_up = NULL;
    lean_facts_publish(kernel->facts);
    *accepted = lean_history_info(history).added;
    for (size_t i = before; i < kernel->count; ++i) *recalled += kernel->decls[i].on_record;
    if (verdict == LEAN_ACCEPT) return NULL;
    *decided = verdict == LEAN_REFUSE;
    const char *reason = lean_history_info(history).reason;
    return reason ? reason : "no reason given";
}
