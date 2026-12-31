/* The kernel as a judge of declarations that arrive one after the other. Lean's front end asks it while it reads
 * a file, and no declaration before the ones it rests on. */
#include "native/lean/frontend/facts.h"
#include "native/lean/frontend/objects.h"
#include "symbol.h"
#include "examples/frontend.h"
#include <stdlib.h>

/* The kernel that checks everything, and the quick one, which relies on the record. */
static LeanHistory *histories[2];
typedef struct {
    LeanHistory *history;
    b_lean_obj_arg blocks;
    CettaStop stop;
    LeanVerdict verdict;
} CeScopedCall;

/* Access from inside the reader is synchronous, including the path on
 * which no worker could start. The caller holds the question gate. */
static _Thread_local const CeScopedCall *active;

/* The kernel asks this now and then while it works. */
bool eval_native_interrupted(void) { return active && active->stop(); }
static const CettaLeanCliOpts options = {
    .profile = CETTA_LEAN_PROFILE_OPEN, .max_steps = CETTA_LEAN_DECLARATION_WORK, .per_declaration = true,
    .num_threads = 1
};

static bool ce_call_enabled(CeScopedCall *c) { return c->stop != NULL; }
static bool ce_call_bind(CeScopedCall *c) {
    if (active) return false;
    active = c;
    return true;
}
static void ce_call_unbind(CeScopedCall *c) {
    if (active != c) abort();
    active = NULL;
}
static bool read_blocks(CeScopedCall *c, CettaStop poll) {
    c->verdict = lean_history_take_with_poll(c->history, lean_objects_open, c->blocks, &options, poll);
    return c->verdict == LEAN_ACCEPT;
}
static bool ce_call_run(CeScopedCall *c) { return read_blocks(c, c->stop); }
static bool ce_call_plain(CeScopedCall *c) { return read_blocks(c, NULL); }
static void ce_call_close(CeScopedCall *c) {
    c->blocks = NULL;
    cetta_gate_finish();
}
#if defined(ce_scoped_call_CHECKED) && ce_scoped_call_CHECKED
static bool ce_call_has_input(CeScopedCall *c) { (void)c; return cetta_gate_reading(); }
static bool ce_call_has_callback(CeScopedCall *c) { return c->stop != NULL; }
static bool ce_call_bound(CeScopedCall *c) { return active == c; }
#endif
#include "scoped_call.h"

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
    if (!cetta_gate_owned() || cetta_gate_reading()) abort();
    if (!histories[quick]) return;
    lean_facts_free(histories[quick]->kernel.facts);
    lean_history_free(histories[quick]);
    histories[quick] = NULL;
}

/* How many blocks were accepted, and how many of them were on record. The rest is nothing if these are all, otherwise
 * the reason why the next one is not accepted. DECIDED says whether it was refused. STOP says whether the answer is
 * not wanted any more. */
const char *cetta_lean_judge(bool quick, b_lean_obj_arg blocks, CettaStop stop, size_t *accepted, size_t *recalled, bool *decided) {
    *accepted = *recalled = 0;
    *decided = false;
    if (!cetta_gate_owned() || cetta_gate_reading()) return "no available question";
    LeanHistory *history = histories[quick];
    const char *error = NULL;
    lean_judge_symbols();
    if (!history) {
        if (!(history = lean_history_new(&options, &error))) return error ? error : "no kernel";
        history->kernel.facts = lean_facts_of(&history->kernel);
        histories[quick] = history;
    }
    LeanKernel *kernel = &history->kernel;
    const size_t before = kernel->count;
    /* Entry lends the active question. Both generated exits return the
     * borrow before publishing facts, also when the read is interrupted. */
    CeScopedCall call = {.history = history, .blocks = blocks, .stop = cetta_gate_begin() ? stop : NULL};
    if (ce_scoped_call(&call) == ce_scoped_call_resource_failure) return "callback unavailable";
    LeanVerdict verdict = call.verdict;
    lean_facts_publish(kernel->facts);
    *accepted = lean_history_info(history).added;
    for (size_t i = before; i < kernel->count; ++i) *recalled += kernel->decls[i].on_record;
    if (verdict == LEAN_ACCEPT) return NULL;
    *decided = verdict == LEAN_REFUSE;
    const char *reason = lean_history_info(history).reason;
    return reason ? reason : "no reason given";
}
