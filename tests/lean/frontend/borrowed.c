/* Exercise the host, gate and generated callback protocol with real Lean
 * reference counts. Supply deterministic answers at the two external
 * interfaces, so the test chooses the exact poll at which to interrupt. */
#include "native/lean/frontend/facts.h"
#include "native/lean/frontend/objects.h"
#include "symbol.h"
#include "examples/frontend.h"
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <string.h>

void lean_initialize_runtime_module(void);
bool eval_native_interrupted(void);
lean_object_res lean_elab_add_decl(lean_obj_arg, size_t, size_t, b_lean_obj_arg, b_lean_obj_arg);

lean_object_res cetta_kernel_add_decl(lean_obj_arg env, size_t beats, size_t depth,
                                     lean_obj_arg decl, lean_obj_arg cancel) {
    assert(beats == 41 && depth == 7);
    assert(!lean_is_exclusive(decl) && !lean_is_exclusive(cancel));
    lean_dec(decl);
    lean_dec(cancel);
    return env;
}

typedef struct {
    unsigned polls, stop_at, drops;
} Probe;

static lean_external_class *token_class;
static bool expect_abort, discard_on_poll;
static void no_children(void *p, b_lean_obj_arg visit) { (void)p; (void)visit; }
static void drop(void *p) {
    Probe *probe = p;
    assert(!cetta_gate_owned() && !eval_native_interrupted());
    assert(++probe->drops == 1);
    /* A finalizer can reenter. In particular it must run after unlock. */
    assert(cetta_kernel_enter(lean_box(0)));
    lean_dec(cetta_kernel_leave());
}

static lean_object *some(Probe *probe) {
    lean_object *option = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(option, 0, lean_alloc_external(token_class, probe));
    return option;
}

uint8_t cetta_kernel_is_cancelled(lean_obj_arg token) {
    assert(!lean_is_scalar(token));
    Probe *probe = lean_get_external_data(token);
    assert(!probe->drops);
    if (discard_on_poll && cetta_gate_reading()) {
        expect_abort = true;
        cetta_lean_forget(false);
        _Exit(74);
    }
    bool cancelled = ++probe->polls >= probe->stop_at;
    lean_dec(token);
    return cancelled;
}

/* A timeout followed by a cancellation is deterministic even on a busy
 * host. Other attempts still use the actual mutex. */
static bool timeout_once;
static unsigned timed_entries;
_Noreturn void __wrap_abort(void) { _Exit(expect_abort ? 71 : 72); }
int __real_pthread_mutex_timedlock(pthread_mutex_t *, const struct timespec *);
int __wrap_pthread_mutex_timedlock(pthread_mutex_t *lock, const struct timespec *until) {
    ++timed_entries;
    if (timeout_once) {
        timeout_once = false;
        return ETIMEDOUT;
    }
    return __real_pthread_mutex_timedlock(lock, until);
}

_Thread_local SymbolTable *g_symbols;
_Thread_local BuiltinSyms g_builtin_syms;
void symbol_table_init(SymbolTable *s) { (void)s; }
void symbol_table_init_builtins(SymbolTable *s, BuiltinSyms *b) { (void)s; (void)b; }
LeanSource *lean_objects_open(LeanKernel *k, void *b, const LeanReceiver *r) {
    (void)k; (void)b; (void)r;
    abort();
}

static LeanHistory history;
static bool no_memory, plain, refuse;
static unsigned reads, publications;
static const char *why;
LeanHistory *lean_history_new(const CettaLeanCliOpts *opts, const char **error) {
    (void)opts;
    if (no_memory) { *error = "memory"; return NULL; }
    return &history;
}
LeanFacts *lean_facts_of(LeanKernel *k) { (void)k; return NULL; }
void lean_facts_free(LeanFacts *facts) { (void)facts; _Exit(74); }
void lean_history_free(LeanHistory *h) { (void)h; _Exit(74); }
void lean_facts_publish(LeanFacts *facts) {
    (void)facts;
    assert(!cetta_gate_reading() && !eval_native_interrupted());
    ++publications;
}
LeanHistoryInfo lean_history_info(const LeanHistory *h) {
    assert(h == &history);
    return (LeanHistoryInfo){.added = 2, .reason = why};
}

static void *other_thread(void *arg) {
    (void)arg;
    assert(!cetta_gate_owned() && !cetta_gate_reading() && !eval_native_interrupted());
    size_t accepted = 1, recalled = 1;
    bool decided = true;
    const char *reason = cetta_lean_judge(false, lean_box(0), NULL, &accepted, &recalled, &decided);
    assert(reason && !strcmp(reason,"no available question") && !accepted && !recalled && !decided);
    return NULL;
}

LeanVerdict lean_history_take_with_poll(LeanHistory *h, LeanOpenSource *open, void *blocks,
                                        const CettaLeanCliOpts *opts, bool (*poll)(void)) {
    assert(h == &history && open == lean_objects_open && blocks && opts);
    assert(cetta_gate_owned() && cetta_gate_reading() && (poll == NULL) == plain);
    ++reads;
    pthread_t other;
    assert(!pthread_create(&other, NULL, other_thread, NULL));
    assert(!pthread_join(other, NULL));
    /* Both the waiting thread and inline evaluation must see the
     * cancellation state, including a change between successive polls. */
    if ((poll && poll()) || eval_native_interrupted()) {
        why = "interrupted";
        return LEAN_RESOURCE;
    }
    why = refuse ? "invalid" : NULL;
    return refuse ? LEAN_REFUSE : LEAN_ACCEPT;
}

static void ask(const char *answer) {
    lean_object *said = cetta_kernel_judge(0, lean_box(0), reads);
    assert(!strcmp(lean_string_cstr(said), answer));
    lean_dec(said);
    assert(!eval_native_interrupted() && cetta_gate_owned());
}

static bool unexpected(b_lean_obj_arg token) { (void)token; _Exit(73); }

static int invalid(const char *which) {
    if (!strcmp(which, "double-leave")) {
        assert(cetta_kernel_enter(lean_box(0)));
        lean_dec(cetta_kernel_leave());
        expect_abort = true;
        lean_dec(cetta_kernel_leave());
    } else if (!strcmp(which, "leave-during-read")) {
        assert(cetta_kernel_enter(lean_box(0)));
        assert(!cetta_gate_begin());
        expect_abort = true;
        lean_dec(cetta_kernel_leave());
    } else if (!strcmp(which, "discard-during-read")) {
        Probe probe = {.stop_at = 9};
        lean_object *opt = some(&probe);
        assert(cetta_kernel_enter(opt));
        lean_dec(opt);
        discard_on_poll = true;
        ask("2 0");
    } else if (!strcmp(which, "discard-without-entry")) {
        expect_abort = true;
        cetta_lean_forget(false);
    } else if (!strcmp(which, "late-poll")) {
        Probe probe = {.stop_at = 9};
        lean_object *opt = some(&probe);
        assert(cetta_kernel_enter(opt) && cetta_gate_begin());
        cetta_gate_finish();
        expect_abort = true;
        cetta_gate_poll(unexpected);
    }
    return 1;
}

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    token_class = lean_register_external_class(drop, no_children);
    if (argc == 2) return invalid(argv[1]);
    lean_object *unowned = cetta_kernel_judge(0, lean_box(0), 0);
    assert(!strcmp(lean_string_cstr(unowned), "0 0 could not decide: no available question"));
    lean_dec(unowned);
    lean_object *decl = lean_mk_string("declaration");
    lean_object *option = lean_mk_string("option");
    lean_dec(lean_elab_add_decl(lean_mk_string("env"), 41, 7, decl, option));
    assert(lean_is_exclusive(decl) && lean_is_exclusive(option));
    lean_dec(decl);
    lean_dec(option);
    for (unsigned stop = 1; stop <= 2; ++stop) {
        Probe probe = {.stop_at = stop};
        lean_object *opt = some(&probe);
        timeout_once = stop == 2;
        assert(!cetta_kernel_enter(opt) && !cetta_gate_owned() && !timeout_once);
        assert(!probe.drops && probe.polls == stop);
        lean_dec(opt);
        assert(probe.drops == 1);
    }
    Probe probe = {.stop_at = 5};
    lean_object *opt = some(&probe);
    assert(cetta_kernel_enter(opt));
    lean_dec(opt); /* The caller can discard its last share immediately. */
    assert(!probe.drops && probe.polls == 1);
    assert(!cetta_kernel_enter(lean_box(0)));
    no_memory = true;
    ask("0 0 could not decide: memory");
    assert(!reads && !publications && probe.polls == 1);
    no_memory = false;
    ask("2 0");
    assert(probe.polls == 3 && !probe.drops);
    ask("2 0 interrupted");
    assert(probe.polls == 5 && !probe.drops);
    lean_dec(cetta_kernel_leave());
    assert(probe.drops == 1 && reads == 2 && publications == 2);

    Probe next = {.stop_at = 4};
    opt = some(&next);
    assert(cetta_kernel_enter(opt));
    refuse = true;
    ask("2 0 refused: invalid");
    ask("2 0 interrupted");
    assert(next.polls == 4 && probe.polls == 5);
    lean_dec(cetta_kernel_leave());
    assert(!next.drops);
    lean_dec(opt);
    assert(next.drops == 1);

    plain = true;
    refuse = false;
    unsigned before = timed_entries;
    assert(cetta_kernel_enter(lean_box(0)));
    ask("2 0");
    lean_dec(cetta_kernel_leave());
    assert(before == timed_entries && reads == 5 && publications == reads && !cetta_gate_owned());
    puts("Scoped polling and release passed");
    return 0;
}
