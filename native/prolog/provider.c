/* PeTTa's predicate and source-import provider in a build without libswipl.
 * The legacy explicit foreign interface keeps its own availability probe. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "atoms.h"
#include "petta_libpl.h"
#include "petta_arithmetic.h"
#include "src/library.h"
#include "native_handle.h"
#include "foreign.h"
#include "shared_transition.h"
#include <pthread.h>
#include <stdatomic.h>
#include <sys/stat.h>

typedef struct ImportEntry {
    struct ImportEntry *next;
    SymbolId head;
    unsigned arity;
} ImportEntry;
enum { IMPORT_BUCKETS = 1024 };
typedef struct {
    Pl *p;
    CettaLibPrologRuntime *owner;
    pthread_mutex_t lock;
    _Atomic(ImportEntry *) imports[IMPORT_BUCKETS];
    const PettaLibplDelay *delay;
    Arena *answers;
} Provider;
struct CettaLibPrologRuntime {
    uint64_t id;
    _Atomic uint64_t revision;
    _Atomic uint32_t flags; /* as publish_flags leaves them */
    _Atomic(Provider *) state;
};
static _Atomic uint64_t instances;
static _Thread_local uint64_t reads;
static _Thread_local Provider *serving;

/* A callback can read its own engine. A reader holding another
 * observation must use published signatures without taking the lock. */
static bool observing(Provider *r) {
    return cetta_shared_transition_scope_depth && serving != r && cetta_guard_resource_held();
}

/* An inactive capability needs only its read token. Allocate and publish
 * the import table and its lock on the first admitted operation. */
CettaLibPrologRuntime *cetta_lib_prolog_runtime_new(void) {
    CettaLibPrologRuntime *r = malloc(sizeof(*r));
    if (r) {
        r->id = ++instances;
        atomic_init(&r->revision, 1);
        atomic_init(&r->flags, 0);
        atomic_init(&r->state, NULL);
    }
    return r;
}
static Provider *acquire(CettaLibPrologRuntime *runtime) {
    Provider *r = runtime->state;
    if (r)
        return r;
    r = calloc(1, sizeof(*r));
    pthread_mutexattr_t attributes;
    if (!r || pthread_mutexattr_init(&attributes)) {
        free(r);
        return NULL;
    }
    bool ready = !pthread_mutexattr_settype(&attributes, PTHREAD_MUTEX_RECURSIVE) &&
                 !pthread_mutex_init(&r->lock, &attributes);
    pthread_mutexattr_destroy(&attributes);
    if (!ready) {
        free(r);
        return NULL;
    }
    r->owner = runtime;
    for (size_t i = 0; i < IMPORT_BUCKETS; ++i)
        atomic_init(&r->imports[i], NULL);
    Provider *empty = NULL;
    if (atomic_compare_exchange_strong(&runtime->state, &empty, r))
        return r;
    pthread_mutex_destroy(&r->lock);
    free(r);
    return empty;
}
void cetta_lib_prolog_runtime_free(CettaLibPrologRuntime *runtime) {
    if (!runtime)
        return;
    Provider *r = runtime->state;
    if (r) {
        cetta_prolog_free(r->p);
        pthread_mutex_destroy(&r->lock);
        for (size_t i = 0; i < IMPORT_BUCKETS; ++i) {
            ImportEntry *e = r->imports[i];
            while (e) {
                ImportEntry *next = e->next;
                free(e);
                e = next;
            }
        }
        free(r);
    }
    free(runtime);
}
/* The library context already owns the top-level source path. Look up
 * the directory when the program actually asks for it. Importing another
 * file changes the loader's directory, never the main script's. */
static const char *working_dir(void) {
    const CettaLibraryContext *ctx = eval_current_library_context();
    if (ctx && ctx->script_dir[0])
        return ctx->script_dir;
    return ctx && ctx->working_dir[0] ? ctx->working_dir : ".";
}
CettaLibPrologReadToken cetta_lib_prolog_read_token(CettaLibPrologRuntime *r) {
    return petta_libpl_capability_token(r);
}
PettaLibplCaptureRevisions petta_libpl_capture_revisions(const CettaLibPrologRuntime *r) {
    /* Local predicate imports have a single revision and no SWI mirror. */
    return (PettaLibplCaptureRevisions){.live_table = petta_libpl_capability_revision(r)};
}
uint64_t petta_libpl_capability_revision(const CettaLibPrologRuntime *r) {
    return r ? r->revision : 0;
}
CettaLibPrologReadToken petta_libpl_capability_token(const CettaLibPrologRuntime *r) {
    return r ? (CettaLibPrologReadToken){r->id, r->revision} : (CettaLibPrologReadToken){0};
}
uint64_t petta_libpl_namespace_revision(const CettaLibPrologRuntime *r) {
    return petta_libpl_capability_revision(r);
}
uint64_t petta_libpl_live_table_revision(const CettaLibPrologRuntime *r) {
    return petta_libpl_capability_revision(r);
}
uint64_t petta_libpl_live_table_read_count(void) {
    return reads;
}
void petta_libpl_record_live_table_read(void) {
    reads++;
}

/* An evaluator can ask about a name while holding a space observation.
 * It must not wait for a callback that needs the same space. Import is
 * monotone, so readers can borrow an immutable prefix until session close.
 * Only the writer holds the engine lock. */
static bool register_arity(Provider *r, SymbolId id, unsigned arity) {
    _Atomic(ImportEntry *) *bucket = &r->imports[id % IMPORT_BUCKETS];
    ImportEntry *first = atomic_load_explicit(bucket, memory_order_relaxed);
    for (ImportEntry *e = first; e; e = e->next)
        if (e->head == id && e->arity == arity)
            return true;
    ImportEntry *entry = malloc(sizeof(*entry));
    if (!entry)
        return false;
    *entry = (ImportEntry){first, id, arity};
    atomic_store_explicit(bucket, entry, memory_order_release);
    ++r->owner->revision;
    /* A previously inert head can now be called from stored code. */
    space_global_mutation_epoch_advance();
    return true;
}
static PeTTaNamedArity arities(Provider *r, SymbolId id, CettaExprLen supplied) {
    PeTTaNamedArity result = {0};
    ImportEntry *e = atomic_load_explicit(&r->imports[id % IMPORT_BUCKETS],
                                          memory_order_acquire);
    for (; e; e = e->next) {
        if (e->head != id)
            continue;
        result.known = true;
        result.exact |= supplied == e->arity;
        result.larger |= supplied < e->arity;
        result.smaller |= supplied > e->arity;
    }
    return result;
}
PeTTaNamedArity petta_libpl_named_arity(CettaLibPrologRuntime *runtime, SymbolId id,
                                        CettaExprLen supplied) {
    Provider *r = runtime ? runtime->state : NULL;
    return r ? arities(r, id, supplied) : (PeTTaNamedArity){0};
}
PeTTaNamedArity petta_libpl_named_arity_including_resolved(CettaLibPrologRuntime *r, SymbolId id,
                                                           CettaExprLen n) {
    return petta_libpl_named_arity(r, id, n);
}
PeTTaNamedArity petta_libpl_named_arity_resolving(CettaLibPrologRuntime *r, SymbolId id,
                                                  CettaExprLen n) {
    PeTTaNamedArity result = petta_libpl_named_arity(r, id, n);
    /* A symbolic match asks for an existing row predicate. Seeing
     * that predicate does not import it in ordinary data positions. */
    if (!result.known && n < PL_MAX_ARITY && petta_libpl_predicate_defined(r, id, n + 1u))
        result.known = result.exact = true;
    return result;
}
static bool defined(Provider *r, SymbolId id, size_t arity) {
    if (!r->p || arity > PL_MAX_ARITY || g_symbols != r->p->symbols ||
        strlen(symbol_bytes(g_symbols, id)) != symbol_len(g_symbols, id))
        return false;
    Pred *pred = pl_pred(r->p, symbol_bytes(g_symbols, id), arity, false);
    return pred && pred->defined;
}
bool petta_libpl_predicate_defined(CettaLibPrologRuntime *runtime, SymbolId id, size_t arity) {
    if (!runtime || !g_symbols || !id)
        return false;
    petta_libpl_record_live_table_read();
    Provider *r = runtime->state;
    if (!r || observing(r))
        return false;
    pthread_mutex_lock(&r->lock);
    bool found = defined(r, id, arity);
    pthread_mutex_unlock(&r->lock);
    return found;
}

bool petta_libpl_dynamic_rows(CettaLibPrologRuntime *runtime, SymbolId id, size_t arity) {
    Provider *r = runtime ? runtime->state : NULL;
    if (!r || !id || !g_symbols || arity > PL_MAX_ARITY || observing(r))
        return false;
    petta_libpl_record_live_table_read();
    pthread_mutex_lock(&r->lock);
    Pred *pred = r->p && r->p->symbols == g_symbols
        ? pl_pred(r->p, symbol_bytes(g_symbols, id), arity, false) : NULL;
    bool found = false;
    if (pred && pred->dynamic && !pred->module) {
        Cursor scan = {.exact = pred->all.first, .generation = r->p->generation};
        found = pl_take(r->p, &scan) != NULL;
    }
    pthread_mutex_unlock(&r->lock);
    return found;
}

/* PeTTa's own arithmetic and the workers of hyperpose follow the flags of
 * the program's Prolog: the four for special floats (PL_FLOAT_*), then
 * prefer_rationals, then cpu_count. A reader that observes a space must not
 * wait for the engine, so they are published when a call ends and before
 * Prolog calls back. */
enum { PREFER_RATIONALS = 2 * PL_FLOAT_UNDERFLOW, ONE_WORKER = 2 * PREFER_RATIONALS };

/* Only the provider holds its predicate directory. A table directive may
 * precede the first clause, so declaration and definition are distinct. */
static bool publish_tables(Provider *r) {
    CettaLibraryContext *ctx = eval_current_library_context();
    Pl *p = r->p;
    if (!p || !p->table_declarations_changed || !ctx || ctx->lib_prolog != r->owner ||
        !cetta_library_petta_tabling_enabled(ctx))
        return true;
    CettaPettaTableDeclarations decls = {0};
    for (Pred *pred = p->predicates.first; pred; pred = pred->later) {
        if (pred->module || !pred->arity ||
            (!pred->tabled && !(pred->source_modes & PL_INCREMENTAL)))
            continue;
        SymbolId head = symbol_intern_cstr(g_symbols, pred->name);
        if ((pred->tabled && !cetta_library_petta_relation_add(
                &decls.tabled, head, pred->arity - 1u)) ||
            (pred->tabled && (pred->kept & PL_INCREMENTAL) &&
             !cetta_library_petta_relation_add(&decls.incremental, head, pred->arity - 1u)) ||
            ((pred->source_modes & PL_INCREMENTAL) &&
             !cetta_library_petta_relation_add(&decls.sources, head, pred->arity))) {
            cetta_library_petta_table_declarations_free(&decls);
            return false;
        }
    }
    cetta_library_petta_publish_tables(ctx, &decls);
    p->table_declarations_changed = false;
    return true;
}

static void publish_flags(Provider *r) {
    if (!r->p)
        return;
    uint32_t flags = r->p->special_floats + (r->p->prefer_rationals ? PREFER_RATIONALS : 0) +
                     pl_workers(r->p) * ONE_WORKER;
    if (flags == r->owner->flags)
        return;
    r->owner->flags = flags;
    ++r->owner->revision;
}
static uint32_t published_flags(void) {
    const CettaLibraryContext *context = eval_current_library_context();
    return context && context->lib_prolog ? context->lib_prolog->flags : 0;
}
bool petta_libpl_arithmetic_flags(PettaArithmeticFlags *flags) {
    if (!flags)
        return false;
    uint32_t set = published_flags();
    *flags = (PettaArithmeticFlags){
        .overflow_infinity = set & PL_FLOAT_OVERFLOW,
        .zero_div_infinity = set & PL_FLOAT_ZERO_DIV,
        .undefined_nan = set & PL_FLOAT_UNDEFINED,
        .underflow_error = set & PL_FLOAT_UNDERFLOW,
        .prefer_rationals = set & PREFER_RATIONALS,
    };
    return true;
}
bool petta_libpl_cpu_count(uint32_t *count) {
    uint32_t workers = published_flags() / ONE_WORKER;
    if (!count || !workers)
        return false;
    *count = workers;
    return true;
}

static bool callback(Name name) {
    return !strcmp(name, "eval") || !strcmp(name, "swrite") || !strcmp(name, "py-call");
}

static bool invoke(Arena *a, Name name, Atom *input, ResultSet *results) {
    if (!strcmp(name, "eval")) {
        CettaEvalCompletion completion;
        return eval_petta_from_lib_prolog(a, input, results, &completion);
    }
    result_set_init(results);
    if (!strcmp(name, "swrite")) {
        char *text = atom_to_parseable_string_petta(a, input);
        if (!text) return false;
        result_set_add(results, atom_string(a, text));
        return true;
    }
    CettaLibraryContext *ctx = eval_current_library_context();
    CettaCallOutcome value = cetta_call_failure();
    if (!ctx || !ctx->foreign_runtime || atom_has_vars(input) ||
        !cetta_foreign_call_native(ctx->foreign_runtime, NULL, a, atom_symbol(a, "py-call"),
                                  &input, 1, &value))
        return false;
    if ((value.kind == CETTA_CALL_VALUE || value.kind == CETTA_CALL_RAISED) && value.term)
        result_set_add(results, value.term);
    return value.kind == CETTA_CALL_VALUE;
}

static bool extension(Pl *p, Goal *g, bool *found) {
    Provider *r = p->host;
    Term *call = deref(g->term);
    if (pl_arity(call) == 2 && callback(pl_name(call))) {
        *found = true;
        publish_flags(r);
        return r->answers && pl_host_answers(p, g, r->answers, invoke);
    }
    return pl_swi_builtin(p, g, found);
}

static bool initialize(Provider *r) {
    if (r->p)
        return r->p->symbols == g_symbols;
    CettaTermDomain *d = cetta_library_context_term_domain(eval_current_library_context());
    if (!d || cetta_term_domain_symbols(d) != g_symbols)
        return false;
    Pl *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_SWI);
    if (!p)
        return false;
    p->host = r;
    p->extension = extension;
    const CettaLibraryContext *ctx = eval_current_library_context();
    if (pl_swi_libraries(p, ctx->root_dir) ||
        cetta_prolog_load(p, NULL,
            ":- use_module(library(lists)). "
            /* A predicate can be called with a delayed integer relation
             * even when its own program mentions no arithmetic. */
            ":- autoload(library(clpfd),['#='/2,'#\\\\='/2,'#<'/2,'#>'/2,'#=<'/2,'#>='/2]). "
            /* A fresh port takes the attribute itself. A bound or
             * already attributed port must meet it by ordinary unification
             * so the module's hook can check or combine the two values. */
            "'$restore_attribute'(X,M,D) :- "
            " ( var(X), \\+ get_attr(X,M,_) -> put_attr(X,M,D)"
            " ; M==clpfd, nonvar(X), \\+ integer(X) -> fail"
            " ; put_attr(Y,M,D), Y=X ). "
            "'get-atoms'(Space,Pattern):-current_predicate(Space/N),functor(H,Space,N),"
            "clause(H,true),H=..[Space|Pattern]. "
            "'+'(A,B,C):-C is A+B.")) {
        cetta_prolog_free(p);
        return false;
    }
    r->p = p;
    return true;
}
/* A name stands for every arity in which a goal of the program can call it. An
 * operator needs three arguments, since PeTTa has the operation itself. */
typedef struct {
    Provider *provider;
    SymbolId id;
    Name name;
    bool operator, found, failed;
} Registration;
static void register_predicate(void *context, Name name, unsigned arity) {
    Registration *x = context;
    if (name != x->name || !arity || (x->operator && arity < 3))
        return;
    x->found = true;
    if (!register_arity(x->provider, x->id, arity - 1))
        x->failed = true;
}
static bool register_predicates(Provider *r, SymbolId id, Name name) {
    Pl *p = r->p;
    Registration all = {.provider = r, .id = id, .name = name};
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_memory_fault(p, &guard);
        pl_leave(&guard);
        return false;
    }
    all.operator = pl_is_operator(p, NULL, name);
    for (const Pred *pred = p->predicates.first; pred; pred = pred->later)
        if (pred->defined && !pred->module)
            register_predicate(&all, pred->name, pred->arity);
    Name operation;
    unsigned arity;
    for (uint32_t at = 0; pl_next_builtin(p, &at, &operation, &arity);)
        register_predicate(&all, operation, arity);
    pl_each_library_predicate(p, !all.found, register_predicate, &all);
    pl_leave(&guard);
    return all.found && !all.failed;
}
static bool register_name(Provider *r, Atom *name) {
    if (!name || name->kind != ATOM_SYMBOL)
        return false;
    SymbolId id = atom_symbol_current_id(name);
    const char *s = symbol_bytes(g_symbols, id);
    if (atom_is_symbol(name, "consult")) {
        /* File admission belongs to the consulting vocabulary. Resolve
         * its name once, at import, never on unrelated application heads. */
        SymbolId exists = symbol_try_intern_cstr(g_symbols, "exists_file");
        SymbolId library = symbol_try_intern_cstr(g_symbols, "library");
        return exists && library && register_arity(r, exists, 0) && register_arity(r, library, 1) &&
               register_arity(r, library, 2) && register_arity(r, id, 0);
    }
    if (atom_is_symbol(name, "use_module") || atom_is_symbol(name, "exists_file") ||
        atom_is_symbol(name, "working_dir"))
        return register_arity(r, id, 0);
    if (atom_is_symbol(name, "process_metta_string"))
        return register_arity(r, id, 1);
    if (callback(s))
        return register_arity(r, id, 1);
    return initialize(r) && register_predicates(r, id, s);
}
static bool answer(Arena *a, OutcomeSet *out, Atom *v, Atom *slot, Atom *value) {
    Bindings b;
    bindings_init(&b);
    bool ok = v != NULL;
    if (ok && (!slot || match_atoms(slot, value, &b, a))) {
        size_t n = out->len;
        outcome_set_add(out, v, &b);
        ok = out->len == n + 1;
    }
    bindings_free(&b);
    return ok;
}
static bool success(Arena *a, PeTTaForm form, OutcomeSet *out) {
    return answer(a, out, petta_libpl_predicate_result(a, form), NULL, NULL);
}
static const char *path(Atom *a) {
    if (!a)
        return NULL;
    if (a->kind == ATOM_SYMBOL) {
        const char *s = atom_name_cstr(a);
        return s && strlen(s) == symbol_len(g_symbols, atom_symbol_current_id(a)) ? s : NULL;
    }
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        strlen(a->ground.sval) == atom_string_len(a))
        return a->ground.sval;
    return NULL;
}
static bool function_path(Provider *r, Arena *a, Atom *head, Atom *value, OutcomeSet *out) {
    const char *file = path(value);
    struct stat st;
    if (!file || stat(file, &st) || !S_ISREG(st.st_mode))
        return true;
    if (!atom_is_symbol(head, "exists_file")) {
        if (!initialize(r) || cetta_prolog_load(r->p, file, NULL))
            return false;
        ++r->owner->revision;
    }
    return answer(a, out, value, NULL, NULL);
}
static bool query(Provider *r, Arena *a, Atom *body, PeTTaForm form, OutcomeSet *out,
                  CettaCallOutcome *end) {
    bool function = form == PETTA_FORM_NONE;
    bool retract = form == PETTA_FORM_RETRACT_PREDICATE;
    if (!initialize(r))
        return false;
    Pl *p = r->p;
    uint64_t before = p->generation;
    PlArguments args = {.carried = r->delay ? r->delay->carried : NULL};
    if (!pl_petta_open(p, a, body, function, &args))
        return false;
    bool ok = true;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1024);
        if (state == PL_DONE && !eval_native_interrupted()) {
            if (retract)
                ok = answer(a, out, petta_semantics_boolean_value(a, false), NULL, NULL);
            break;
        }
        if (state == PL_EXCEPTION) {
            Atom *ball = cetta_prolog_exception_atom(p, a);
            Atom *error = ball ? petta_libpl_error(a, ball) : NULL;
            /* The compiled and explicit calls have different source
             * contexts. Preserve the context of a deeper user call. */
            Term *cause = p->error;
            if (error && has(cause, "error", 2) && error->kind == ATOM_EXPR &&
                error->expr.len == 3 && !function) {
                Term *formal = arg(cause, 0), *pi = arg(cause, 1);
                if (has(pi, "context", 2))
                    pi = arg(pi, 0);
                bool missing = has(formal, "existence_error", 2) &&
                    has(arg(formal, 0), "procedure", 0) && has(pi, "/", 2) &&
                    has(arg(pi, 0), atom_name_cstr(body->expr.elems[0]), 0) &&
                    pl_tag(arg(pi, 1)) == INTEGER &&
                    pl_i64(arg(pi, 1)) == (int64_t)(body->expr.len - 1);
                bool bad_goal = has(formal, "type_error", 2) &&
                    has(arg(formal, 0), "callable", 0) &&
                    atom_is_symbol(body->expr.elems[0], "call");
                if (missing || bad_goal) {
                    bool direct = form == PETTA_FORM_CALL_PREDICATE;
                    Atom *context = petta_semantics_predicate_context(a, direct ? NULL : "system",
                        direct ? "callPredicate" : "<meta-call>", direct ? 2 : 1);
                    error = context ? atom_error(a, error->expr.elems[1], context) : NULL;
                }
            }
            if (end && error)
                *end = cetta_call_raised(error);
            else
                ok = false;
            break;
        }
        if (state == PL_HALT || eval_native_interrupted()) {
            if (end)
                *end = cetta_call_interrupted();
            else
                ok = false;
            break;
        }
        if (state == PL_PENDING)
            continue;
        /* Transfer connected restrictions. A private wait has no
         * wakeup in the caller, so return it as data along with any
         * unsettled table premise, even for a ground projection. */
        Atom *residual = NULL, *delayed = NULL;
        bool detached = false;
        Atom **images = r->delay && !p->run.conditioned
            ? pl_petta_images(p, a, &args, &residual, &detached) : NULL;
        if (p->run.conditioned || detached || (!r->delay && p->run.delays.service)) {
            Atom *goals, *condition;
            if (!pl_petta_conditions(p, a, &args, &goals, &condition)) {
                ok = false;
                break;
            }
            if (condition || goals) {
                Atom *label = atom_symbol(a, "undecided");
                Atom *why = !label ? NULL : condition && goals
                    ? atom_expr3(a, label, condition, goals)
                    : atom_expr2(a, label, condition ? condition : goals);
                Atom *error = why ? atom_error(a, body, why) : NULL;
                if (end && error)
                    *end = cetta_call_raised(error);
                else
                    ok = false;
                break;
            }
        }
        if (!r->delay)
            images = pl_petta_images(p, a, &args, NULL, NULL);
        if (!images || (r->delay && !petta_libpl_delay_packet(r->delay, a, residual, &delayed))) {
            ok = false;
            break;
        }
        Atom *result = function ? images[args.count] : petta_libpl_predicate_result(a, form);
        Bindings b;
        bindings_init(&b);
        ok = result != NULL;
        for (size_t i = 0; i < args.count; i++) {
            if (images[i] != args.names[i] &&
                !bindings_add_var_acyclic(&b, args.names[i], images[i])) {
                ok = false;
                break;
            }
        }
        if (ok) {
            CettaCount size = out->len;
            outcome_set_add(out, result, &b);
            ok = out->len == size + 1;
            if (ok && delayed)
                outcome_set_delay_last(out, delayed);
        }
        bindings_free(&b);
        if (!ok || retract)
            break;
    }
    cetta_prolog_close(p);
    if (before != p->generation)
        ++r->owner->revision;
    return ok;
}
static const char ref_kind[] = "prolog-clause";
static bool add(Provider *r, Arena *a, Atom *form, Atom *slot, bool front,
                PeTTaForm operation, OutcomeSet *out) {
    if (!initialize(r))
        return false;
    CettaLibraryContext *ctx = eval_current_library_context();
    PlClauseRef *ref = NULL;
    uint64_t id = 0;
    Atom *value = NULL;
    if (slot) {
        if (slot->kind != ATOM_VAR)
            return true;
        ref = malloc(sizeof(*ref));
        if (!ref || !cetta_native_handle_alloc(ctx, ref_kind, ref, free, &id)) {
            free(ref);
            return false;
        }
        value = cetta_native_handle_owned_atom(ctx, a, ref_kind, id);
        if (!value) {
            cetta_native_handle_close(ctx, ref_kind, id);
            return false;
        }
    }
    if (!pl_petta_assert(r->p, form, front, ref)) {
        if (id)
            cetta_native_handle_close(ctx, ref_kind, id);
        return false;
    }
    ++r->owner->revision;
    /* Keep the PeTTa representation of a clause reference. The middle
     * field retains the native registry owner across structure copies. */
    if (slot) {
        Atom *parts[] = {atom_symbol(a, "PettaClauseRef"), atom_int(a, (int64_t)r->owner->id),
                         value->expr.elems[2], atom_int(a, (int64_t)ref->birth)};
        value = atom_expr(a, parts, 4);
    }
    return answer(a, out, petta_libpl_predicate_result(a, operation), slot, value);
}
static bool goal(Provider *r, Arena *a, Atom *body, PeTTaForm form, OutcomeSet *out,
                 bool *known, CettaCallOutcome *end) {
    if (body && body->kind == ATOM_SYMBOL)
        body = atom_expr(a, &body, 1);
    if (!body || body->kind != ATOM_EXPR || !body->expr.len ||
        body->expr.elems[0]->kind != ATOM_SYMBOL) {
        if (form != PETTA_FORM_CALL_PREDICATE)
            return true;
        *known = true;
        return body && query(r, a, atom_expr2(a, atom_symbol(a, "call"), body), form, out, end);
    }
    Atom **v = body->expr.elems;
    size_t n = body->expr.len - 1;
    *known = true;
    if (n == 1 && atom_is_symbol(v[0], "working_dir"))
        return answer(a, out, petta_libpl_predicate_result(a, form), v[1],
                      atom_symbol(a, working_dir()));
    if ((n == 1 || n == 2) && (atom_is_symbol(v[0], "asserta") || atom_is_symbol(v[0], "assertz")))
        return add(r, a, v[1], n == 2 ? v[2] : NULL, atom_is_symbol(v[0], "asserta"), form, out);
    if (n == 1 && atom_is_symbol(v[0], "erase")) {
        CettaLibraryContext *ctx = eval_current_library_context();
        Atom *key = v[1];
        if (key->kind != ATOM_EXPR || key->expr.len != 4 ||
            !atom_is_symbol(key->expr.elems[0], "PettaClauseRef"))
            return true;
        Atom **parts = key->expr.elems;
        if (parts[1]->kind != ATOM_GROUNDED || parts[1]->ground.gkind != GV_INT ||
            (uint64_t)parts[1]->ground.ival != r->owner->id || parts[3]->kind != ATOM_GROUNDED ||
            parts[3]->ground.gkind != GV_INT)
            return true;
        Atom *handle = atom_expr3(a, atom_symbol_id(a, g_builtin_syms.native_handle),
                                  atom_string(a, ref_kind), parts[2]);
        PlClauseRef *ref = cetta_native_handle_get_owned(ctx, ref_kind, handle);
        if (!ref || ref->birth != (uint64_t)parts[3]->ground.ival || !r->p ||
            !cetta_prolog_erase(r->p, *ref))
            return true;
        ++r->owner->revision;
        return success(a, form, out);
    }
    if (n == 1 && atom_is_symbol(v[0], "consult")) {
        const char *source = path(v[1]);
        char resolved[PATH_MAX];
        if (!source) {
            /* The predicate form may receive an unevaluated library
             * descriptor. Resolve it through the caller's active roots. */
            PeTTaLibraryReference ref;
            if (!petta_semantics_library_reference(v[1], &ref)) {
                *known = false;
                return true;
            }
            if (!cetta_library_petta_resolve_reference(eval_current_library_context(), &ref,
                                                       resolved, sizeof(resolved)))
                return true;
            source = resolved;
        }
        if (!initialize(r) || cetta_prolog_load(r->p, source, NULL))
            return false;
        ++r->owner->revision;
        return success(a, form, out);
    }
    /* Explicit goals retain Prolog's resolution and error behavior,
     * including autoload of library predicates. */
    return query(r, a, body, form, out, end);
}
static bool dispatch(Provider *r, Arena *a, Atom *expr, Atom *expected, OutcomeSet *out,
                     bool *known, CettaCallOutcome *end) {
    Atom **v = expr->expr.elems;
    size_t n = expr->expr.len - 1;
    SymbolId id = atom_symbol_current_id(v[0]);
    PeTTaForm form = petta_semantics_table_form(id);
    if (n == 1 && form == PETTA_FORM_IMPORT_PROLOG_FUNCTION) {
        if (!register_name(r, v[1]))
            return true;
        *known = true;
        return success(a, form, out);
    }
    if (n == 1 && form == PETTA_FORM_TRANSLATE_PREDICATE)
        return goal(r, a, v[1], form, out, known, end);
    Atom *body = NULL;
    if (n == 1 && form == PETTA_FORM_CALL_PREDICATE) {
        body = v[1];
        Atom *inner;
        while (petta_libpl_predicate_body(body, &inner))
            body = inner;
        return goal(r, a, body, form, out, known, end);
    }
    if (n == 1 && (form == PETTA_FORM_ASSERTA_PREDICATE ||
                   form == PETTA_FORM_ASSERTZ_PREDICATE || form == PETTA_FORM_RETRACT_PREDICATE)) {
        *known = true;
        const char *operation = form == PETTA_FORM_RETRACT_PREDICATE ? "retract"
                              : form == PETTA_FORM_ASSERTA_PREDICATE ? "asserta" : "assertz";
        Atom *call = atom_expr2(a, atom_symbol(a, operation), v[1]);
        return call && query(r, a, call, form, out, end);
    }
    if (n == 0 &&
        (atom_is_symbol(v[0], "exists_file") || atom_is_symbol(v[0], "consult") ||
         atom_is_symbol(v[0], "use_module")) &&
        (atom_is_symbol(v[0], "exists_file") || arities(r, id, n).exact)) {
        *known = true;
        return function_path(r, a, v[0], expected, out);
    }
    if (!arities(r, id, n).exact)
        return true;
    *known = true;
    if (form == PETTA_FORM_PROCESS_METTA_STRING) {
        /* The evaluator owns document loading and publishes its effects. */
        *known = false;
        return true;
    }
    if (n == 0 && atom_is_symbol(v[0], "working_dir"))
        return answer(a, out, atom_symbol(a, working_dir()), NULL, NULL);
    return query(r, a, expr, PETTA_FORM_NONE, out, end);
}
typedef struct {
    Provider *provider;
    Arena *arena;
    Atom *expression, *expected;
    OutcomeSet *out;
    bool *known;
    CettaCallOutcome *end;
} Request;

static bool serve(void *context) {
    Request *q = context;
    return dispatch(q->provider, q->arena, q->expression, q->expected, q->out, q->known, q->end);
}

/* Text relations have a native interpretation in either PeTTa profile.
 * A meta-call, an import or a definition supplied by another program
 * still needs the ordinary predicate capability. */
static bool text_relation(PeTTaForm form, const Atom *expression) {
    if (expression->expr.len != 2 || (form != PETTA_FORM_TRANSLATE_PREDICATE &&
                                      form != PETTA_FORM_CALL_PREDICATE))
        return false;
    Atom *body = expression->expr.elems[1], *inner;
    if (form == PETTA_FORM_CALL_PREDICATE)
        while (petta_libpl_predicate_body(body, &inner))
            body = inner;
    if (body->kind != ATOM_EXPR || !body->expr.len || body->expr.elems[0]->kind != ATOM_SYMBOL)
        return false;
    Atom *head = body->expr.elems[0];
    const char *name = atom_name_cstr(head);
    return name && strlen(name) == atom_symbol_length(head) &&
           pl_iso_text_relation(name, body->expr.len - 1);
}

bool petta_libpl_call(CettaLibPrologRuntime *runtime, Arena *a, Atom *expression, Atom *expected,
                      const Bindings *environment, OutcomeSet *out, bool *known,
                      CettaCallOutcome *end, const CettaDelayView *delay) {
    if (end)
        *end = cetta_call_failure();
    if (!known)
        return false;
    *known = false;
    if (!runtime || !a || !expected || !environment || !out || !expression ||
        expression->kind != ATOM_EXPR || !expression->expr.len ||
        expression->expr.elems[0]->kind != ATOM_SYMBOL)
        return true;
    SymbolId id = atom_symbol_current_id(expression->expr.elems[0]);
    PeTTaForm form = petta_semantics_table_form(id);
    CettaLibraryContext *ctx = eval_current_library_context();
    if (!eval_current_profile_enables_cetta_extensions() &&
        !cetta_library_petta_lib_import_enabled(ctx) &&
        !(form == PETTA_FORM_TRANSLATE_PREDICATE && cetta_library_petta_tabling_enabled(ctx)) &&
        !text_relation(form, expression))
        return true;
    if (form != PETTA_FORM_CALL_PREDICATE && form != PETTA_FORM_ASSERTA_PREDICATE &&
        form != PETTA_FORM_ASSERTZ_PREDICATE && form != PETTA_FORM_RETRACT_PREDICATE &&
        form != PETTA_FORM_TRANSLATE_PREDICATE && form != PETTA_FORM_IMPORT_PROLOG_FUNCTION &&
        !petta_libpl_named_arity(runtime, id, expression->expr.len - 1).exact)
        return true;
    Atom *expr = bindings_apply_if_vars(environment, a, expression);
    Atom *dest = bindings_apply_if_vars(environment, a, expected);
    Provider *r = acquire(runtime);
    if (!r || !expr || !dest)
        return false;
    PettaLibplDelay input = {.service = delay ? delay->service : NULL};
    if (input.service && !petta_libpl_delay_collect(&input, a, environment, expr))
        return false;
    CETTA_SCOPED_WORLD(world); /* what Prolog calls back may need it */
    pthread_mutex_lock(&r->lock);
    const PettaLibplDelay *prev = r->delay;
    Arena *outer = r->answers;
    r->delay = delay ? &input : NULL;
    r->answers = a;
    Provider *previous = serving;
    serving = r;
    Request request = {r, a, expr, dest, out, known, end};
    bool ok = r->p && r->p->active ? pl_nested_query(r->p, serve, &request) : serve(&request);
    publish_flags(r);
    if (!publish_tables(r))
        ok = false;
    serving = previous;
    r->delay = prev;
    r->answers = outer;
    pthread_mutex_unlock(&r->lock);
    return ok;
}
