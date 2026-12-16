/* PeTTa's predicate and source-import provider in a build without libswipl.
 * The legacy explicit foreign interface keeps its own availability probe. */
#define _POSIX_C_SOURCE 200809L
#include "internal.h"
#include "atoms.h"
#include "petta_libpl.h"
#include "petta_priority_heap.h"
#include "src/library.h"
#include "native_handle.h"
#include "term_graph.h"
#include <pthread.h>
#include <stdatomic.h>
#include <sys/stat.h>

typedef struct {
    SymbolId head;
    unsigned arity;
} ImportEntry;
typedef struct {
    Pl *p;
    CettaLibPrologRuntime *owner;
    pthread_mutex_t lock;
    ImportEntry *imports;
    _Atomic size_t count;
    unsigned libraries;
    Arena *output;
} Provider;
struct CettaLibPrologRuntime {
    uint64_t id;
    _Atomic uint64_t revision;
    _Atomic(Provider *) state;
};
static _Atomic uint64_t instances;
static _Thread_local uint64_t reads;

/* An inactive capability needs only its read token. Allocate and publish
 * the import table and its lock on the first admitted operation. */
CettaLibPrologRuntime *cetta_lib_prolog_runtime_new(void) {
    CettaLibPrologRuntime *r = malloc(sizeof(*r));
    if (r) {
        r->id = ++instances;
        atomic_init(&r->revision, 1);
        atomic_init(&r->state, NULL);
    }
    return r;
}
static Provider *acquire(CettaLibPrologRuntime *runtime) {
    Provider *r = runtime->state;
    if (r)
        return r;
    r = calloc(1, sizeof(*r));
    if (!r || pthread_mutex_init(&r->lock, NULL)) {
        free(r);
        return NULL;
    }
    r->owner = runtime;
    atomic_init(&r->count, 0);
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
        free(r->imports);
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
uint64_t petta_libpl_capability_revision(const CettaLibPrologRuntime *r) {
    return r ? r->revision : 0;
}
CettaLibPrologReadToken petta_libpl_capability_token(const CettaLibPrologRuntime *r) {
    return r ? (CettaLibPrologReadToken){r->id, r->revision} : (CettaLibPrologReadToken){0};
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

static bool register_arity(Provider *r, SymbolId id, unsigned arity) {
    size_t n = r->count;
    for (size_t i = 0; i < n; i++)
        if (r->imports[i].head == id && r->imports[i].arity == arity)
            return true;
    ImportEntry *entries = realloc(r->imports, (n + 1) * sizeof(*entries));
    if (!entries)
        return false;
    r->imports = entries;
    entries[n] = (ImportEntry){id, arity};
    r->count = n + 1;
    ++r->owner->revision;
    return true;
}
static PeTTaNamedArity arities(Provider *r, SymbolId id, CettaExprLen supplied) {
    PeTTaNamedArity result = {0};
    for (size_t i = 0; i < r->count; i++) {
        ImportEntry e = r->imports[i];
        if (e.head != id)
            continue;
        result.known = true;
        result.exact |= supplied == e.arity;
        result.larger |= supplied < e.arity;
        result.smaller |= supplied > e.arity;
    }
    return result;
}
/* Most application heads see no predicate imports. Keep the lock and
 * the linear search out of that path, including the two arity readers. */
static __attribute__((noinline)) PeTTaNamedArity registered_arity(Provider *r, SymbolId id,
                                                                  CettaExprLen supplied) {
    pthread_mutex_lock(&r->lock);
    PeTTaNamedArity result = arities(r, id, supplied);
    pthread_mutex_unlock(&r->lock);
    return result;
}
PeTTaNamedArity petta_libpl_named_arity(CettaLibPrologRuntime *runtime, SymbolId id,
                                        CettaExprLen supplied) {
    Provider *r = runtime ? runtime->state : NULL;
    if (!r || !r->count)
        return (PeTTaNamedArity){0};
    return registered_arity(r, id, supplied);
}
PeTTaNamedArity petta_libpl_named_arity_including_resolved(CettaLibPrologRuntime *r, SymbolId id,
                                                           CettaExprLen n) {
    return petta_libpl_named_arity(r, id, n);
}
PeTTaNamedArity petta_libpl_named_arity_resolving(CettaLibPrologRuntime *r, SymbolId id,
                                                  CettaExprLen n) {
    return petta_libpl_named_arity(r, id, n);
}
static bool defined(Provider *r, SymbolId id, size_t arity) {
    if (!r->p || arity > PL_MAX_ARITY || g_symbols != r->p->symbols)
        return false;
    Pred *pred = pl_pred(r->p, symbol_bytes(g_symbols, id), arity, false);
    return pred && pred->defined;
}
bool petta_libpl_predicate_defined(CettaLibPrologRuntime *runtime, SymbolId id, size_t arity) {
    if (!runtime || !g_symbols || !id)
        return false;
    petta_libpl_record_live_table_read();
    Provider *r = runtime->state;
    if (!r)
        return false;
    pthread_mutex_lock(&r->lock);
    bool found = defined(r, id, arity);
    pthread_mutex_unlock(&r->lock);
    return found;
}

static const struct {
    const char *name;
    unsigned arity;
} heap_predicates[] = {{"empty_heap", 1},
                       {"add_to_heap", 4},
                       {"get_from_heap", 4},
                       {"min_of_heap", 3},
                       {"heap_size", 2}};
static bool heap_op(const char *name, unsigned *arity) {
    for (size_t i = 0; i < sizeof(heap_predicates) / sizeof(heap_predicates[0]); i++)
        if (!strcmp(name, heap_predicates[i].name)) {
            *arity = heap_predicates[i].arity;
            return true;
        }
    return false;
}

static PlRelationResult heap_call(Arena *a, Atom **terms, unsigned n) {
    PettaPriorityHeapAnswer answer;
    switch (petta_priority_heap_relation(a, atom_expr(a, terms, n - 1), &answer)) {
    case PETTA_PRIORITY_HEAP_NO_ANSWER: return PL_RELATION_FAIL;
    case PETTA_PRIORITY_HEAP_DECLINED: return PL_RELATION_TYPE;
    case PETTA_PRIORITY_HEAP_CAPACITY: return PL_RELATION_MEMORY;
    case PETTA_PRIORITY_HEAP_ANSWER: break;
    }
    if (answer.key) {
        terms[2] = answer.key;
        terms[3] = answer.value;
    }
    terms[n - 1] = answer.result;
    return PL_RELATION_OK;
}
/* These imports enable the native operations defined for each library.
 * Unimplemented predicates still raise a procedure existence error. */
static bool enable_library(Provider *r, Name name) {
    unsigned feature = !strcmp(name, "heaps")     ? PL_HEAPS
                       : !strcmp(name, "filesex") ? PL_FILESEX
                       : !strcmp(name, "process") ? PL_PROCESS
                       : !strcmp(name, "random")  ? PL_RANDOM
                                                  : 0;
    if (!feature)
        return false;
    if (!(r->libraries & feature)) {
        r->libraries |= feature;
        ++r->owner->revision;
    }
    return true;
}
static bool extension(Pl *p, Goal *g, bool *found) {
    Provider *r = p->host;
    Term *call = deref(g->term);
    if (has(call, "use_module", 1) && has(arg(call, 0), "library", 1) &&
        is_atom(arg(arg(call, 0), 0)) && enable_library(r, pl_name(arg(arg(call, 0), 0)))) {
        *found = true;
        return true;
    }
    bool host = pl_host_builtin(p, call, r->libraries, found);
    if (*found)
        return host;
    if (has(call, "=@=", 2) || has(call, "\\=@=", 2)) {
        *found = true;
        return pl_host_variant(p, arg(call, 0), arg(call, 1)) == has(call, "=@=", 2);
    }
    if (has(call, "is_list", 1)) {
        *found = true;
        Term *tail = pl_list_tail(arg(call, 0), NULL);
        return tail && has(tail, "[]", 0);
    }
    if (has(call, "cyclic_term", 1)) {
        *found = true;
        return !pl_acyclic(p, arg(call, 0));
    }
    bool handled = false;
    bool ok = pl_host_text(p, g, &handled);
    if (handled || p->error) {
        *found = true;
        return ok;
    }
    unsigned arity;
    if (!(r->libraries & PL_HEAPS) || !heap_op(pl_name(call), &arity) || arity != pl_arity(call))
        return false;
    *found = true;
    switch (pl_petta_relation(p, r->output, call, heap_call)) {
    case PL_RELATION_MEMORY: pl_exhausted();
    case PL_RELATION_FAIL: return false;
    case PL_RELATION_TYPE: return pl_type(p, "heap", arg(call, 0));
    case PL_RELATION_OK: return true;
    }
    abort();
}

static bool initialize(Provider *r) {
    if (r->p)
        return r->p->symbols == g_symbols;
    CettaTermDomain *d = cetta_library_context_term_domain(eval_current_library_context());
    if (!d || cetta_term_domain_symbols(d) != g_symbols)
        return false;
    Pl *p = cetta_prolog_new_in_domain(d, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    if (!p)
        return false;
    p->host = r;
    p->double_quotes = "string";
    p->extension = extension;
    if (cetta_prolog_load(
            p, NULL,
            ":- op(700,xfx,[=@=,\\=@=]). "
            "'get-atoms'(Space,Pattern):-current_predicate(Space/N),functor(H,Space,N),"
            "clause(H,true),H=..[Space|Pattern]. "
            "plus(A,B,C):- (var(A)-> A is C-B ; var(B)-> B is C-A ; C is A+B). "
            "between(A,B,I):-integer(A),integer(B),A=<B,"
            "(nonvar(I)->integer(I),A=<I,I=<B ; I=A ; A<B,N is A+1,between(N,B,I)). "
            "member(X,[X|_]). member(X,[_|R]):-member(X,R). "
            "append([],Ys,Ys). append([X|Xs],Ys,[X|Zs]):-append(Xs,Ys,Zs). "
            "memberchk(X,Xs):-member(X,Xs),!. "
            "intersection([],_,[]). "
            "intersection([X|Xs],Ys,Zs):- (memberchk(X,Ys)->Zs=[X|Rest];Zs=Rest),"
            "intersection(Xs,Ys,Rest). "
            "forall(Condition,Action):- \\+ (call(Condition), \\+ call(Action)). "
            "'+'(A,B,C):-C is A+B. "
            "length(L,N):- (var(N)->'$count'(L,0,N);integer(N),N>=0,'$list'(N,L)). "
            "'$count'([],N,N). '$count'([_|R],I,N):-J is I+1,'$count'(R,J,N). "
            "'$list'(0,[]). '$list'(N,[_|R]):-N>0,M is N-1,'$list'(M,R). "
            "nth0(I,L,X):-nth0(I,L,X,_). "
            "nth0(I,L,X,R):- (var(I)->'$choose'(L,X,R,0,I);integer(I),I>=0,'$index'(I,L,X,R)). "
            "'$choose'([X|Xs],X,Xs,I,I). "
            "'$choose'([Y|Ys],X,[Y|Zs],I,N):-J is I+1,'$choose'(Ys,X,Zs,J,N). "
            "'$index'(0,[X|Xs],X,Xs). "
            "'$index'(I,[Y|Ys],X,[Y|Zs]):-I>0,J is I-1,'$index'(J,Ys,X,Zs).")) {
        cetta_prolog_free(p);
        return false;
    }
    r->p = p;
    return true;
}
static bool register_name(Provider *r, Atom *name) {
    if (!name || name->kind != ATOM_SYMBOL)
        return false;
    SymbolId id = name->sym_id;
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
    unsigned arity = pl_host_arity(s, r->libraries);
    if (arity)
        return register_arity(r, id, arity - 1);
    if (heap_op(s, &arity)) {
        enable_library(r, "heaps");
        return register_arity(r, id, arity - 1);
    }
    if (!initialize(r))
        return false;
    bool found = false;
    for (size_t i = 0; i < PL_PRED_BUCKETS; i++)
        for (Pred *pred = r->p->preds[i]; pred; pred = pred->next)
            if (pred->defined && pred->name == s && pred->arity) {
                if (!register_arity(r, id, pred->arity - 1))
                    return false;
                found = true;
            }
    return found;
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
static bool success(Arena *a, OutcomeSet *out) {
    return answer(a, out, petta_semantics_success_value(a), NULL, NULL);
}
static const char *path(Atom *a) {
    if (!a)
        return NULL;
    if (a->kind == ATOM_SYMBOL) {
        const char *s = atom_name_cstr(a);
        return s && strlen(s) == symbol_len(g_symbols, a->sym_id) ? s : NULL;
    }
    if (a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        strlen(a->ground.sval) == atom_string_len(a))
        return a->ground.sval;
    return NULL;
}
static bool cyclic(const Atom *a, void *ctx) {
    (void)ctx;
    const CettaTermGraphRef *ref = atom_term_graph_ref(a);
    return ref && term_graph_infinite(ref->graph, ref->node);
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
static bool query(Provider *r, Arena *a, Atom *body, bool function, OutcomeSet *out,
                  CettaCallOutcome *end) {
    if (!initialize(r))
        return false;
    Pl *p = r->p;
    uint64_t before = p->generation;
    PlArguments args = {0};
    if (!pl_petta_open(p, a, body, function, &args))
        return false;
    bool ok = true;
    for (;;) {
        PlStatus state = cetta_prolog_next(p, 1024);
        if (state == PL_DONE)
            break;
        if (state == PL_EXCEPTION) {
            Atom *ball = cetta_prolog_exception_atom(p, a);
            if (end && ball)
                *end = cetta_call_raised(atom_expr2(a, atom_symbol(a, "Error"), ball));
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
        Atom **images = pl_petta_images(p, a, &args);
        if (!images) {
            ok = false;
            break;
        }
        Atom *result = function ? images[args.count] : petta_semantics_success_value(a);
        Bindings b;
        bindings_init(&b);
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
        }
        bindings_free(&b);
        if (!ok)
            break;
    }
    cetta_prolog_close(p);
    if (before != p->generation)
        ++r->owner->revision;
    return ok;
}
static const char ref_kind[] = "prolog-clause";
static bool add(Provider *r, Arena *a, Atom *form, Atom *slot, bool front, OutcomeSet *out) {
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
    return answer(a, out, petta_semantics_success_value(a), slot, value);
}
static bool goal(Provider *r, Arena *a, Atom *body, OutcomeSet *out, bool *known,
                 CettaCallOutcome *end) {
    if (!body || body->kind != ATOM_EXPR || !body->expr.len ||
        body->expr.elems[0]->kind != ATOM_SYMBOL)
        return true;
    Atom **v = body->expr.elems;
    size_t n = body->expr.len - 1;
    *known = true;
    if (n == 1 && (atom_is_symbol(v[0], "cyclic_term") || atom_is_symbol(v[0], "acyclic_term"))) {
        bool cycle = atom_structural_has_rational(v[1]) && atom_graph_any(v[1], cyclic, NULL);
        return cycle != atom_is_symbol(v[0], "cyclic_term") || success(a, out);
    }
    if (n == 1 && atom_is_symbol(v[0], "working_dir"))
        return answer(a, out, petta_semantics_success_value(a), v[1],
                      atom_symbol(a, working_dir()));
    if (n == 2 && atom_is_symbol(v[0], "file_directory_name") && path(v[1])) {
        const char *s = path(v[1]);
        const char *slash = strrchr(s, '/');
        size_t len = slash ? (size_t)(slash - s) : 0;
        if (!slash)
            s = ".";
        if (!len)
            len = 1;
        SymbolId id = symbol_try_intern_bytes(g_symbols, (const uint8_t *)s, len);
        return id && answer(a, out, petta_semantics_success_value(a), v[2], atom_symbol_id(a, id));
    }
    if (n == 3 && atom_is_symbol(v[0], "directory_file_path") && path(v[1]) && path(v[2])) {
        const char *dir = path(v[1]), *name = path(v[2]);
        size_t len = strlen(dir);
        if (strlen(name) > SIZE_MAX - len - 2)
            return false;
        char *joined = arena_alloc(a, len + strlen(name) + 2);
        sprintf(joined, "%s%s%s", dir, len && dir[len - 1] != '/' ? "/" : "", name);
        return answer(a, out, petta_semantics_success_value(a), v[3], atom_symbol(a, joined));
    }
    if ((n == 1 || n == 2) && (atom_is_symbol(v[0], "asserta") || atom_is_symbol(v[0], "assertz")))
        return add(r, a, v[1], n == 2 ? v[2] : NULL, atom_is_symbol(v[0], "asserta"), out);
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
        PlClauseRef *ref = cetta_native_handle_get_owned(ctx, handle, ref_kind);
        if (!ref || ref->birth != (uint64_t)parts[3]->ground.ival || !r->p ||
            !cetta_prolog_erase(r->p, *ref))
            return true;
        ++r->owner->revision;
        return success(a, out);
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
        return success(a, out);
    }
    if (n == 1 && atom_is_symbol(v[0], "use_module")) {
        Atom *lib = NULL;
        if (atom_petta_prolog_compound_body(v[1], &lib) && lib->expr.len == 2 &&
            atom_is_symbol(lib->expr.elems[0], "library") && path(lib->expr.elems[1]) &&
            enable_library(r, path(lib->expr.elems[1]))) {
            return success(a, out);
        }
    }
    /* A first explicit call can name a prelude predicate before any
     * source file or function has been imported. */
    if (!initialize(r))
        return false;
    unsigned arity;
    if (((r->libraries & PL_HEAPS) && heap_op(atom_name_cstr(v[0]), &arity) && n == arity) ||
        (n && pl_host_arity(atom_name_cstr(v[0]), r->libraries) == n) ||
        defined(r, v[0]->sym_id, n) || atom_is_symbol(v[0], "get-atoms") ||
        (n <= PL_MAX_ARITY && pl_known(atom_name_cstr(v[0]), n)))
        return query(r, a, body, false, out, end);
    *known = false;
    return true;
}
static bool dispatch(Provider *r, Arena *a, Atom *expr, Atom *expected, OutcomeSet *out,
                     bool *known, CettaCallOutcome *end) {
    Atom **v = expr->expr.elems;
    size_t n = expr->expr.len - 1;
    SymbolId id = v[0]->sym_id;
    PeTTaForm form = petta_semantics_form(id);
    if (n == 1 && form == PETTA_FORM_IMPORT_PROLOG_FUNCTION) {
        if (!register_name(r, v[1]))
            return true;
        *known = true;
        return success(a, out);
    }
    if (n == 1 && form == PETTA_FORM_TRANSLATE_PREDICATE)
        return goal(r, a, v[1], out, known, end);
    Atom *body = NULL;
    if (n == 1 && atom_petta_prolog_compound_body(v[1], &body)) {
        if (form == PETTA_FORM_CALL_PREDICATE)
            return goal(r, a, body, out, known, end);
        if (form == PETTA_FORM_ASSERTA_PREDICATE || form == PETTA_FORM_ASSERTZ_PREDICATE) {
            *known = true;
            return add(r, a, v[1], NULL, form == PETTA_FORM_ASSERTA_PREDICATE, out);
        }
        if (form == PETTA_FORM_RETRACT_PREDICATE) {
            *known = true;
            if (!initialize(r))
                return false;
            Atom *call = atom_expr2(a, atom_symbol(a, "retract"), v[1]);
            if (!pl_petta_open(r->p, a, call, false, NULL))
                return false;
            PlStatus status = cetta_prolog_next(r->p, -1);
            cetta_prolog_close(r->p);
            if (status == PL_ANSWER)
                ++r->owner->revision;
            return (status == PL_DONE || status == PL_ANSWER) &&
                   answer(a, out, petta_semantics_boolean_value(a, status == PL_ANSWER), NULL,
                          NULL);
        }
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
    return query(r, a, expr, true, out, end);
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
    if (!eval_current_profile_enables_cetta_extensions() &&
        !cetta_library_petta_lib_import_enabled(eval_current_library_context()))
        return true;
    SymbolId id = expression->expr.elems[0]->sym_id;
    PeTTaForm form = petta_semantics_form(id);
    if (form != PETTA_FORM_CALL_PREDICATE && form != PETTA_FORM_ASSERTA_PREDICATE &&
        form != PETTA_FORM_ASSERTZ_PREDICATE && form != PETTA_FORM_RETRACT_PREDICATE &&
        form != PETTA_FORM_TRANSLATE_PREDICATE && form != PETTA_FORM_IMPORT_PROLOG_FUNCTION &&
        !petta_libpl_named_arity(runtime, id, expression->expr.len - 1).exact)
        return true;
    if (delay && cetta_delay_holds(delay->service))
        return true;
    Atom *expr = bindings_apply_if_vars(environment, a, expression);
    Atom *dest = bindings_apply_if_vars(environment, a, expected);
    Provider *r = acquire(runtime);
    if (!r || !expr || !dest)
        return false;
    pthread_mutex_lock(&r->lock);
    r->output = a;
    bool ok = dispatch(r, a, expr, dest, out, known, end);
    r->output = NULL;
    pthread_mutex_unlock(&r->lock);
    return ok;
}
