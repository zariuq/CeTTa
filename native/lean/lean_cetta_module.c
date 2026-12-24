/* lib_lean checks with the same declaration history as cetta --lang lean.
 *
 * Theories and admitted declarations are opaque native handles under the
 * "lean" brand. A handle is authenticated when it is opened.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "lean_cetta_module.h"
#include "lean_authored.h"
#include "lean_history.h"
#include "seal.h"
#include "eval.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    LeanHistory    *history;
    atomic_size_t   refs;
    pthread_mutex_t gate;
} LeanTheory;

typedef struct {
    atomic_size_t   refs;
    LeanTheory     *owner;
    LeanDeclaration declaration;
} LeanTheorem;

static atomic_size_t g_live_theories = 0;
static atomic_size_t g_live_theorems = 0;

static CettaSealBrandCell g_brand = CETTA_SEAL_BRAND_CELL_INIT("lean");
static const char g_theory_kind = 'T';
static const char g_theorem_kind = 'D';

static void theory_ref(void *p) {
    LeanTheory *t = (LeanTheory *)p;
    if (atomic_fetch_add(&t->refs, 1u) == SIZE_MAX) abort();
}

static void theory_unref(LeanTheory *t) {
    if (!t || atomic_fetch_sub(&t->refs, 1u) != 1u) return;
    lean_history_free(t->history);
    pthread_mutex_destroy(&t->gate);
    free(t);
    atomic_fetch_sub(&g_live_theories, 1u);
}

static void free_theory(void *p) { theory_unref((LeanTheory *)p); }

static void theorem_ref(void *p) {
    LeanTheorem *d = (LeanTheorem *)p;
    if (atomic_fetch_add(&d->refs, 1u) == SIZE_MAX) abort();
}

static void free_theorem(void *p) {
    LeanTheorem *d = (LeanTheorem *)p;
    if (!d || atomic_fetch_sub(&d->refs, 1u) != 1u) return;
    free(d->declaration.name);
    if (d->owner) {
        theory_unref(d->owner);
        atomic_fetch_sub(&g_live_theorems, 1u);
    }
    free(d);
}

static void *unseal_handle(Atom *atom, const void *kind) {
    CettaSealObject *brand = cetta_seal_brand_get(&g_brand, NULL);
    void *resource = NULL;
    if (!brand || cetta_seal_unseal_native(brand, cetta_seal_atom_object(atom),
                                           kind, &resource) != CETTA_SEAL_OK)
        return NULL;
    return resource;
}

static Atom *seal_handle(Arena *a, const void *kind, void *resource,
                         void (*retain)(void *), void (*release)(void *)) {
    CettaSealObject *brand = cetta_seal_brand_get(&g_brand, NULL);
    if (!brand) return NULL;
    CettaSealNativePayload payload = { kind, resource, retain, release };
    CettaSealObject *box = NULL;
    if (cetta_seal_native(brand, &payload, &box) != CETTA_SEAL_OK) return NULL;
    Atom *atom = cetta_seal_object_atom(a, box);
    cetta_seal_release(box);
    return atom;
}

static const char *text_arg(Atom *x) {
    if (!x) return NULL;
    if (x->kind == ATOM_SYMBOL) return atom_name_cstr(x);
    if (x->kind == ATOM_GROUNDED && x->ground.gkind == GV_STRING &&
        !memchr(x->ground.sval, 0, atom_string_len(x)))
        return x->ground.sval;
    return NULL;
}

static bool uint_arg(Atom *x, uint64_t *out) {
    if (!x || x->kind != ATOM_GROUNDED || x->ground.gkind != GV_INT || x->ground.ival < 0)
        return false;
    *out = (uint64_t)x->ground.ival;
    return true;
}

static Atom *mk_expr2(Arena *a, const char *h, Atom *x) {
    Atom *it[2] = { atom_symbol(a, h), x };
    return atom_expr(a, it, 2);
}

static Atom *mk_expr3(Arena *a, const char *h, Atom *x, Atom *y) {
    Atom *it[3] = { atom_symbol(a, h), x, y };
    return atom_expr(a, it, 3);
}

static Atom *mk_verdict_err(Arena *a, LeanVerdict v, const char *subject, const char *why) {
    static const char *const tags[] = {"Checked", "Refused", "Declined", "Fault", "Resource"};
    return mk_expr3(a, tags[v],
                    atom_string(a, subject ? subject : ""),
                    atom_string(a, why ? why : "check failed"));
}

static Atom *mk_string_list(Arena *a, char *const *items, size_t n) {
    if (n == 0) return atom_expr(a, NULL, 0);
    Atom **arr = (Atom **)arena_alloc(a, sizeof(Atom *) * n);
    for (size_t i = 0; i < n; i++) arr[i] = atom_string(a, items[i]);
    return atom_expr(a, arr, (CettaExprLen)n);
}

static Atom *mk_hash(Arena *a, uint64_t hash) {
    char digits[17];
    snprintf(digits, sizeof digits, "%016" PRIx64, hash);
    return atom_string(a, digits);
}

/* The hashes of the statement and, when there is one, of the proof. */
static Atom *mk_statement(Arena *a, const LeanDeclaration *d) {
    return mk_expr2(a, "Statement", mk_hash(a, d->type));
}

static Atom *mk_proof(Arena *a, const LeanDeclaration *d) {
    return mk_expr2(a, "Proof", d->has_proof ? mk_hash(a, d->proof) : atom_symbol(a, "None"));
}

static Atom *mk_checked_atom(Arena *a, const LeanObservation *o) {
    Atom *items[6] = {
        atom_symbol(a, "Checked"),
        mk_expr2(a, "Root", atom_string(a, o->root.name)),
        mk_statement(a, &o->root),
        mk_proof(a, &o->root),
        mk_expr2(a, "Declarations", atom_int(a, (int64_t)o->added)),
        mk_expr2(a, "Axioms", mk_string_list(a, o->axioms, o->naxioms))
    };
    return atom_expr(a, items, 6);
}

/* Which axioms a theory may assume, fixed for the lifetime of a handle. */
static bool profile(const char *spec, CettaLeanProfile *policy) {
    if (!strcmp(spec, "standard")) *policy = CETTA_LEAN_PROFILE_STANDARD;
    else if (!strcmp(spec, "open")) *policy = CETTA_LEAN_PROFILE_OPEN;
    else if (!strcmp(spec, "sealed")) *policy = CETTA_LEAN_PROFILE_SEALED;
    else return false;
    return true;
}

static bool open_theory(LeanTheory *t, const char *spec, char *error, size_t cap) {
    CettaLeanCliOpts opts = {.max_steps=CETTA_LEAN_DECLARATION_WORK, .per_declaration=true};
    if (!profile(spec, &opts.profile)) {
        snprintf(error, cap, "unknown Lean profile '%s'", spec);
        return false;
    }
    const char *reason;
    t->history = lean_history_new(&opts, &reason);
    if (!t->history) {
        snprintf(error, cap, "%s", reason);
        return false;
    }
    return true;
}

static LeanTheory *make_theory_obj(const char *profile_spec, char *err_buf, size_t err_cap) {
    LeanTheory *t = calloc(1, sizeof *t);
    if (!t) {
        snprintf(err_buf, err_cap, "out of memory allocating Lean theory");
        return NULL;
    }
    if (!open_theory(t, profile_spec, err_buf, err_cap)) { free(t); return NULL; }
    atomic_init(&t->refs, 1u);
    pthread_mutexattr_t attr;
    pthread_mutexattr_init(&attr);
    pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE);
    pthread_mutex_init(&t->gate, &attr);
    pthread_mutexattr_destroy(&attr);
    atomic_fetch_add(&g_live_theories, 1u);
    return t;
}

typedef enum { LOAD_ENV, LOAD_CHECK, LOAD_ADD, CHECK_OVER } LoadMode;

static Atom *added(Arena *a, size_t n, Atom **verdicts) {
    Atom *items[] = {
        atom_symbol(a, "Added"),
        mk_expr2(a, "Declarations", atom_int(a, (int64_t)n)),
        mk_expr2(a, "Verdicts", atom_expr(a, verdicts, (CettaExprLen)n))
    };
    return atom_expr(a, items, 3);
}

/* A sealed environment becomes observable only under its owner's lock. */
static Atom *load(Arena *a, LeanTheory *t, const char *path, const char *data,
                  size_t len, LoadMode mode) {
    LeanHistory *h = t->history;
    FILE *f = data ? fmemopen((void *)data, len, "r") : fopen(path, "rb");
    if (!f) return mk_verdict_err(a, LEAN_FAULT, path, "cannot open export");
    LeanObservation answer = {0};
    bool checking = mode == LOAD_CHECK || mode == CHECK_OVER;
    LeanVerdict status = checking ? lean_history_check(h, f, mode == LOAD_CHECK, &answer) :
                                    lean_history_read(h, f, &(CettaLeanCliOpts){0});
    fclose(f);
    LeanHistoryInfo info = lean_history_info(h);
    if (status != LEAN_ACCEPT) {
        if (!checking) {
            answer.attempted = lean_history_name(h, info.size);
            answer.reason = info.reason;
        }
        Atom *out = mk_verdict_err(a, status, answer.attempted ? answer.attempted : path, answer.reason);
        lean_observation_free(&answer);
        return out;
    }
    if (mode == LOAD_ENV) return NULL;
    size_t n = info.added;
    if (mode == LOAD_ADD) {
        Atom **items = arena_alloc(a, n*sizeof(*items));
        for (size_t j = 0; j < n; ++j) {
            char *name = lean_history_name(h, info.size-n+j);
            if (!name) return mk_verdict_err(a, LEAN_FAULT, path, "reading declaration name");
            items[j] = mk_expr2(a, "Accepted", atom_string(a, name));
            free(name);
        }
        return added(a, n, items);
    }
    Atom *out = mk_checked_atom(a, &answer);
    lean_observation_free(&answer);
    return out;
}

static Atom *op_theory(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_FAULT, "lean:theory", "expected 1 argument");
    const char *spec = text_arg(args[0]);
    if (!spec) return mk_verdict_err(a, LEAN_FAULT, "lean:theory", "profile must be string or symbol");
    char err[512] = {0};
    LeanTheory *t = make_theory_obj(spec, err, sizeof err);
    if (!t) return mk_verdict_err(a, LEAN_FAULT, spec, err);
    Atom *sealed = seal_handle(a, &g_theory_kind, t, theory_ref, free_theory);
    theory_unref(t);
    if (!sealed) return mk_verdict_err(a, LEAN_FAULT, spec, "failed to seal Lean theory");
    return sealed;
}

static Atom *open_file(Arena *a, Atom **args, uint32_t nargs, LoadMode mode) {
    const char *op = mode == LOAD_ENV ? "lean:environment" : "lean:check-file";
    const char *path = nargs == 2 ? text_arg(args[0]) : NULL;
    const char *spec = nargs == 2 ? text_arg(args[1]) : NULL;
    if (path && !spec && mode == LOAD_CHECK) {
        LeanTheory *base = unseal_handle(args[1], &g_theory_kind);
        if (!base) return mk_verdict_err(a, LEAN_REFUSE, op, "expected a profile or a live sealed Lean theory handle");
        pthread_mutex_lock(&base->gate);
        Atom *out = load(a, base, path, NULL, 0, CHECK_OVER);
        pthread_mutex_unlock(&base->gate);
        return out;
    }
    if (!path || !spec) return mk_verdict_err(a, LEAN_FAULT, op, "expected path and profile");
    char err[512] = {0};
    LeanTheory *t = make_theory_obj(spec, err, sizeof err);
    if (!t) return mk_verdict_err(a, LEAN_FAULT, path, err);
    Atom *out = load(a, t, path, NULL, 0, mode);
    if (!out && mode == LOAD_ENV) out = seal_handle(a, &g_theory_kind, t, theory_ref, free_theory);
    theory_unref(t);
    return out ? out : mk_verdict_err(a, LEAN_FAULT, path, "failed to seal Lean environment");
}

static Atom *extend_theory(Arena *a, Atom **args, uint32_t nargs, const char *op) {
    bool add = !strcmp(op, "add"), memory = !strcmp(op, "check-ndjson");
    if (nargs != 2) return mk_verdict_err(a, LEAN_FAULT, op, "argument count");
    LeanTheory *t = unseal_handle(args[0], &g_theory_kind);
    if (!t) return mk_verdict_err(a, LEAN_REFUSE, op, "expected a live sealed Lean theory handle");
    const char *path = memory ? "<ndjson>" : text_arg(args[1]);
    if (!path || (memory && (!args[1] || args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_STRING)))
        return mk_verdict_err(a, LEAN_FAULT, op, "expected a string");
    pthread_mutex_lock(&t->gate);
    Atom *out = load(a, t, path, memory ? args[1]->ground.sval : NULL,
                     memory ? atom_string_len(args[1]) : 0, add ? LOAD_ADD : LOAD_CHECK);
    pthread_mutex_unlock(&t->gate);
    return out;
}

static Atom *op_theorem(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_FAULT, "lean:theorem", "expected theory and declaration name");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *name = text_arg(args[1]);
    if (!t) return mk_verdict_err(a, LEAN_REFUSE, "lean:theorem", "expected a live sealed Lean theory handle");
    if (!name || !*name) return mk_verdict_err(a, LEAN_FAULT, "lean:theorem", "name must be non-empty string");
    LeanTheorem *d = (LeanTheorem *)calloc(1, sizeof *d);
    if (!d) return mk_verdict_err(a, LEAN_FAULT, name, "out of memory");
    pthread_mutex_lock(&t->gate);
    bool ok = lean_history_lookup(t->history, name, &d->declaration);
    pthread_mutex_unlock(&t->gate);
    if (!ok) {
        free(d);
        return mk_verdict_err(a, LEAN_REFUSE, name, "declaration not found in theory");
    }
    atomic_init(&d->refs, 1u);
    d->owner = t;
    theory_ref(t);
    atomic_fetch_add(&g_live_theorems, 1u);
    Atom *sealed = seal_handle(a, &g_theorem_kind, d, theorem_ref, free_theorem);
    free_theorem(d);
    if (!sealed) return mk_verdict_err(a, LEAN_FAULT, name, "failed to seal theorem handle");
    return sealed;
}

static Atom *op_name(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_FAULT, "lean:name", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_REFUSE, "lean:name", "expected a live sealed Lean theorem handle");
    return atom_string(a, d->declaration.name);
}

static Atom *op_kind(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_FAULT, "lean:kind", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_REFUSE, "lean:kind", "expected a live sealed Lean theorem handle");
    return atom_symbol(a, d->declaration.kind);
}

static Atom *op_hashes(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_FAULT, "lean:hashes", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_REFUSE, "lean:hashes", "expected a live sealed Lean theorem handle");
    return mk_expr3(a, "Hashes", mk_statement(a, &d->declaration), mk_proof(a, &d->declaration));
}

static Atom *op_axioms(Arena *a, Atom **args, uint32_t nargs) {
    char **axs = NULL;
    size_t naxs = 0;
    if (nargs == 1) {
        LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
        if (!d) return mk_verdict_err(a, LEAN_REFUSE, "lean:axioms", "expected a live sealed Lean theorem handle");
        pthread_mutex_lock(&d->owner->gate);
        bool ok = lean_history_axioms(d->owner->history, d->declaration.name, &axs, &naxs);
        pthread_mutex_unlock(&d->owner->gate);
        if (!ok) return mk_verdict_err(a, LEAN_FAULT, d->declaration.name, "cannot read axioms");
    } else if (nargs == 2) {
        LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
        const char *name = text_arg(args[1]);
        if (!t) return mk_verdict_err(a, LEAN_REFUSE, "lean:axioms", "expected a live sealed Lean theory handle");
        if (!name || !*name) return mk_verdict_err(a, LEAN_FAULT, "lean:axioms", "declaration name must be non-empty");
        pthread_mutex_lock(&t->gate);
        bool exists = lean_history_lookup(t->history, name, NULL);
        bool ok = exists && lean_history_axioms(t->history, name, &axs, &naxs);
        pthread_mutex_unlock(&t->gate);
        if (!exists) return mk_verdict_err(a, LEAN_REFUSE, name, "declaration not found in theory");
        if (!ok) return mk_verdict_err(a, LEAN_FAULT, name, "cannot read axioms");
    } else {
        return mk_verdict_err(a, LEAN_FAULT, "lean:axioms", "expected (thm) or (theory name)");
    }
    Atom *out = mk_string_list(a, axs, naxs);
    lean_names_free(axs, naxs);
    return out;
}

static Atom *op_same_declaration(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_FAULT, "lean:same-declaration", "expected 2 arguments");
    LeanTheorem *x = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    LeanTheorem *y = (LeanTheorem *)unseal_handle(args[1], &g_theorem_kind);
    if (!x || !y) return mk_verdict_err(a, LEAN_REFUSE, "lean:same-declaration", "expected sealed Lean theorem handles");
    if (x->owner != y->owner)
        return mk_verdict_err(a, LEAN_REFUSE, "lean:same-declaration", "handles belong to different Lean theories");
    return atom_bool(a, strcmp(x->declaration.name, y->declaration.name) == 0);
}

static Atom *op_explain(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_FAULT, "lean:explain", "expected theory and root");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *root = text_arg(args[1]);
    if (!t) return mk_verdict_err(a, LEAN_REFUSE, "lean:explain", "expected a live sealed Lean theory handle");
    LeanVerdict status;
    pthread_mutex_lock(&t->gate);
    char *json = lean_history_explain(t->history, root, false, &status);
    pthread_mutex_unlock(&t->gate);
    Atom *out = atom_string(a, json ? json : "{}");
    free(json);
    return out;
}

static Atom *op_stats(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_FAULT, "lean:stats", "expected theory handle");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    if (!t) return mk_verdict_err(a, LEAN_REFUSE, "lean:stats", "expected a live sealed Lean theory handle");
    pthread_mutex_lock(&t->gate);
    LeanHistoryInfo info = lean_history_info(t->history);
    pthread_mutex_unlock(&t->gate);
    return mk_expr3(a, "LeanStats",
                    mk_expr2(a, "Declarations", atom_int(a, (int64_t)info.size)),
                    mk_expr2(a, "Steps", atom_int(a, (int64_t)info.work)));
}

static Atom *op_budget(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_FAULT, "lean:budget", "expected theory handle and step count");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    uint64_t steps = 0;
    if (!t) return mk_verdict_err(a, LEAN_REFUSE, "lean:budget", "expected a live sealed Lean theory handle");
    if (!uint_arg(args[1], &steps) || steps == 0)
        return mk_verdict_err(a, LEAN_FAULT, "lean:budget", "budget must be a positive integer");
    pthread_mutex_lock(&t->gate);
    lean_history_budget(t->history, steps);
    pthread_mutex_unlock(&t->gate);
    return atom_bool(a, true);
}

/* A proof of the supplied MM0 text and successful checking of a Lean
 * export are independent observations. Here the public claims come
 * from the export, not from an accompanying specification. The fresh
 * history, including any prefix admitted before refusal, stays local. */
static Atom *check_receipt(Arena *a, Atom **args, uint32_t nargs) {
    const char *op = "lean:check-receipt";
    const char *path = nargs == 3 ? text_arg(args[0]) : NULL;
    const char *proof = nargs == 3 ? text_arg(args[1]) : NULL;
    const char *policy = nargs == 3 ? text_arg(args[2]) : NULL;
    if (!path || !*path || !proof || !*proof || !policy ||
        !strcmp(path, "-") || !strcmp(proof, "-"))
        return mk_verdict_err(a, LEAN_FAULT, op, "expected export, receipt and profile");
    CettaLeanCliOpts opts = {.max_steps=CETTA_LEAN_DECLARATION_WORK, .per_declaration=true,
                              .check_mmb=proof};
    if (!profile(policy, &opts.profile))
        return mk_verdict_err(a, LEAN_DECLINE, op, "unknown Lean profile");
    const char *reason = NULL;
    LeanHistory *h = lean_history_new(&opts, &reason);
    if (!h) return mk_verdict_err(a, LEAN_FAULT, op, reason);
    FILE *f = fopen(path, "rb");
    if (!f) {
        lean_history_free(h);
        return mk_verdict_err(a, LEAN_FAULT, op, "cannot open export");
    }
    LeanVerdict status = lean_history_read(h, f, &opts);
    int failed = fclose(f);
    LeanHistoryInfo info = lean_history_info(h);
    Atom *out;
    if (failed) out = mk_verdict_err(a, LEAN_FAULT, op, "cannot close export");
    else if (status != LEAN_ACCEPT) out = mk_verdict_err(a, status, op, info.reason);
    else {
        LeanObservation result = {.added=info.added};
        if (lean_history_lookup(h, NULL, &result.root) &&
            lean_history_axioms(h, NULL, &result.axioms, &result.naxioms)) {
            const LeanReceiptBasis *base = lean_receipt_basis();
            Atom *items[] = {
                atom_symbol(a, "Replayed"), atom_string(a, policy),
                mk_expr3(a, "Basis", atom_string(a, base->specification), atom_string(a, base->binary)),
                mk_checked_atom(a, &result)
            };
            out = atom_expr(a, items, 4);
        } else out = mk_verdict_err(a, LEAN_FAULT, op, "reading declaration");
        lean_observation_free(&result);
    }
    lean_history_free(h);
    return out;
}

static Atom *op_live(Arena *a) {
    size_t nt = atomic_load(&g_live_theories);
    size_t nd = atomic_load(&g_live_theorems);
    return mk_expr3(a, "LeanLive",
                    mk_expr2(a, "Theories", atom_int(a, (int64_t)nt)),
                    mk_expr2(a, "Theorems", atom_int(a, (int64_t)nd)));
}

Atom *cetta_lean_dispatch(struct CettaLibraryContext *ctx, Space *space,
                          Arena *arena, Atom *head, Atom **args,
                          uint32_t nargs) {
    (void)ctx; (void)space;
    if (!head || head->kind != ATOM_SYMBOL) return NULL;
    const char *name = atom_name_cstr(head);
    static const char prefix[] = "__cetta_lib_lean_";
    if (strncmp(name, prefix, sizeof(prefix) - 1u) != 0) return NULL;
    const char *op = name + (sizeof(prefix) - 1u);

    if (!strcmp(op, "check-receipt")) return check_receipt(arena, args, nargs);
    bool writing = !strcmp(op, "write-derivations") && nargs == 7;
    if (writing || (!strcmp(op, "check-authored") && nargs == 6)) {
        const char *path = text_arg(args[0]), *kernel = text_arg(args[1]);
        const char *logic = text_arg(args[2]), *policy = text_arg(args[3]);
        const char *output = writing ? text_arg(args[6]) : NULL;
        uint64_t fuel, budget;
        CettaLeanProfile admission;
        if (!path || !kernel || !logic || !policy || (writing && (!output || !*logic)) ||
            !profile(policy,&admission) ||
            !uint_arg(args[4],&fuel) || !uint_arg(args[5],&budget))
            return mk_verdict_err(arena, LEAN_FAULT, op,
                                  "expected input, kernel, logic, policy, fuel, work and optional output");
        return cetta_lean_authored(arena,path,kernel,logic,admission,fuel,budget,output);
    }
    if (strcmp(op, "theory") == 0)           return op_theory(arena, args, nargs);
    if (strcmp(op, "environment") == 0)      return open_file(arena, args, nargs, LOAD_ENV);
    if (strcmp(op, "check-file") == 0)       return open_file(arena, args, nargs, LOAD_CHECK);
    if (!strcmp(op, "load-file") || !strcmp(op, "add") || !strcmp(op, "check-ndjson"))
        return extend_theory(arena, args, nargs, op);
    if (strcmp(op, "theorem") == 0)          return op_theorem(arena, args, nargs);
    if (strcmp(op, "name") == 0)             return op_name(arena, args, nargs);
    if (strcmp(op, "kind") == 0)             return op_kind(arena, args, nargs);
    if (strcmp(op, "hashes") == 0)           return op_hashes(arena, args, nargs);
    if (strcmp(op, "axioms") == 0)           return op_axioms(arena, args, nargs);
    if (strcmp(op, "same-declaration") == 0) return op_same_declaration(arena, args, nargs);
    if (strcmp(op, "explain") == 0)          return op_explain(arena, args, nargs);
    if (strcmp(op, "stats") == 0)            return op_stats(arena, args, nargs);
    if (strcmp(op, "budget") == 0)           return op_budget(arena, args, nargs);
    if (strcmp(op, "live") == 0)             return op_live(arena);
    return NULL;
}
