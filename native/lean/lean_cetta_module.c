/* lib_lean uses the same declaration session as cetta --lang lean.
 *
 * Theories and admitted declarations are opaque native handles under the
 * "lean" brand. The session authenticates the handle when it is opened.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include "lean_cetta_module.h"
#if CETTA_BUILD_WITH_JSON_GSLT
#include "lean_authored.h"
#endif
#include "lean_tcalc_session.h"
#include "seal.h"
#include "eval.h"

#include <inttypes.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    lean_tcalc_session *session;
    atomic_size_t       refs;
    pthread_mutex_t     gate;
} LeanTheory;

typedef struct {
    atomic_size_t refs;
    LeanTheory   *owner;
    char         *name;
    char          kind[16];
    uint64_t      type_hash;
    uint64_t      val_hash;
    bool          has_val;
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
    lean_tcalc_session_free(t->session);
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
    free(d->name);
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

static Atom *mk_verdict_err(Arena *a, lean_tcalc_verdict v, const char *subject, const char *why) {
    const char *tag = (v == LEAN_TCALC_REJECTED) ? "Refused"
                    : (v == LEAN_TCALC_DECLINED) ? "Declined" : "Fault";
    return mk_expr3(a, tag,
                    atom_string(a, subject ? subject : ""),
                    atom_string(a, why ? why : "failed"));
}

static Atom *mk_string_list(Arena *a, char *const *items, size_t n) {
    if (n == 0) return atom_expr(a, NULL, 0);
    Atom **arr = (Atom **)arena_alloc(a, sizeof(Atom *) * n);
    for (size_t i = 0; i < n; i++) arr[i] = atom_string(a, items[i]);
    return atom_expr(a, arr, (CettaExprLen)n);
}

static Atom *mk_checked_atom(Arena *a, const lean_tcalc_batch_result *res,
                             lean_tcalc_backend backend) {
    char h_stmt[32], h_pf[32];
    Atom *stmt_atom = atom_symbol(a, "None");
    Atom *pf_atom   = atom_symbol(a, "None");
    if (res->has_type_hash) {
        snprintf(h_stmt, sizeof h_stmt, "%016" PRIx64, res->type_hash);
        stmt_atom = atom_string(a, h_stmt);
    }
    if (res->has_proof_hash) {
        snprintf(h_pf, sizeof h_pf, "%016" PRIx64, res->proof_hash);
        pf_atom = atom_string(a, h_pf);
    }
    Atom *items[7] = {
        atom_symbol(a, "Checked"),
        mk_expr2(a, "Root", atom_string(a, res->root_name ? res->root_name : "")),
        mk_expr2(a, "Statement", stmt_atom),
        mk_expr2(a, "Proof", pf_atom),
        mk_expr2(a, "Declarations", atom_int(a, (int64_t)res->decl_count)),
        mk_expr2(a, "Axioms", mk_string_list(a, res->axioms, res->naxioms)),
        mk_expr2(a, "Backend", atom_string(a, lean_tcalc_backend_name(backend)))
    };
    return atom_expr(a, items, 7);
}

static LeanTheory *make_theory_obj(const char *profile_spec, char *err_buf, size_t err_cap) {
    lean_tcalc_backend b;
    lean_tcalc_profile p;
    bool u = false, pa = false;
    if (!lean_tcalc_parse_profile_spec(profile_spec, &b, &p, &u, &pa)) {
        snprintf(err_buf, err_cap, "unknown Lean profile/backend '%s'", profile_spec ? profile_spec : "");
        return NULL;
    }
    lean_tcalc_session *s = lean_tcalc_session_new(
        NULL, b, p, u, pa, 50000000u, err_buf, err_cap);
    if (!s) return NULL;
    LeanTheory *t = (LeanTheory *)calloc(1, sizeof *t);
    if (!t) {
        lean_tcalc_session_free(s);
        snprintf(err_buf, err_cap, "out of memory allocating Lean theory");
        return NULL;
    }
    t->session = s;
    atomic_init(&t->refs, 1u);
    pthread_mutexattr_t attr;
    pthread_mutexattr_init(&attr);
    pthread_mutexattr_settype(&attr, PTHREAD_MUTEX_RECURSIVE);
    pthread_mutex_init(&t->gate, &attr);
    pthread_mutexattr_destroy(&attr);
    atomic_fetch_add(&g_live_theories, 1u);
    return t;
}

static Atom *op_theory(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:theory", "expected 1 argument");
    const char *spec = text_arg(args[0]);
    if (!spec) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:theory", "profile must be string or symbol");
    char err[512] = {0};
    LeanTheory *t = make_theory_obj(spec, err, sizeof err);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_FAULT, spec, err);
    Atom *sealed = seal_handle(a, &g_theory_kind, t, theory_ref, free_theory);
    theory_unref(t);
    if (!sealed) return mk_verdict_err(a, LEAN_TCALC_FAULT, spec, "failed to seal Lean theory");
    return sealed;
}

static Atom *op_environment(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:environment", "expected path and backend");
    const char *path = text_arg(args[0]);
    const char *spec = text_arg(args[1]);
    if (!path || !spec) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:environment", "arguments must be string or symbol");
    char err[512] = {0};
    LeanTheory *t = make_theory_obj(spec, err, sizeof err);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_FAULT, path, err);
    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_file(t->session, path, &res);
    if (v != LEAN_TCALC_ACCEPTED) {
        Atom *out = mk_verdict_err(a, v, res.nper_decl ? res.per_decl[res.nper_decl - 1u].name : path, res.reason);
        lean_tcalc_batch_result_free(&res);
        theory_unref(t);
        return out;
    }
    lean_tcalc_batch_result_free(&res);
    Atom *sealed = seal_handle(a, &g_theory_kind, t, theory_ref, free_theory);
    theory_unref(t);
    if (!sealed) return mk_verdict_err(a, LEAN_TCALC_FAULT, path, "failed to seal Lean environment");
    return sealed;
}

static Atom *op_check_file(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:check-file", "expected path and backend");
    const char *path = text_arg(args[0]);
    const char *spec = text_arg(args[1]);
    if (!path || !spec) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:check-file", "arguments must be string or symbol");
    char err[512] = {0};
    LeanTheory *t = make_theory_obj(spec, err, sizeof err);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_FAULT, path, err);
    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_file(t->session, path, &res);
    Atom *out = NULL;
    if (v == LEAN_TCALC_ACCEPTED) {
        out = mk_checked_atom(a, &res, lean_tcalc_session_backend(t->session));
    } else {
        const char *subj = (res.nper_decl > 0 && res.per_decl[res.nper_decl - 1u].name)
                         ? res.per_decl[res.nper_decl - 1u].name : path;
        out = mk_verdict_err(a, v, subj, res.reason);
    }
    lean_tcalc_batch_result_free(&res);
    theory_unref(t);
    return out;
}

static Atom *op_load_file(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:load-file", "expected theory and path");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *path = text_arg(args[1]);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:load-file", "expected a live sealed Lean theory handle");
    if (!path) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:load-file", "path must be string");
    pthread_mutex_lock(&t->gate);
    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_file(t->session, path, &res);
    lean_tcalc_backend b = lean_tcalc_session_backend(t->session);
    pthread_mutex_unlock(&t->gate);
    Atom *out = (v == LEAN_TCALC_ACCEPTED)
              ? mk_checked_atom(a, &res, b)
              : mk_verdict_err(a, v, (res.nper_decl > 0 ? res.per_decl[res.nper_decl - 1u].name : path), res.reason);
    lean_tcalc_batch_result_free(&res);
    return out;
}

static Atom *op_add(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 3) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:add", "expected handle, path, and backend");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *path = text_arg(args[1]);
    const char *spec = text_arg(args[2]);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:add", "expected a live sealed Lean theory handle");
    if (!path) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:add", "path must be string");
    pthread_mutex_lock(&t->gate);
    lean_tcalc_backend cur_b = lean_tcalc_session_backend(t->session);
    if (spec && *spec && strcmp(spec, "inherit") != 0) {
        lean_tcalc_backend want_b;
        if (!lean_tcalc_parse_profile_spec(spec, &want_b, NULL, NULL, NULL)) {
            pthread_mutex_unlock(&t->gate);
            return mk_verdict_err(a, LEAN_TCALC_FAULT, spec, "unknown Lean backend");
        }
        if (want_b != cur_b && !(want_b == LEAN_TCALC_BACKEND_FAST && cur_b == LEAN_TCALC_BACKEND_COMPILED)) {
            pthread_mutex_unlock(&t->gate);
            return mk_verdict_err(a, LEAN_TCALC_REJECTED, path,
                                  "requested backend differs from environment handle backend");
        }
    }
    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_file(t->session, path, &res);
    pthread_mutex_unlock(&t->gate);

    Atom **vlist = res.nper_decl ? (Atom **)arena_alloc(a, sizeof(Atom *) * res.nper_decl) : NULL;
    for (size_t i = 0; i < res.nper_decl; i++) {
        const lean_tcalc_decl_verdict *dv = &res.per_decl[i];
        if (dv->verdict == LEAN_TCALC_ACCEPTED)
            vlist[i] = mk_expr2(a, "Accepted", atom_string(a, dv->name ? dv->name : ""));
        else
            vlist[i] = mk_verdict_err(a, dv->verdict, dv->name, dv->reason);
    }
    Atom *verdicts_expr = atom_expr(a, vlist, (CettaExprLen)res.nper_decl);

    Atom *out = NULL;
    if (v == LEAN_TCALC_ACCEPTED) {
        Atom *items[4] = {
            atom_symbol(a, "Added"),
            mk_expr2(a, "Declarations", atom_int(a, (int64_t)res.decl_count)),
            mk_expr2(a, "Backend", atom_string(a, lean_tcalc_backend_name(cur_b))),
            mk_expr2(a, "Verdicts", verdicts_expr)
        };
        out = atom_expr(a, items, 4);
    } else {
        const char *subj = (res.nper_decl > 0 && res.per_decl[res.nper_decl - 1u].name)
                         ? res.per_decl[res.nper_decl - 1u].name : path;
        out = mk_verdict_err(a, v, subj, res.reason);
    }
    lean_tcalc_batch_result_free(&res);
    return out;
}

static Atom *op_check_ndjson(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:check-ndjson", "expected theory and ndjson string");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:check-ndjson", "expected a live sealed Lean theory handle");
    if (!args[1] || args[1]->kind != ATOM_GROUNDED || args[1]->ground.gkind != GV_STRING)
        return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:check-ndjson", "ndjson payload must be a string");
    const char *data = args[1]->ground.sval;
    size_t len = atom_string_len(args[1]);
    pthread_mutex_lock(&t->gate);
    lean_tcalc_batch_result res = {0};
    lean_tcalc_verdict v = lean_tcalc_session_load_buffer(t->session, data, len, &res);
    lean_tcalc_backend b = lean_tcalc_session_backend(t->session);
    pthread_mutex_unlock(&t->gate);
    Atom *out = (v == LEAN_TCALC_ACCEPTED)
              ? mk_checked_atom(a, &res, b)
              : mk_verdict_err(a, v, (res.nper_decl > 0 ? res.per_decl[res.nper_decl - 1u].name : "<ndjson>"), res.reason);
    lean_tcalc_batch_result_free(&res);
    return out;
}

static Atom *op_theorem(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:theorem", "expected theory and declaration name");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *name = text_arg(args[1]);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:theorem", "expected a live sealed Lean theory handle");
    if (!name || !*name) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:theorem", "name must be non-empty string");
    lean_tcalc_decl_rec rec = {0};
    pthread_mutex_lock(&t->gate);
    bool ok = lean_tcalc_session_lookup_decl(t->session, name, &rec);
    pthread_mutex_unlock(&t->gate);
    if (!ok) return mk_verdict_err(a, LEAN_TCALC_REJECTED, name, "declaration not found in theory");
    LeanTheorem *d = (LeanTheorem *)calloc(1, sizeof *d);
    if (!d) {
        lean_tcalc_decl_rec_free(&rec);
        return mk_verdict_err(a, LEAN_TCALC_FAULT, name, "out of memory");
    }
    atomic_init(&d->refs, 1u);
    d->owner = t;
    theory_ref(t);
    atomic_fetch_add(&g_live_theorems, 1u);
    d->name = rec.name; /* transfer ownership */
    snprintf(d->kind, sizeof d->kind, "%s", rec.kind);
    d->type_hash = rec.type_hash;
    d->val_hash  = rec.val_hash;
    d->has_val   = rec.has_val;
    Atom *sealed = seal_handle(a, &g_theorem_kind, d, theorem_ref, free_theorem);
    free_theorem(d);
    if (!sealed) return mk_verdict_err(a, LEAN_TCALC_FAULT, name, "failed to seal theorem handle");
    return sealed;
}

static Atom *op_name(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:name", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:name", "expected a live sealed Lean theorem handle");
    return atom_string(a, d->name ? d->name : "");
}

static Atom *op_kind(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:kind", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:kind", "expected a live sealed Lean theorem handle");
    return atom_symbol(a, d->kind[0] ? d->kind : "const");
}

static Atom *op_hashes(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:hashes", "expected 1 argument");
    LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    if (!d) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:hashes", "expected a live sealed Lean theorem handle");
    char hs[32], hp[32];
    snprintf(hs, sizeof hs, "%016" PRIx64, d->type_hash);
    Atom *pf = atom_symbol(a, "None");
    if (d->has_val) {
        snprintf(hp, sizeof hp, "%016" PRIx64, d->val_hash);
        pf = atom_string(a, hp);
    }
    return mk_expr3(a, "Hashes", mk_expr2(a, "Statement", atom_string(a, hs)), mk_expr2(a, "Proof", pf));
}

static Atom *op_axioms(Arena *a, Atom **args, uint32_t nargs) {
    char **axs = NULL;
    size_t naxs = 0;
    if (nargs == 1) {
        LeanTheorem *d = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
        if (!d) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:axioms", "expected a live sealed Lean theorem handle");
        pthread_mutex_lock(&d->owner->gate);
        bool ok = lean_tcalc_session_axioms(d->owner->session, d->name, &axs, &naxs, NULL, NULL);
        pthread_mutex_unlock(&d->owner->gate);
        if (!ok) return mk_verdict_err(a, LEAN_TCALC_FAULT, d->name, "cannot read axioms from an unfinished theory");
    } else if (nargs == 2) {
        LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
        const char *name = text_arg(args[1]);
        if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:axioms", "expected a live sealed Lean theory handle");
        if (!name || !*name) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:axioms", "declaration name must be non-empty");
        pthread_mutex_lock(&t->gate);
        bool exists = lean_tcalc_session_lookup_decl(t->session, name, NULL);
        if (!exists) {
            pthread_mutex_unlock(&t->gate);
            return mk_verdict_err(a, LEAN_TCALC_REJECTED, name, "declaration not found in theory");
        }
        lean_tcalc_session_axioms(t->session, name, &axs, &naxs, NULL, NULL);
        pthread_mutex_unlock(&t->gate);
    } else {
        return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:axioms", "expected (thm) or (theory name)");
    }
    Atom *out = mk_string_list(a, axs, naxs);
    for (size_t i = 0; i < naxs; i++) free(axs[i]);
    free(axs);
    return out;
}

static Atom *op_same_declaration(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:same-declaration", "expected 2 arguments");
    LeanTheorem *x = (LeanTheorem *)unseal_handle(args[0], &g_theorem_kind);
    LeanTheorem *y = (LeanTheorem *)unseal_handle(args[1], &g_theorem_kind);
    if (!x || !y) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:same-declaration", "expected sealed Lean theorem handles");
    if (x->owner != y->owner)
        return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:same-declaration", "handles belong to different Lean theories");
    bool same = (x->name && y->name && strcmp(x->name, y->name) == 0);
    return atom_bool(a, same);
}

static Atom *op_explain(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:explain", "expected theory and root");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    const char *root = text_arg(args[1]);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:explain", "expected a live sealed Lean theory handle");
    pthread_mutex_lock(&t->gate);
    lean_tcalc_verdict ev = LEAN_TCALC_ACCEPTED;
    char *json = lean_tcalc_session_explain_json(t->session, (root && *root) ? root : NULL, NULL, &ev);
    pthread_mutex_unlock(&t->gate);
    Atom *out = atom_string(a, json ? json : "{}");
    free(json);
    return out;
}

static Atom *op_backend(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:backend", "expected theory handle");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:backend", "expected a live sealed Lean theory handle");
    pthread_mutex_lock(&t->gate);
    const char *bname = lean_tcalc_backend_name(lean_tcalc_session_backend(t->session));
    pthread_mutex_unlock(&t->gate);
    return atom_string(a, bname);
}

static Atom *op_stats(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 1) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:stats", "expected theory handle");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:stats", "expected a live sealed Lean theory handle");
    pthread_mutex_lock(&t->gate);
    size_t nd = lean_tcalc_session_decl_count(t->session);
    size_t nr = lean_tcalc_session_rule_count(t->session);
    uint64_t st = lean_tcalc_session_total_steps(t->session);
    const char *bn = lean_tcalc_backend_name(lean_tcalc_session_backend(t->session));
    pthread_mutex_unlock(&t->gate);
    Atom *items[5] = {
        atom_symbol(a, "LeanStats"),
        mk_expr2(a, "Declarations", atom_int(a, (int64_t)nd)),
        mk_expr2(a, "Rules", atom_int(a, (int64_t)nr)),
        mk_expr2(a, "Steps", atom_int(a, (int64_t)st)),
        mk_expr2(a, "Backend", atom_string(a, bn))
    };
    return atom_expr(a, items, 5);
}

static Atom *op_budget(Arena *a, Atom **args, uint32_t nargs) {
    if (nargs != 2) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:budget", "expected theory handle and step count");
    LeanTheory *t = (LeanTheory *)unseal_handle(args[0], &g_theory_kind);
    uint64_t steps = 0;
    if (!t) return mk_verdict_err(a, LEAN_TCALC_REJECTED, "lean:budget", "expected a live sealed Lean theory handle");
    if (!uint_arg(args[1], &steps) || steps == 0)
        return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:budget", "budget must be a positive integer");
    pthread_mutex_lock(&t->gate);
    lean_tcalc_session_set_budget(t->session, (size_t)steps);
    pthread_mutex_unlock(&t->gate);
    return atom_bool(a, true);
}

static Atom *op_rules(Arena *a) {
    char err[256] = {0};
    LeanTheory *theory = make_theory_obj("native", err, sizeof err);
    if (!theory) return mk_verdict_err(a, LEAN_TCALC_FAULT, "lean:rules", err);
    size_t nrules = lean_tcalc_session_rule_count(theory->session);
    theory_unref(theory);
    return mk_expr3(a, "LeanRules",
                    mk_expr2(a, "Count", atom_int(a, (int64_t)nrules)),
                    mk_expr2(a, "RulesFile", atom_string(a, "lean_kernel.tcalc")));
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

#if CETTA_BUILD_WITH_JSON_GSLT
    bool writing = !strcmp(op, "write-derivations") && nargs == 7;
    if (writing || (!strcmp(op, "check-authored") && nargs == 6)) {
        const char *path = text_arg(args[0]), *kernel = text_arg(args[1]);
        const char *logic = text_arg(args[2]), *policy = text_arg(args[3]);
        const char *output = writing ? text_arg(args[6]) : NULL;
        uint64_t fuel, budget;
        if (!path || !kernel || !logic || !policy || (writing && (!output || !*logic)) ||
            (strcmp(policy,"sealed") && strcmp(policy,"open")) ||
            !uint_arg(args[4],&fuel) || !uint_arg(args[5],&budget))
            return mk_verdict_err(arena, LEAN_TCALC_FAULT, op,
                                  "expected input, kernel, logic, policy, fuel, work and optional output");
        return cetta_lean_authored(arena,path,kernel,logic,!strcmp(policy,"open"),fuel,budget,output);
    }
#endif
    if (strcmp(op, "theory") == 0)           return op_theory(arena, args, nargs);
    if (strcmp(op, "environment") == 0)      return op_environment(arena, args, nargs);
    if (strcmp(op, "check-file") == 0)       return op_check_file(arena, args, nargs);
    if (strcmp(op, "load-file") == 0)        return op_load_file(arena, args, nargs);
    if (strcmp(op, "add") == 0)              return op_add(arena, args, nargs);
    if (strcmp(op, "check-ndjson") == 0)     return op_check_ndjson(arena, args, nargs);
    if (strcmp(op, "theorem") == 0)          return op_theorem(arena, args, nargs);
    if (strcmp(op, "name") == 0)             return op_name(arena, args, nargs);
    if (strcmp(op, "kind") == 0)             return op_kind(arena, args, nargs);
    if (strcmp(op, "hashes") == 0)           return op_hashes(arena, args, nargs);
    if (strcmp(op, "axioms") == 0)           return op_axioms(arena, args, nargs);
    if (strcmp(op, "same-declaration") == 0) return op_same_declaration(arena, args, nargs);
    if (strcmp(op, "explain") == 0)          return op_explain(arena, args, nargs);
    if (strcmp(op, "backend") == 0)          return op_backend(arena, args, nargs);
    if (strcmp(op, "stats") == 0)            return op_stats(arena, args, nargs);
    if (strcmp(op, "budget") == 0)           return op_budget(arena, args, nargs);
    if (strcmp(op, "rules") == 0)            return op_rules(arena);
    if (strcmp(op, "live") == 0)             return op_live(arena);
    return NULL;
}
