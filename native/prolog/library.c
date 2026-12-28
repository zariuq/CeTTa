#include "library.h"
#include "atoms.h"
#include "continuation.h"
#include "internal.h"
#include "src/library.h"
#include "eval.h"
#include "native_handle.h"

static const char database_kind[] = "prolog-database";
static const char clause_kind[] = "prolog-clause";

typedef struct {
    Pl *p;
    CettaOwnedContinuation pending;
} Database;

static void release_session(void *raw) {
    Database *db = raw;
    cetta_prolog_free(db->p);
    cetta_owned_continuation_destroy(&db->pending);
    free(db);
}
static Atom *fault(Arena *a, Name reason) {
    return atom_expr2(a, atom_symbol(a, "prolog:error"), atom_symbol(a, reason));
}
static Atom *data(Atom *value) {
    if (value->kind == ATOM_EXPR && value->expr.len == 2 &&
        atom_is_symbol_id(value->expr.elems[0], g_builtin_syms.quote))
        return value->expr.elems[1];
    return value;
}
static Atom *publish(CettaLibraryContext *ctx, Arena *a, Name kind, void *owner,
                     CettaNativeHandleFreeFn release, uint64_t *id) {
    if (!cetta_native_handle_alloc(ctx, kind, owner, release, id)) {
        release(owner);
        return NULL;
    }
    Atom *handle = cetta_native_handle_owned_atom(ctx, a, kind, *id);
    if (!handle)
        cetta_native_handle_close(ctx, kind, *id);
    return handle;
}
static Atom *open_session(CettaLibraryContext *ctx, Arena *a) {
    CettaTermDomain *domain = cetta_library_context_term_domain(ctx);
    Database *db = calloc(1, sizeof(*db));
    if (!db)
        return fault(a, "capacity");
    db->p = cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, CETTA_PROFILE_PROLOG_ISO);
    if (!db->p) {
        free(db);
        return fault(a, "capacity");
    }
    uint64_t id;
    Atom *handle = publish(ctx, a, database_kind, db, release_session, &id);
    return handle ? handle : fault(a, "capacity");
}
static Atom *add(CettaLibraryContext *ctx, Arena *a, Pl *p, Atom *term, bool front) {
    /* Reserve the capability before publishing the occurrence. */
    PlClauseRef *ref = malloc(sizeof(*ref));
    if (!ref)
        return fault(a, "capacity");
    uint64_t id;
    Atom *handle = publish(ctx, a, clause_kind, ref, free, &id);
    if (!handle)
        return fault(a, "capacity");
    if (cetta_prolog_assert_atom(p, data(term), front, ref))
        return handle;
    cetta_native_handle_close(ctx, clause_kind, id);
    return fault(a, "clause");
}
static Atom *end_query(Pl *p, Arena *a, PlStatus status) {
    Atom *result;
    if (status == PL_EXCEPTION) {
        Atom *error = cetta_prolog_exception_atom(p, a);
        result =
            error ? atom_expr2(a, atom_symbol(a, "prolog:raised"), error) : fault(a, "capacity");
    } else if (status == PL_HALT) {
        result = atom_expr2(a, atom_symbol(a, "prolog:halt"), atom_int(a, p->exit_code));
    } else {
        result = atom_symbol(a, "prolog:done");
    }
    cetta_prolog_close(p);
    return result;
}
/* Moving a continuation is optional for this single inline consumer.
 * On allocation refusal the unconsumed search stays in the session.
 * The next advance still resumes the same operation. */
static void suspend(Database *db) {
    (void)cetta_continuation_capture(cetta_prolog_machine(db->p), &db->pending);
}
static Atom *next(Database *db, Arena *a, Atom *fuel) {
    Pl *p = db->p;
    if (fuel->kind != ATOM_GROUNDED || fuel->ground.gkind != GV_INT || fuel->ground.ival < 0)
        return fault(a, "fuel");
    if (db->pending.payload && cetta_continuation_restore(cetta_prolog_machine(p), &db->pending) !=
                                   CETTA_CONTINUATION_READY)
        return fault(a, "cursor");
    PlStatus status = cetta_prolog_next(p, fuel->ground.ival);
    if (status == PL_PENDING) {
        suspend(db);
        return atom_symbol(a, "prolog:pending");
    }
    if (status != PL_ANSWER)
        return end_query(p, a, status);
    Atom *value;
    PlProjectionStatus projection = cetta_prolog_answer_plain(p, a, &value);
    suspend(db);
    if (projection == PL_PROJECTION_OPEN)
        return fault(a, "open_answer");
    return value ? atom_expr2(a, atom_symbol(a, "prolog:answer"), value) : fault(a, "capacity");
}
static Atom *collect(Pl *p, Arena *a) {
    size_t n = 0, cap = 0;
    Atom **values = NULL;
    PlStatus status;
    Atom *result = NULL;
    while ((status = cetta_prolog_next(p, -1)) == PL_ANSWER) {
        if (n == cap) {
            if (cap > SIZE_MAX / 2 / sizeof(*values))
                break;
            size_t new_cap = cap ? 2 * cap : 8;
            Atom **fresh = realloc(values, new_cap * sizeof(*values));
            if (!fresh)
                break;
            values = fresh;
            cap = new_cap;
        }
        Atom *value;
        if (cetta_prolog_answer_plain(p, a, &value) == PL_PROJECTION_OPEN) {
            result = fault(a, "open_answer");
            break;
        }
        if (!value)
            break;
        values[n++] = value;
    }
    if (status == PL_DONE)
        result = atom_expr(a, values, n);
    else if (status == PL_EXCEPTION || status == PL_HALT)
        result = end_query(p, a, status);
    free(values);
    if (p->active)
        cetta_prolog_close(p);
    return result ? result : fault(a, "capacity");
}

Atom *cetta_prolog_library_call(CettaLibraryContext *ctx, Arena *a, Atom *head, Atom **args,
                                uint32_t n) {
    if (head->sym_id != g_builtin_syms.lib_prolog_query || n != 1)
        return NULL;
    Atom *request = args[0];
    if (request->kind != ATOM_EXPR || !request->expr.len || request->expr.len > 4)
        return fault(a, "arity");
    Atom *op = request->expr.elems[0];
    args = request->expr.elems + 1;
    n = request->expr.len - 1;
    if (atom_is_symbol(op, "open"))
        return !n ? open_session(ctx, a) : fault(a, "arity");
    bool start = atom_is_symbol(op, "begin") || atom_is_symbol(op, "query");
    bool write = atom_is_symbol(op, "asserta") || atom_is_symbol(op, "assertz");
    bool pair = atom_is_symbol(op, "erase") || atom_is_symbol(op, "next");
    bool single = atom_is_symbol(op, "clauses") || atom_is_symbol(op, "close") ||
                  atom_is_symbol(op, "cancel");
    if (!start && !write && !pair && !single)
        return fault(a, "operation");
    if (n != (start ? 3u : single ? 1u : 2u))
        return fault(a, "arity");
    Atom *handle = args[0];
    Database *db = cetta_native_handle_get_owned(ctx, handle, database_kind);
    Pl *p = db ? db->p : NULL;
    if (!p || cetta_prolog_term_domain(p) != cetta_library_context_term_domain(ctx))
        return fault(a, "database");
    if (start) {
        if (p->active)
            return fault(a, "busy");
        if (!cetta_prolog_query_atoms(p, data(args[1]), data(args[2])))
            return fault(a, "goal");
        if (atom_is_symbol(op, "begin")) {
            suspend(db);
            return atom_true(a);
        }
        return collect(p, a);
    }
    if (write)
        return add(ctx, a, p, args[1], atom_is_symbol(op, "asserta"));
    if (atom_is_symbol(op, "erase")) {
        PlClauseRef *ref = cetta_native_handle_get_owned(ctx, args[1], clause_kind);
        return ref && cetta_prolog_erase(p, *ref) ? atom_true(a) : atom_false(a);
    }
    if (atom_is_symbol(op, "next"))
        return next(db, a, args[1]);
    if (atom_is_symbol(op, "cancel")) {
        cetta_owned_continuation_destroy(&db->pending);
        if (p->active)
            cetta_prolog_close(p);
        return atom_true(a);
    }
    if (atom_is_symbol(op, "clauses")) {
        Atom *value = eval_new_managed_space(NULL, a);
        return value && pl_public_rows(p, value->ground.ptr) ? value : fault(a, "capacity");
    }
    uint64_t token;
    return cetta_native_handle_arg(handle, database_kind, &token) &&
                   cetta_native_handle_close(ctx, database_kind, token)
               ? atom_true(a)
               : atom_false(a);
}
