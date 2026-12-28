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
static Atom *open_session(CettaLibraryContext *ctx, Arena *a, Atom *mode) {
    CettaProfileId profile = CETTA_PROFILE_PROLOG_ISO;
    if (mode && atom_is_symbol(mode, "swi"))
        profile = CETTA_PROFILE_PROLOG_SWI;
    else if (mode && atom_is_symbol(mode, "iso-strict"))
        profile = CETTA_PROFILE_PROLOG_ISO_STRICT;
    else if (mode && !atom_is_symbol(mode, "iso"))
        return fault(a, "profile");
    CettaTermDomain *domain = cetta_library_context_term_domain(ctx);
    Database *db = calloc(1, sizeof(*db));
    if (!db)
        return fault(a, "capacity");
    db->p = cetta_prolog_new_in_domain(domain, stdin, stdout, stderr, profile);
    if (!db->p || (profile == CETTA_PROFILE_PROLOG_SWI && pl_swi_libraries(db->p, ctx->root_dir))) {
        release_session(db);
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

static Atom *reply(Arena *a, Atom *value, Atom *goals, Atom *condition) {
    if (!value)
        return NULL;
    if (!goals && !condition) {
        Atom *head = atom_symbol(a, "prolog:answer");
        return head ? atom_expr2(a, head, value) : NULL;
    }
    Atom *fields[] = {atom_symbol(a, "prolog:conditional"), value,
                      goals ? goals : atom_expr(a, NULL, 0),
                      condition ? condition : atom_symbol(a, "true")};
    return fields[0] && fields[2] && fields[3] ? atom_expr(a, fields, 4) : NULL;
}

bool pl_add_projection(Arena *a, PlAnswerBatch *batch, Atom *value, Atom *goals, Atom *condition) {
    if (!value)
        return false;
    ResultSet *rows = &batch->rows;
    if (!batch->open && (goals || condition)) {
        /* Convert the earlier prefix once. A user's own compound named
         * prolog:conditional remains data inside its prolog:answer tag. */
        if (!batch->tagged) {
            for (CettaCount i = 0; i < rows->len; ++i) {
                rows->items[i] = reply(a, rows->items[i], NULL, NULL);
                if (!rows->items[i])
                    return false;
            }
        }
        batch->open = true;
    }
    Atom *item = batch->open || batch->tagged ? reply(a, value, goals, condition) : value;
    if (!item)
        return false;
    CettaCount before = rows->len;
    result_set_add(rows, item);
    return rows->len == before + 1;
}

Atom *pl_projection_list(Arena *a, const PlAnswerBatch *batch) {
    const ResultSet *rows = &batch->rows;
    if ((CettaExprLen)rows->len != rows->len)
        return NULL;
    Atom *list = atom_expr(a, rows->items, (CettaExprLen)rows->len);
    if (!list || !batch->open || batch->tagged)
        return list;
    Atom *head = atom_symbol(a, "prolog:conditional-answers");
    return head ? atom_expr2(a, head, list) : NULL;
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
    PlAnswerParts parts;
    PlProjectionStatus projection = cetta_prolog_answer_parts(p, a, &parts);
    Atom *result = projection == PL_PROJECTION_FAILED
        ? NULL : reply(a, parts.value, parts.goals, parts.condition);
    suspend(db);
    return result ? result : fault(a, "capacity");
}
static Atom *collect(Pl *p, Arena *a, bool tagged) {
    PlAnswerBatch batch = {.tagged = tagged};
    result_set_init(&batch.rows);
    PlStatus status;
    Atom *result = NULL;
    while ((status = cetta_prolog_next(p, -1)) == PL_ANSWER) {
        PlAnswerParts parts;
        if (cetta_prolog_answer_parts(p, a, &parts) == PL_PROJECTION_FAILED ||
            !pl_add_projection(a, &batch, parts.value, parts.goals, parts.condition))
            break;
    }
    if (status == PL_DONE)
        result = pl_projection_list(a, &batch);
    else if (status == PL_EXCEPTION || status == PL_HALT)
        result = end_query(p, a, status);
    result_set_free(&batch.rows);
    if (p->active)
        cetta_prolog_close(p);
    return result ? result : fault(a, "capacity");
}

Atom *cetta_prolog_library_call(CettaLibraryContext *ctx, Arena *a, Atom *head, Atom **args,
                                uint32_t n) {
    if (atom_symbol_current_id(head) != g_builtin_syms.lib_prolog_query || n != 1)
        return NULL;
    Atom *request = args[0];
    if (request->kind != ATOM_EXPR || !request->expr.len || request->expr.len > 4)
        return fault(a, "arity");
    Atom *op = request->expr.elems[0];
    args = request->expr.elems + 1;
    n = request->expr.len - 1;
    if (atom_is_symbol(op, "open"))
        return n <= 1 ? open_session(ctx, a, n ? args[0] : NULL) : fault(a, "arity");
    bool tagged = atom_is_symbol(op, "answers");
    bool start = tagged || atom_is_symbol(op, "begin") || atom_is_symbol(op, "query");
    bool write = atom_is_symbol(op, "asserta") || atom_is_symbol(op, "assertz");
    bool pair = atom_is_symbol(op, "erase") || atom_is_symbol(op, "next");
    bool single = atom_is_symbol(op, "clauses") || atom_is_symbol(op, "close") ||
                  atom_is_symbol(op, "cancel");
    if (!start && !write && !pair && !single)
        return fault(a, "operation");
    if (n != (start ? 3u : single ? 1u : 2u))
        return fault(a, "arity");
    Atom *handle = args[0];
    Database *db = cetta_native_handle_get_owned(ctx, database_kind, handle);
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
        return collect(p, a, tagged);
    }
    if (write)
        return add(ctx, a, p, args[1], atom_is_symbol(op, "asserta"));
    if (atom_is_symbol(op, "erase")) {
        PlClauseRef *ref = cetta_native_handle_get_owned(ctx, clause_kind, args[1]);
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
