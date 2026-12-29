#include "relay.h"
#include "library.h"
#include "nik_runtime.h"
#include "gslt_presentation_v1.h"
#include "parser.h"
#include "symbol.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

static bool notation(const Atom *term, void *unused) {
    (void)unused;
    if (term->kind != ATOM_EXPR || !term->expr.len) return false;
    Atom *head = term->expr.elems[0];
    return atom_is_symbol(head, "ABTBind") ||
        (atom_is_symbol(head, "fn") && (term->expr.len == 3 || term->expr.len == 4)) ||
        (term->expr.len == 4 && (atom_is_symbol(head, "Pi") || atom_is_symbol(head, "Sigma")));
}

/* The binding signature, not the notation, specifies the scope of each
 * field. In (Pi x A B) the variable is deliberately not in scope in A. */
static Atom *expand(Arena *arena, Atom *term, void *unused) {
    if (!notation(term, unused)) return term;
    Atom **xs = term->expr.elems;
    if (atom_is_symbol(xs[0], "ABTBind")) return term;
    if (xs[1]->kind != ATOM_SYMBOL) return NULL;
    Atom *head = atom_is_symbol(xs[0], "fn") ? atom_symbol(arena, "Lam") : xs[0];
    Atom *binder = atom_symbol(arena, "Binders");
    Atom *names = binder ? atom_expr2(arena, binder, xs[1]) : NULL;
    Atom *fields[] = {atom_symbol(arena, "ABTBind"), head, names, xs[2],
                      term->expr.len == 4 ? xs[3] : NULL};
    return fields[0] && head && names ? atom_expr(arena, fields, term->expr.len + 1) : NULL;
}

static bool uses_notation(const Atom *term, bool record, bool *complete) {
    if (!term) return false;
    *complete = true;
    if (record) {
        if (term->kind != ATOM_EXPR) return false;
        if (!notation(term, NULL)) {
            CettaExprIndex i = 0;
            while (i < term->expr.len && term->expr.elems[i]->kind != ATOM_EXPR) ++i;
            if (i == term->expr.len) return false;
        }
    }
    return atom_graph_any_checked(term, notation, NULL, NULL, SIZE_MAX, complete);
}

bool relay_record_needs_scope(const Atom *term) {
    bool complete = false;
    return uses_notation(term, true, &complete) || !complete;
}

static bool indexed_syntax(const Atom *term) {
    return !relay_record_needs_scope(term);
}

static Atom *scope_term(const AbtSignature *signature, Arena *arena, Atom *term,
                        Atom **error, bool record) {
    bool complete = false;
    bool named = uses_notation(term, record, &complete);
    if (!complete) return NULL;
    if (record && !named) return term;
    Atom *result = named ? abt_parse_notation(signature, arena, term, expand, NULL, indexed_syntax) :
        abt_scope_check(signature, 0, term) ? term : NULL;
    if (!result && error) *error = atom_error(arena, term, atom_symbol(arena, "IllScopedTerm"));
    return result;
}

Atom *relay_scope(const AbtSignature *signature, Arena *arena, Atom *term, Atom **error) {
    return scope_term(signature, arena, term, error, false);
}

/* Loaded records retain authored names. Match them in the same scope
 * as an operand of add-atom. This is a read, not a check or an edit of
 * the original document. Uninterpretable notation stays source data. */
Atom *relay_record_view(const AbtSignature *signature, Arena *arena, Atom *term) {
    Atom *error = NULL;
    Atom *view = scope_term(signature, arena, term, &error, true);
    return error ? term : view;
}

/* Replay a closed article at its named authority. A receipt describes
 * this check; printing the receipt is not a second proof rule. */
Atom *relay_replay(CettaLibraryContext *ctx, Arena *a, CettaEvalEpisode *episode,
                   Atom *authority, Atom *goal, Atom *proof) {
    if (!authority || authority->kind != ATOM_SYMBOL)
        return atom_symbol(a, "malformed-authority");
    if (episode->budget_limited && episode->budget_remaining == 0) {
        (void)cetta_eval_episode_step(episode, 1);
        return NULL;
    }
    char error[512] = {0};
    CettaNikRuntimeV1 *nik = cetta_library_context_nik_runtime(ctx, error, sizeof error);
    if (!nik) return NULL;
    CettaNikLimits limits = {0};
    if (episode->budget_limited) limits.max_total_work = episode->budget_remaining;
    CettaNikReceiptV1 receipt;
    CettaNikOutcome result = cetta_nik_runtime_v1_check(
        nik, atom_name_cstr(authority), goal, proof, limits, a, &receipt, error, sizeof error);
    if (!cetta_eval_episode_step(episode, receipt.total_work)) return NULL;
    Atom *fields[] = {
        atom_symbol(a, "Replay"), atom_symbol(a, cetta_nik_outcome_name(result)), authority,
        atom_string(a, receipt.system_id ? receipt.system_id : ""),
        atom_string(a, receipt.revision ? receipt.revision : ""),
        atom_string(a, receipt.authority_digest ? receipt.authority_digest : ""),
        atom_int(a, (int64_t)receipt.native_nodes)
    };
    for (size_t i = 0; i < 7; ++i) if (!fields[i]) return NULL;
    return atom_expr(a, fields, 7);
}

/* Sources remain data even when they describe a directive. The read
 * service assigns no meaning to an input beyond the selected syntax. */
/* Library-only harnesses omit the compiled readers. Keep their optional
 * linkage contract (as in library_syntax.c). */
#pragma weak gslt_presentation_v1_find
#pragma weak gslt_presentation_v1_read_ids
#pragma weak gslt_presentation_v1_print_ids
#pragma weak gslt_presentation_v1_read_canonical
#pragma weak gslt_presentation_v1_canonical_ids

static bool relay_source_ask(TermUniverse *u, AtomId atom) {
    return tu_kind(u, atom) == ATOM_SYMBOL && tu_sym(u, atom) == g_builtin_syms.bang;
}

static int read_source(TermUniverse *u, const char *syntax, const char *text, size_t length,
                       AtomId **ids, char *error, size_t size) {
    if (!strcmp(syntax, "metta"))
        return parse_metta_text_ids_diagnostic(text, u, ids, error, size);
    if (!strcmp(syntax, "atoms"))
        return gslt_presentation_v1_read_canonical(GSLT_PRES_GROUNDING_RELAY, text, length,
                                                   u, ids, error, size);
    const GSLTPresentationTablesV1 *p = gslt_presentation_v1_find(syntax);
    if (!p) {
        snprintf(error, size, "unknown presentation");
        return -1;
    }
    return gslt_presentation_v1_read_ids(p, GSLT_PRES_GROUNDING_RELAY, text, length,
                                         u, ids, error, size);
}

static Atom *source_issue(Arena *a, const char *detail) {
    return atom_expr2(a, atom_symbol(a, "Unreadable"), atom_string(a, detail));
}

static Atom *relay_source_read(TermUniverse *u, Arena *a, const char *syntax, Atom *text) {
    if (text->kind != ATOM_GROUNDED || text->ground.gkind != GV_STRING ||
        memchr(text->ground.sval, 0, text->ground.slen))
        return source_issue(a, "expected source text");
    AtomId *ids = NULL;
    char error[512] = {0};
    int n = read_source(u, syntax, text->ground.sval, text->ground.slen, &ids, error, sizeof error);
    if (n < 0) { free(ids); return source_issue(a, error[0] ? error : "invalid source text"); }
    Atom **forms = arena_alloc(a, ((size_t)n + 1) * sizeof *forms);
    Atom *answer = NULL;
    if (!forms) goto finish;
    forms[0] = atom_symbol(a, "Source");
    if (!forms[0]) goto finish;
    CettaExprLen count = 1;
    for (int i = 0; i < n; ++i) {
        bool run = relay_source_ask(u, ids[i]);
        if (run && ++i == n) {
            answer = source_issue(a, "dangling directive");
            goto finish;
        }
        Atom *term = term_universe_get_atom(u, ids[i]);
        Atom *copy = term ? atom_deep_copy_single(a, term) : NULL;
        Atom *tag = atom_symbol(a, run ? "Ask" : "Record");
        if (!tag || !copy || !(forms[count++] = atom_expr2(a, tag, copy))) goto finish;
    }
    answer = atom_expr(a, forms, count);
finish:
    free(ids);
    return answer;
}

static bool source_form(Atom *x, const char *tag) {
    return x && x->kind == ATOM_EXPR && x->expr.len == 2 && atom_is_symbol(x->expr.elems[0], tag);
}

static Atom *relay_source_write(TermUniverse *u, Arena *a, const char *syntax, Atom *document) {
    if (document->kind != ATOM_EXPR || !document->expr.len ||
        !atom_is_symbol(document->expr.elems[0], "Source") ||
        document->expr.len > INT_MAX / 2)
        return source_issue(a, "expected source document");
    AtomId *ids = arena_alloc(a, document->expr.len * 2 * sizeof *ids);
    if (!ids) return NULL;
    int n = 0;
    for (CettaExprIndex i = 1; i < document->expr.len; ++i) {
        Atom *form = document->expr.elems[i];
        bool ask = source_form(form, "Ask");
        if (!ask && !source_form(form, "Record")) return source_issue(a, "expected source statement");
        if (ask) {
            ids[n] = tu_intern_symbol(u, g_builtin_syms.bang);
            if (ids[n++] == CETTA_ATOM_ID_NONE) return NULL;
        }
        AtomId id = term_universe_store_scoped_atom_id(u, a, form->expr.elems[1]);
        if (id == CETTA_ATOM_ID_NONE) return NULL;
        if (!ask && relay_source_ask(u, id)) return source_issue(a, "bare directive marker");
        ids[n++] = id;
    }

    char *expected = gslt_presentation_v1_canonical_ids(u, ids, n);
    if (!expected) return NULL;
    char *text = expected;
    char error[512] = {0};
    if (strcmp(syntax, "atoms")) {
        const GSLTPresentationTablesV1 *view =
            gslt_presentation_v1_find(!strcmp(syntax, "metta") ? "sexpr" : syntax);
        text = view ? gslt_presentation_v1_print_ids(view, GSLT_PRES_GROUNDING_RELAY,
                                  u, ids, n, error, sizeof error) : NULL;
    }
    Atom *answer = NULL;
    if (text) {
        AtomId *readback = NULL;
        int k = read_source(u, syntax, text, strlen(text), &readback, error, sizeof error);
        char *back = k == n ? gslt_presentation_v1_canonical_ids(u, readback, n) : NULL;
        if (back && !strcmp(expected, back)) answer = atom_string(a, text);
        else answer = source_issue(a, "loss of source identity");
        free(back);
        free(readback);
    } else answer = source_issue(a, error[0] ? error : "unknown presentation");
    if (text != expected) free(text);
    free(expected);
    return answer;
}

Atom *relay_source(CettaLibraryContext *ctx, Arena *a, bool write, Atom *view, Atom *value) {
    TermUniverse *u = cetta_library_context_universe(ctx);
    if (!u || !view || view->kind != ATOM_SYMBOL)
        return source_issue(a, "expected presentation");
    const char *syntax = atom_name_cstr(view);
    if (!syntax) return NULL;
    if ((write || strcmp(syntax, "metta")) &&
        (!gslt_presentation_v1_find || !gslt_presentation_v1_read_ids ||
         !gslt_presentation_v1_print_ids || !gslt_presentation_v1_read_canonical ||
         !gslt_presentation_v1_canonical_ids))
        return source_issue(a, "unknown presentation");
    return write ? relay_source_write(u, a, syntax, value) : relay_source_read(u, a, syntax, value);
}
